import GammaRegularity
import GammaCalibration

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace GammaPrediction.Denominator

/-- Candidate density in the product coordinate, with the support made explicit. -/
def productPDF (g : ℝ → ℝ) : ℝ → ℝ≥0∞ :=
  (Ioo (0:ℝ) 1).indicator (fun z => ENNReal.ofReal (g z))

theorem measurable_productPDF {g : ℝ → ℝ} (hg : Measurable g) :
    Measurable (productPDF g) :=
  hg.ennreal_ofReal.indicator measurableSet_Ioo

/-- Scaling a density by a positive constant. This is stated as an integral
identity, so it also applies to densities with unbounded values. -/
theorem scale_lintegral {g h : ℝ → ℝ≥0∞} (hg : Measurable g) (hh : Measurable h)
    {w : ℝ} (hw : 0 < w) :
    (∫⁻ z, h (w*z) ∂volume.withDensity g) =
    ∫⁻ z, ENNReal.ofReal w⁻¹ * g (z/w) * h z := by
  have hhw : Measurable (fun z : ℝ => h (w*z)) := hh.comp (measurable_const_mul w)
  rw [lintegral_withDensity_eq_lintegral_mul _ hg hhw]
  have hm : Measurable (fun z : ℝ => g (z/w) * h z) :=
    (hg.comp (measurable_id.div_const w)).mul hh
  have he := lintegral_map (μ := (volume : Measure ℝ)) hm (measurable_const_mul w)
  rw [Real.map_volume_mul_left hw.ne', abs_of_pos (inv_pos.mpr hw),
    lintegral_smul_measure, smul_eq_mul] at he
  have he' : (∫⁻ z, g (z/w) * h z) * ENNReal.ofReal w⁻¹ =
      ∫⁻ z, g z * h (w*z) := by
    rw [mul_comm, he]
    apply lintegral_congr
    intro z
    have hzw : w*z/w = z := by field_simp
    rw [hzw]
  calc
    _ = (∫⁻ z, g (z/w) * h z) * ENNReal.ofReal w⁻¹ := he'.symm
    _ = _ := by
      rw [mul_comm, ← lintegral_const_mul'' _ hm.aemeasurable]
      apply lintegral_congr
      intro z
      rw [mul_assoc]

/-- Independent product of a positive mixing variable and a variable on (0,1).
The function in the resulting density is the same productDensity used in the
monotonicity theorem, not a new Radon–Nikodym version. -/
theorem map_product_density (μ : Measure ℝ) [IsFiniteMeasure μ]
    {g : ℝ → ℝ} (hg : Measurable g)
    (hn : ∀ z ∈ Ioo (0:ℝ) 1, 0 ≤ g z)
    (ha : StrictAntiOn g (Ioo 0 1))
    (hμ : ∀ᵐ w ∂μ, w ∈ Ioc (0:ℝ) 1)
    [IsFiniteMeasure (volume.withDensity (productPDF g))] :
    (μ.prod (volume.withDensity (productPDF g))).map (fun z : ℝ × ℝ => z.1*z.2) =
      volume.withDensity (productPDF (productDensity μ g)) := by
  let d := productPDF g
  have hd : Measurable d := measurable_productPDF hg
  have hmul : Measurable (fun z : ℝ × ℝ => z.1*z.2) := measurable_fst.mul measurable_snd
  let K := fun z : ℝ × ℝ => ENNReal.ofReal z.1⁻¹ * d (z.2/z.1)
  have hK : Measurable K :=
    measurable_fst.inv.ennreal_ofReal.mul (hd.comp (measurable_snd.div measurable_fst))
  have hmeas : Measurable (productDensity μ g) := by
    have hm : Measurable (fun z : ℝ × ℝ => scaledKernel g z.1 z.2) := by
      unfold scaledKernel
      exact Measurable.ite ((measurableSet_lt measurable_fst measurable_snd).inter
        (measurableSet_le measurable_snd measurable_const))
        (measurable_snd.inv.mul (hg.comp (measurable_fst.div measurable_snd))) measurable_const
    exact (hm.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable
  apply Measure.ext_of_lintegral
  intro h hh
  have hcomp : Measurable (fun z : ℝ × ℝ => h (z.1*z.2)) := hh.comp hmul
  rw [lintegral_map hh hmul, lintegral_prod _ hcomp.aemeasurable,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_productPDF hmeas) hh]
  simp only [Pi.mul_apply]
  have hs : (∫⁻ w, ∫⁻ z, h (w*z) ∂volume.withDensity d ∂μ) =
      ∫⁻ w, ∫⁻ z, K (w,z) * h z ∂(volume : Measure ℝ) ∂μ := by
    apply lintegral_congr_ae
    filter_upwards [hμ] with w hw
    exact scale_lintegral hd hh hw.1
  change (∫⁻ w, ∫⁻ z, h (w*z) ∂volume.withDensity d ∂μ) = _
  have hKh : Measurable (fun z : ℝ × ℝ => K z * h z.2) := hK.mul (hh.comp measurable_snd)
  rw [hs, ← lintegral_prod _ hKh.aemeasurable, lintegral_prod_symm _ hKh.aemeasurable]
  apply lintegral_congr
  intro z
  have hKz : Measurable (fun w => K (w,z)) := hK.comp (measurable_id.prodMk measurable_const)
  simp only [Prod.snd]
  rw [lintegral_mul_const _ hKz]
  have hk : (∫⁻ w, K (w,z) ∂μ) = productPDF (productDensity μ g) z := by
    by_cases hz : z ∈ Ioo (0:ℝ) 1
    · rw [productPDF, indicator_of_mem hz, productDensity,
        ofReal_integral_eq_lintegral_ofReal (scaled_integrable μ hg hn ha hz)]
      · apply lintegral_congr_ae
        filter_upwards [hμ] with w hw
        by_cases hzw : z < w
        · have hu : z/w ∈ Ioo (0:ℝ) 1 :=
            ⟨div_pos hz.1 hw.1, (div_lt_one hw.1).2 hzw⟩
          simp only [K,d,productPDF,indicator_of_mem hu,scaledKernel,if_pos (show z < w ∧ w ≤ 1 from ⟨hzw,hw.2⟩)]
          rw [ENNReal.ofReal_mul (inv_nonneg.mpr hw.1.le)]
        · have hu : z/w ∉ Ioo (0:ℝ) 1 := fun e => hzw ((div_lt_one hw.1).1 e.2)
          simp [K,d,productPDF,hu,scaledKernel,hzw]
      · apply ae_of_all
        intro w
        unfold scaledKernel
        split_ifs with hw
        · have hw' := hz.1.trans hw.1
          exact mul_nonneg (inv_nonneg.mpr hw'.le) (hn _ ⟨div_pos hz.1 hw',(div_lt_one hw').mpr hw.1⟩)
        · exact le_rfl
    · rw [productPDF, indicator_of_not_mem hz]
      apply (lintegral_eq_zero_iff hKz).2
      filter_upwards [hμ] with w hw
      have hu : z/w ∉ Ioo (0:ℝ) 1 := by
        intro h
        apply hz
        have hzw := (div_lt_one hw.1).1 h.2
        exact ⟨(div_pos_iff_of_pos_right hw.1).mp h.1, hzw.trans_le hw.2⟩
      simp [K,d,productPDF,hu]
  rw [hk]


/-- Stick factors are positive and at most one. -/
theorem stickLaw_support (k : ℕ) : ∀ᵐ w ∂stickLaw k, w ∈ Ioc (0:ℝ) 1 := by
  unfold stickLaw
  apply (ae_map_iff (p := fun w : ℝ => w ∈ Ioc (0:ℝ) 1)
    (show Measurable (stick (k+1)) from (Density.measurableJ _).neg.exp).aemeasurable
    measurableSet_Ioc).2
  filter_upwards [Density.shareLaw_supported k] with q hq
  exact ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (neg_nonpos.mpr
    (J_nonneg (by positivity : 0 < (k+1:ℝ)) hq))⟩

/-- Once the three-observation base is identified, all larger sample sizes
follow by induction, using the actual recursion of the reference law. -/
theorem productLaw_density_of_base
    (hbase : productLaw 2 = volume.withDensity (productPDF (f 0))) (k : ℕ) :
    productLaw (k+2) = volume.withDensity (productPDF (f k)) := by
  induction k with
  | zero => exact hbase
  | succ k ih =>
    haveI : IsFiniteMeasure (volume.withDensity (productPDF (f k))) := by
      rw [← ih, productLaw]
      infer_instance
    have hp := map_product_density (stickLaw (k+2)) (density_properties k).1
      (density_properties k).2.1 (density_properties k).2.2 (stickLaw_support _)
    rw [show k+1+2 = (k+2)+1 by omega, productLaw_succ, ih]
    exact hp

/-- Return from the product coordinate to dispersion. The change of variable
is globally injective and the density is supported on positive dispersions. -/
def dispersionPDF (g : ℝ → ℝ) : ℝ → ℝ≥0∞ :=
  (Ioi (0:ℝ)).indicator (fun t => ENNReal.ofReal (Real.exp (-t) * g (Real.exp (-t))))

theorem dispersionPDF_measurable {g : ℝ → ℝ} (hg : Measurable g) :
    Measurable (dispersionPDF g) :=
  ((measurable_id.neg.exp.mul (hg.comp measurable_id.neg.exp)).ennreal_ofReal).indicator
    measurableSet_Ioi

theorem log_map_productPDF {g : ℝ → ℝ} (hg : Measurable g) :
    (volume.withDensity (productPDF g)).map (fun z => -Real.log z) =
      volume.withDensity (dispersionPDF g) := by
  let E := fun t : ℝ => Real.exp (-t)
  let L := fun z : ℝ => -Real.log z
  have hL : Measurable L := Real.measurable_log.neg
  have hE : Measurable E := measurable_id.neg.exp
  ext S hS
  rw [Measure.map_apply hL hS, withDensity_apply _ (hL hS), withDensity_apply _ hS]
  have h₁ : (∫⁻ z in L ⁻¹' S, productPDF g z) =
      ∫⁻ z in Ioo (0:ℝ) 1 ∩ L ⁻¹' S, ENNReal.ofReal (g z) := by
    simp only [productPDF, lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict
      measurableSet_Ioo]
  have h₂ : (∫⁻ t in S, dispersionPDF g t) =
      ∫⁻ t in Ioi (0:ℝ) ∩ S, ENNReal.ofReal (E t * g (E t)) := by
    simp only [dispersionPDF, lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict
      measurableSet_Ioi, E]
  rw [h₁,h₂]
  have h_image : E '' (Ioi (0:ℝ) ∩ S) = Ioo (0:ℝ) 1 ∩ L ⁻¹' S := by
    ext z
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨⟨Real.exp_pos _,Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht.1)⟩,
        by simpa [E,L] using ht.2⟩
    · intro hz
      refine ⟨L z,⟨neg_pos.mpr (Real.log_neg hz.1.1 hz.1.2),hz.2⟩,?_⟩
      simp [E,L,Real.exp_log hz.1.1]
  rw [← h_image]
  have hd (t : ℝ) : HasDerivAt E (-E t) t := by
    simpa [E] using ((hasDerivAt_id t).neg.exp)
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
    (measurableSet_Ioi.inter hS)
    (fun t ht => (hd t).hasDerivWithinAt.hasFDerivWithinAt)
    (fun u hu v hv huv => neg_injective (Real.exp_injective huv))]
  apply setLIntegral_congr_fun (measurableSet_Ioi.inter hS)
  apply ae_of_all
  intro t ht
  rw [ContinuousLinearMap.det_one_smulRight, abs_neg, abs_of_pos (Real.exp_pos _),
    ← ENNReal.ofReal_mul (Real.exp_nonneg _)]

theorem dispersionLaw_density_of_base
    (hbase : productLaw 2 = volume.withDensity (productPDF (f 0))) (k : ℕ) :
    Density.referenceDispersion (k+2) = volume.withDensity (dispersionPDF (f k)) := by
  have h := congrArg (fun μ : Measure ℝ => μ.map (fun z => -Real.log z))
    (productLaw_density_of_base hbase k)
  change (productLaw (k+2)).map (fun z => -Real.log z) =
    (volume.withDensity (productPDF (f k))).map (fun z => -Real.log z) at h
  rw [log_map_productPDF (density_properties k).1] at h
  have hE : Measurable (fun t : ℝ => Real.exp (-t)) := measurable_id.neg.exp
  have hL : Measurable (fun z : ℝ => -Real.log z) := Real.measurable_log.neg
  rw [productLaw, Measure.map_map hL hE] at h
  simpa only [Function.comp_def,Real.log_exp,neg_neg,Measure.map_id'] using h

#print axioms map_product_density
#print axioms productLaw_density_of_base
#print axioms dispersionLaw_density_of_base

end GammaPrediction.Denominator
