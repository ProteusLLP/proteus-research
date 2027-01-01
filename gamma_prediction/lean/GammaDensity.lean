import GammaPredictionEndpointProof
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Group.LIntegral

/-! Lebesgue densities in the sequential beta representation of the Gamma
experiment. The shape-one beta law has density m (1-q)^(m-1) on (0,1).
All measure identities use the coordinate order (augmented statistic, share). -/

open Set MeasureTheory Filter ProbabilityTheory
open scoped ENNReal BigOperators ProbabilityTheory
noncomputable section
namespace GammaPrediction.Density

theorem measurableJ (m : ℝ) : Measurable (J m) := by unfold J; fun_prop

/-- On an injective branch with nonzero derivative, null target sets have
null preimages inside the branch. -/
theorem branch_preimage_null {f d : ℝ → ℝ} {S A : Set ℝ}
    (hS : MeasurableSet S) (hA : MeasurableSet A) (h0 : volume A = 0)
    (hf : Measurable f) (hd : Measurable d)
    (hder : ∀ q ∈ S, HasDerivAt f (d q) q) (hne : ∀ q ∈ S, d q ≠ 0)
    (hinj : InjOn f S) : volume (S ∩ f ⁻¹' A) = 0 := by
  let B := S ∩ f ⁻¹' A
  have hB : MeasurableSet B := hS.inter (hf hA)
  have he := lintegral_abs_det_fderiv_eq_addHaar_image (volume : Measure ℝ) hB
    (fun q (hq : q ∈ B) => (hder q hq.1).hasDerivWithinAt.hasFDerivWithinAt)
    (hinj.mono (inter_subset_left : B ⊆ S))
  have hz : volume (f '' B) = 0 := measure_mono_null (by rintro _ ⟨x,hx,rfl⟩; exact hx.2) h0
  simp only [ContinuousLinearMap.det_one_smulRight, hz] at he
  have hm : Measurable (fun q => ENNReal.ofReal |d q|) := (continuous_abs.measurable.comp hd).ennreal_ofReal
  have hae := (lintegral_eq_zero_iff hm).mp he
  rw [EventuallyEq, ae_restrict_iff' hB] at hae
  apply measure_zero_iff_ae_nmem.mpr
  filter_upwards [hae] with x hx
  intro hxB
  exact (ne_of_gt (ENNReal.ofReal_pos.mpr (abs_pos.mpr (hne x hxB.1)))) (hx hxB)

/-- Absolute continuity survives the critical point of J. The critical point
is a singleton and both open branches are regular. -/
theorem translated_J_ac {m : ℝ} (hm : 0 < m) (t : ℝ) (μ : Measure ℝ)
    (hac : μ ≪ volume) (hsupp : ∀ᵐ q ∂μ, q ∈ Ioo (0:ℝ) 1) :
    μ.map (fun q => t + J m q) ≪ volume := by
  apply Measure.AbsolutelyContinuous.mk
  intro A hA h0
  let f := fun q => t + J m q
  let d := fun q : ℝ => ((m+1)*q-1)/(q*(1-q))
  have hf : Measurable f := measurable_const.add (measurableJ _)
  have hd : Measurable d := by unfold d; fun_prop
  have hder (q : ℝ) (hq : q ∈ Ioo (0:ℝ) 1) : HasDerivAt f (d q) q := by
    exact (hasDerivAt_J (n := m) hq).const_add t
  have hn (q : ℝ) (hq : q ∈ Ioo (0:ℝ) 1) (hc : q ≠ centre m) : d q ≠ 0 := by
    apply div_ne_zero _ (mul_ne_zero hq.1.ne' (sub_pos.mpr hq.2).ne')
    intro hh
    apply hc
    apply (eq_div_iff (by positivity : m+1 ≠ 0)).mpr
    linarith only [sub_eq_zero.mp hh, mul_comm q (m+1)]
  have hc := centre_mem hm
  have hl : volume (Ioo 0 (centre m) ∩ f ⁻¹' A) = 0 := by
    apply branch_preimage_null measurableSet_Ioo hA h0 hf hd
    · exact fun q hq => hder q ⟨hq.1,hq.2.trans hc.2⟩
    · exact fun q hq => hn q ⟨hq.1,hq.2.trans hc.2⟩ hq.2.ne
    · intro a ha b hb hab
      apply (J_strictAnti_left hm).injOn ⟨ha.1,ha.2.le⟩ ⟨hb.1,hb.2.le⟩
      exact add_left_cancel hab
  have hr : volume (Ioo (centre m) 1 ∩ f ⁻¹' A) = 0 := by
    apply branch_preimage_null measurableSet_Ioo hA h0 hf hd
    · exact fun q hq => hder q ⟨hc.1.trans hq.1,hq.2⟩
    · exact fun q hq => hn q ⟨hc.1.trans hq.1,hq.2⟩ hq.1.ne'
    · intro a ha b hb hab
      apply (J_strictMono_right hm).injOn ⟨ha.1.le,ha.2⟩ ⟨hb.1.le,hb.2⟩
      exact add_left_cancel hab
  rw [Measure.map_apply hf hA, measure_zero_iff_ae_nmem]
  filter_upwards [hsupp, measure_zero_iff_ae_nmem.mp (hac hl),
    measure_zero_iff_ae_nmem.mp (hac hr),
    measure_zero_iff_ae_nmem.mp (hac (measure_singleton (centre m) : volume {centre m} = 0))] with q hq hL hR hC
  intro h
  rcases lt_trichotomy q (centre m) with hlt | heq | hgt
  · exact hL ⟨⟨hq.1,hlt⟩,h⟩
  · exact hC heq
  · exact hR ⟨⟨hgt,hq.2⟩,h⟩

/-- Adding an independent previous dispersion with any probability law
preserves the density created by the beta share. -/
theorem step_ac {m : ℝ} (hm : 0 < m) (μ ν : Measure ℝ)
    [SFinite μ] [SFinite ν]
    (hac : μ ≪ volume) (hsupp : ∀ᵐ q ∂μ, q ∈ Ioo (0:ℝ) 1) :
    (μ.prod ν).map (fun z => z.2 + J m z.1) ≪ volume := by
  apply Measure.AbsolutelyContinuous.mk
  intro A hA h0
  have hf : Measurable (fun z : ℝ × ℝ => z.2 + J m z.1) :=
    measurable_snd.add ((measurableJ _).comp measurable_fst)
  rw [Measure.map_apply hf hA, Measure.prod_apply_symm (hf hA)]
  apply (fun h => (lintegral_congr_ae h).trans lintegral_zero)
  apply ae_of_all
  intro t
  have h := translated_J_ac hm t μ hac hsupp h0
  rw [Measure.map_apply (measurable_const.add (measurableJ _)) hA] at h
  exact h

def jointDensity (m : ℝ) (b ell : ℝ → ℝ≥0∞) (z : ℝ × ℝ) :=
  b z.2 * ell (z.1 - J m z.2)

theorem measurable_jointDensity (m : ℝ) {b ell : ℝ → ℝ≥0∞}
    (hb : Measurable b) (he : Measurable ell) : Measurable (jointDensity m b ell) :=
  (hb.comp measurable_snd).mul (he.comp (measurable_fst.sub ((measurableJ _).comp measurable_snd)))

/-- Shearing (q,s) to (s+J(q),q) gives b(q) ell(t-J(q)) as the joint
density with respect to dt dq. This holds for any two input densities. -/
theorem joint_density_formula (m : ℝ) {b ell : ℝ → ℝ≥0∞}
    (hb : Measurable b) (he : Measurable ell) :
    ((volume.withDensity b).prod (volume.withDensity ell)).map
      (fun z => (z.2 + J m z.1, z.1)) =
    ((volume : Measure ℝ).prod volume).withDensity (jointDensity m b ell) := by
  have hf : Measurable (fun z : ℝ × ℝ => (z.2 + J m z.1, z.1)) :=
    (measurable_snd.add ((measurableJ _).comp measurable_fst)).prodMk measurable_fst
  rw [prod_withDensity hb he]
  apply Measure.ext_of_lintegral
  intro g hg
  have hbase : Measurable (fun z : ℝ × ℝ => b z.1 * ell z.2) := (hb.comp measurable_fst).mul (he.comp measurable_snd)
  have htest : Measurable (fun z : ℝ × ℝ => g (z.2 + J m z.1,z.1)) := hg.comp hf
  rw [lintegral_map hg hf, lintegral_withDensity_eq_lintegral_mul _ hbase htest,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_jointDensity m hb he) hg]
  simp only [Pi.mul_apply]
  rw [lintegral_prod _ (hbase.mul htest).aemeasurable, lintegral_prod_symm _ ((measurable_jointDensity m hb he).mul hg).aemeasurable]
  apply lintegral_congr
  intro q
  have h := lintegral_add_right_eq_self (μ := (volume : Measure ℝ))
    (fun t => b q * ell (t - J m q) * g (t,q)) (J m q)
  simpa [jointDensity] using h

/-- Use the Radon–Nikodym density of the actual previous dispersion law. -/
theorem joint_density_of_ac (m : ℝ) {b : ℝ → ℝ≥0∞} (hb : Measurable b)
    (ν : Measure ℝ) [IsFiniteMeasure ν] (hac : ν ≪ volume) :
    ((volume.withDensity b).prod ν).map (fun z => (z.2 + J m z.1,z.1)) =
    ((volume : Measure ℝ).prod volume).withDensity (jointDensity m b (ν.rnDeriv volume)) := by
  conv_lhs => rw [← Measure.withDensity_rnDeriv_eq ν volume hac]
  exact joint_density_formula m hb (Measure.measurable_rnDeriv _ _)

/-- Marginal density of the conditioning statistic. -/
def marginalDensity (K : ℝ × ℝ → ℝ≥0∞) (t : ℝ) : ℝ≥0∞ := ∫⁻ q, K (t,q)

theorem fst_density {ρ : Measure (ℝ × ℝ)} {K : ℝ × ℝ → ℝ≥0∞}
    (hK : Measurable K) (hρ : ρ = ((volume : Measure ℝ).prod volume).withDensity K) :
    ρ.fst = volume.withDensity (marginalDensity K) := by
  ext A hA
  rw [Measure.fst_apply hA, ← prod_univ, hρ, withDensity_apply _ (hA.prod MeasurableSet.univ),
    setLIntegral_prod K hK.aemeasurable, withDensity_apply _ hA]
  simp [marginalDensity]

/-- For each measurable share event E the conditional probability is its
section integral divided by the marginal density, almost surely in T. -/
theorem conditional_section {ρ : Measure (ℝ × ℝ)} [IsFiniteMeasure ρ]
    {K : ℝ × ℝ → ℝ≥0∞} (hK : Measurable K)
    (hρ : ρ = ((volume : Measure ℝ).prod volume).withDensity K)
    {E : Set ℝ} (hE : MeasurableSet E) :
    ∀ᵐ t ∂ρ.fst, ρ.condKernel t E =
      (∫⁻ q in E, K (t,q)) / marginalDensity K t := by
  let Z := marginalDensity K
  have hm : Measurable Z := hK.lintegral_prod_right'
  have hmarg := fst_density hK hρ
  have hp := Kernel.measurable_coe ρ.condKernel hE
  have hsection : Measurable (fun t => ∫⁻ q in E, K (t,q)) :=
    hK.lintegral_prod_right'
  have heq : (fun t => Z t * ρ.condKernel t E) =ᵐ[volume]
      (fun t => ∫⁻ q in E, K (t,q)) := by
    apply ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (hm.mul hp) hsection
    intro A hA _
    have h := Measure.setLIntegral_condKernel_eq_measure_prod (ρ := ρ) hA hE
    rw [hmarg, setLIntegral_withDensity_eq_setLIntegral_mul _ hm hp hA] at h
    conv_rhs at h => rw [hρ, withDensity_apply _ (hA.prod hE), setLIntegral_prod K hK.aemeasurable]
    exact h
  have hZ : (∫⁻ t, Z t) ≠ ∞ := by
    have h := measure_ne_top ρ.fst univ
    rw [hmarg, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at h
    exact h
  rw [hmarg, ae_withDensity_iff hm]
  filter_upwards [heq, ae_lt_top hm hZ] with t ht hfin
  intro hn
  change ρ.condKernel t E = _ / Z t
  rw [← ht, mul_comm (Z t), ENNReal.mul_div_cancel_right hn hfin.ne]

/-- A common exceptional set works for every Borel event and all CDF
thresholds. Equality on rational open intervals identifies the measures. -/
theorem conditional_density {ρ : Measure (ℝ × ℝ)} [IsFiniteMeasure ρ]
    {K : ℝ × ℝ → ℝ≥0∞} (hK : Measurable K)
    (hρ : ρ = ((volume : Measure ℝ).prod volume).withDensity K) :
    ∀ᵐ t ∂ρ.fst, ρ.condKernel t =
      (marginalDensity K t)⁻¹ • volume.withDensity (fun q => K (t,q)) := by
  have hr : ∀ᵐ t ∂ρ.fst, ∀ a b : ℚ, ρ.condKernel t (Ioo (a:ℝ) b) =
      (∫⁻ q in Ioo (a:ℝ) b, K (t,q)) / marginalDensity K t :=
    ae_all_iff.mpr fun a => ae_all_iff.mpr fun b => conditional_section hK hρ measurableSet_Ioo
  filter_upwards [hr] with t ht
  apply Real.measure_ext_Ioo_rat
  intro a b
  rw [ht, Measure.smul_apply, withDensity_apply _ measurableSet_Ioo]
  simp [div_eq_mul_inv, mul_comm]

/-- Specialisation to the share and augmented dispersion. -/
theorem conditional_share_from_recursion (m : ℝ) {b : ℝ → ℝ≥0∞}
    (hb : Measurable b) (ν : Measure ℝ) [IsFiniteMeasure ν] (hac : ν ≪ volume)
    (ρ : Measure (ℝ × ℝ)) [IsFiniteMeasure ρ]
    (hrec : ρ = ((volume.withDensity b).prod ν).map (fun z => (z.2 + J m z.1,z.1))) :
    let K := jointDensity m b (ν.rnDeriv volume)
    ∀ᵐ t ∂ρ.fst, ρ.condKernel t =
      (marginalDensity K t)⁻¹ • volume.withDensity (fun q => K (t,q)) :=
  conditional_density (measurable_jointDensity m hb (Measure.measurable_rnDeriv _ _))
    (hrec.trans (joint_density_of_ac m hb ν hac))

#print axioms conditional_share_from_recursion
#print axioms translated_J_ac
#print axioms step_ac
#print axioms joint_density_of_ac
#print axioms conditional_section

/-- For k+1 past observations at shape one the prospective share has
Beta(1,k+1) density. -/
def sharePDF (k : ℕ) : ℝ → ℝ≥0∞ :=
  (Ioo (0:ℝ) 1).indicator (fun q => ENNReal.ofReal ((k+1:ℝ)*(1-q)^k))

theorem measurable_sharePDF (k : ℕ) : Measurable (sharePDF k) := by
  unfold sharePDF
  apply Measurable.indicator _ measurableSet_Ioo
  fun_prop

def shareLaw (k : ℕ) : Measure ℝ := volume.withDensity (sharePDF k)

instance shareLaw_finite (k : ℕ) : IsFiniteMeasure (shareLaw k) := by
  constructor
  rw [shareLaw, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    sharePDF, lintegral_indicator measurableSet_Ioo]
  calc
    _ ≤ ∫⁻ _ : ℝ in Ioo (0:ℝ) 1, ENNReal.ofReal (k+1 : ℝ) := by
      apply setLIntegral_mono' measurableSet_Ioo
      intro q hq
      apply ENNReal.ofReal_le_ofReal
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (sub_nonneg.mpr hq.2.le) (by linarith [hq.1]))
    _ < ∞ := by simp [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo]

theorem shareLaw_supported (k : ℕ) : ∀ᵐ q ∂shareLaw k, q ∈ Ioo (0:ℝ) 1 := by
  rw [shareLaw, ae_withDensity_iff (measurable_sharePDF _)]
  apply ae_of_all
  intro q h
  by_contra hn
  exact h (by simp [sharePDF,hn])

/-- The dispersion of one observation is identically zero. Each following
observation adds an independent J-transformed beta share. -/
def referenceDispersion : ℕ → Measure ℝ
  | 0 => Measure.dirac 0
  | k+1 => ((shareLaw k).prod (referenceDispersion k)).map
    (fun z => z.2 + J (k+1) z.1)

instance referenceDispersion_finite (k : ℕ) : IsFiniteMeasure (referenceDispersion k) := by
  induction k with
  | zero => unfold referenceDispersion; infer_instance
  | succ k ih => rw [referenceDispersion]; infer_instance

/-- Two or more past observations suffice for absolute continuity. -/
theorem referenceDispersion_ac (k : ℕ) : referenceDispersion (k+1) ≪ volume :=
  step_ac (by positivity : 0 < (k+1:ℝ)) (shareLaw k) (referenceDispersion k)
    (withDensity_absolutelyContinuous _ _) (shareLaw_supported k)

/-- Joint reference law for k+2 observed values and one future value. -/
def referenceJoint (k : ℕ) : Measure (ℝ × ℝ) :=
  ((shareLaw (k+1)).prod (referenceDispersion (k+1))).map
    (fun z => (z.2 + J (k+2) z.1, z.1))

instance referenceJoint_finite (k : ℕ) : IsFiniteMeasure (referenceJoint k) := by
  unfold referenceJoint
  infer_instance

def referenceDensity (k : ℕ) :=
  jointDensity (k+2) (sharePDF (k+1)) ((referenceDispersion (k+1)).rnDeriv volume)

/-- The normalized sections of the convolution density are a version of the
conditional law in the concrete recursive reference model. -/
theorem reference_conditional_density (k : ℕ) :
    ∀ᵐ t ∂(referenceJoint k).fst, (referenceJoint k).condKernel t =
      (marginalDensity (referenceDensity k) t)⁻¹ •
        volume.withDensity (fun q => referenceDensity k (t,q)) :=
  conditional_share_from_recursion (k+2) (measurable_sharePDF (k+1))
    (referenceDispersion (k+1)) (referenceDispersion_ac k) (referenceJoint k) rfl

theorem reference_conditional_cdf (k : ℕ) :
    ∀ᵐ t ∂(referenceJoint k).fst, ∀ q : ℝ,
      (referenceJoint k).condKernel t (Iic q) =
      (∫⁻ u in Iic q, referenceDensity k (t,u)) / marginalDensity (referenceDensity k) t := by
  filter_upwards [reference_conditional_density k] with t ht
  intro q
  rw [ht, Measure.smul_apply, withDensity_apply _ measurableSet_Iic]
  simp [div_eq_mul_inv, mul_comm]

#print axioms reference_conditional_cdf

end GammaPrediction.Density
