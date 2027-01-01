import GammaBranchGeometry
import GammaDensity
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace GammaPrediction.Denominator
open GammaPrediction.Branches GammaPrediction.Density

theorem euler_integrable {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun u : ℝ => u^(b-1)*(1-u)^(a-1)) (Ioo 0 1) := by
  have h := Complex.betaIntegral_convergent (u := (b:ℂ)) (v := (a:ℂ)) hb ha
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (zero_le_one : (0:ℝ)≤1)] at h
  apply h.norm.congr
  filter_upwards [ae_restrict_mem (measurableSet_Ioo : MeasurableSet (Ioo (0:ℝ) 1))] with x hx
  simp only [norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_cpow_real,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx.1,abs_of_pos (sub_pos.mpr hx.2)]

theorem pair_integrable {a b z : ℝ} (ha : 0<a) (hb : 0<b) (hz : z ∈ Ioo (0:ℝ) 1) :
    IntegrableOn (betaPairKernel a b z) (Ioo 0 1) := by
  have h := (euler_integrable ha hb).const_mul (z^(-b))
  apply h.mono' (by apply Measurable.aestronglyMeasurable; unfold betaPairKernel; fun_prop)
  filter_upwards [ae_restrict_mem (measurableSet_Ioo : MeasurableSet (Ioo (0:ℝ) 1))] with u hu
  have hz' : z ≤ z+(1-z)*u := le_add_of_nonneg_right (mul_nonneg (sub_pos.mpr hz.2).le hu.1.le)
  have he := Real.rpow_le_rpow_of_nonpos hz.1 hz' (neg_nonpos.mpr hb.le)
  have hpos := Real.rpow_pos_of_pos (lt_of_lt_of_le hz.1 hz') (-b)
  have hu' := Real.rpow_pos_of_pos hu.1 (b-1)
  have hv := Real.rpow_pos_of_pos (sub_pos.mpr hu.2) (a-1)
  simp only [betaPairKernel,Real.norm_eq_abs,abs_of_pos (mul_pos (mul_pos hpos hu') hv)]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right he (mul_pos hu' hv).le

theorem pair_nonneg {a b z : ℝ} (ha : 0<a) (hb : 0<b) (hz : z ∈ Ioo (0:ℝ) 1) :
    0 ≤ betaPairDensity a b z := by
  apply mul_nonneg (mul_pos ha hb).le
  apply setIntegral_nonneg measurableSet_Ioo
  intro u hu
  unfold betaPairKernel
  have hp : 0 < z+(1-z)*u := add_pos hz.1 (mul_pos (sub_pos.mpr hz.2) hu.1)
  exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hp.le _) (Real.rpow_nonneg hu.1.le _))
    (Real.rpow_nonneg (sub_pos.mpr hu.2).le _)

theorem mpair (a b : ℝ) : Measurable (betaPairDensity a b) := by
  have h : Measurable (fun z : ℝ × ℝ => betaPairKernel a b z.1 z.2) := by unfold betaPairKernel; fun_prop
  exact measurable_const.mul (h.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioo (0:ℝ) 1))).measurable

def stick (n q : ℝ) := Real.exp (-J n q)
def stickLaw (k : ℕ) := (shareLaw k).map (stick (k+1))
instance (k : ℕ) : IsFiniteMeasure (stickLaw k) := by unfold stickLaw; infer_instance

theorem mass_near_one (k : ℕ) {y : ℝ} (hy : y ∈ Ioo (0:ℝ) 1) :
    stickLaw k (Ioo y 1) ≠ 0 := by
  let n : ℝ := k+1
  have hn : 0<n := by dsimp [n]; positivity
  let a := -Real.log y / 2
  have hlog := Real.log_neg hy.1 hy.2
  have ha : 0<a := by dsimp [a]; linarith
  let q := minus n a
  obtain ⟨hl,he⟩ := minus_spec hn ha
  have hq : q ∈ Ioo (0:ℝ) 1 := ⟨hl.1,hl.2.trans (centre_mem hn).2⟩
  have hval : stick n q ∈ Ioo y 1 := by
    change Real.exp (-(J n (minus n a))) ∈ Ioo y 1
    rw [he]
    constructor
    · rw [← Real.exp_log hy.1,Real.exp_lt_exp]; dsimp [a]; linarith
    · exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha)
  have hnear : (stick n ⁻¹' Ioo y 1) ∈ 𝓝 q :=
    (Real.continuous_exp.continuousAt.comp (hasDerivAt_J (n := n) hq).continuousAt.neg) (Ioo_mem_nhds hval.1 hval.2)
  have hm : Measurable (stick n) := (measurableJ n).neg.exp
  change (Measure.map (stick n) (shareLaw k)) (Ioo y 1) ≠ 0
  rw [Measure.map_apply hm measurableSet_Ioo,shareLaw,ne_eq,withDensity_apply_eq_zero (measurable_sharePDF _)]
  apply ne_of_gt
  apply Measure.measure_pos_of_mem_nhds (μ := volume) (x := q)
  apply Filter.inter_mem _ hnear
  apply Filter.mem_of_superset (Ioo_mem_nhds hq.1 hq.2)
  intro x hx
  change sharePDF k x ≠ 0
  rw [sharePDF,indicator_of_mem hx]
  exact (ENNReal.ofReal_pos.mpr (mul_pos (by positivity) (pow_pos (sub_pos.mpr hx.2) _))).ne'

theorem scaled_integrable (μ : Measure ℝ) [IsFiniteMeasure μ] {f : ℝ → ℝ}
    (hm : Measurable f) (hn : ∀ z ∈ Ioo (0:ℝ) 1, 0≤f z)
    (hf : StrictAntiOn f (Ioo 0 1)) {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) :
    Integrable (scaledKernel f z) μ := by
  apply (integrable_const (z⁻¹ * f z)).mono'
  · apply Measurable.aestronglyMeasurable
    unfold scaledKernel
    exact Measurable.ite ((measurableSet_lt measurable_const measurable_id).inter
      (measurableSet_le measurable_id measurable_const))
      (measurable_id.inv.mul (hm.comp (measurable_const.div measurable_id))) measurable_const
  filter_upwards with w
  unfold scaledKernel
  by_cases h : z < w ∧ w ≤ 1
  · have hw := hz.1.trans h.1
    have hz' : z/w ∈ Ioo (0:ℝ) 1 := ⟨div_pos hz.1 hw,(div_lt_one hw).mpr h.1⟩
    have hzw : z ≤ z/w := (le_div_iff₀ hw).mpr (mul_le_of_le_one_right hz.1.le h.2)
    rw [if_pos h,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hw.le) (hn _ hz'))]
    exact mul_le_mul (inv_anti₀ hz.1 h.1.le) (hf.antitoneOn hz hz' hzw) (hn _ hz') (inv_nonneg.mpr hz.1.le)
  · simp [h,mul_nonneg (inv_nonneg.mpr hz.1.le) (hn _ hz)]

/-- Product-coordinate candidate at m = k+3. -/
def f : ℕ → ℝ → ℝ
  | 0 => betaPairDensity (1/3) (2/3)
  | k+1 => productDensity (stickLaw (k+2)) (f k)

theorem density_properties (k : ℕ) : Measurable (f k) ∧
    (∀ z ∈ Ioo (0:ℝ) 1, 0 ≤ f k z) ∧ StrictAntiOn (f k) (Ioo 0 1) := by
  induction k with
  | zero =>
    exact ⟨mpair _ _,fun _ hz => pair_nonneg (by norm_num) (by norm_num) hz,
      betaPairDensity_strictAnti (by norm_num) (by norm_num)
        (fun _ hz => pair_integrable (by norm_num) (by norm_num) hz)⟩
  | succ k ih =>
    obtain ⟨hm,hn,hf⟩ := ih
    have hm' : Measurable (fun z : ℝ × ℝ => scaledKernel (f k) z.1 z.2) := by
      unfold scaledKernel
      exact Measurable.ite ((measurableSet_lt measurable_fst measurable_snd).inter
        (measurableSet_le measurable_snd measurable_const))
        (measurable_snd.inv.mul (hm.comp (measurable_fst.div measurable_snd))) measurable_const
    refine ⟨(hm'.stronglyMeasurable.integral_prod_right' (ν := stickLaw (k+2))).measurable,?_,?_⟩
    · intro z hz
      apply integral_nonneg
      intro w
      unfold scaledKernel
      split_ifs with h
      · have hw := hz.1.trans h.1
        exact mul_nonneg (inv_nonneg.mpr hw.le) (hn _ ⟨div_pos hz.1 hw,(div_lt_one hw).mpr h.1⟩)
      · exact le_rfl
    · exact productDensity_strictAnti _ hn hf (fun _ h => mass_near_one _ h)
        (fun _ hz => scaled_integrable _ hm hn hf hz)

theorem tilted_positive_increasing (k : ℕ) :
    (∀ t > 0, 0 < f k (Real.exp (-t))) ∧
    StrictMonoOn (fun t => f k (Real.exp (-t))) (Ioi 0) := by
  obtain ⟨_,hn,hf⟩ := density_properties k
  refine ⟨?_,tilted_strictMono hf⟩
  intro t ht
  let z := Real.exp (-t)
  have hz : z ∈ Ioo (0:ℝ) 1 := ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)⟩
  let u := (z+1)/2
  have hu : u ∈ Ioo (0:ℝ) 1 := by constructor <;> dsimp [u] <;> linarith [hz.1,hz.2]
  exact (hn u hu).trans_lt (hf hz hu (by dsimp [u]; linarith [hz.2]))

#print axioms tilted_positive_increasing
end GammaPrediction.Denominator
