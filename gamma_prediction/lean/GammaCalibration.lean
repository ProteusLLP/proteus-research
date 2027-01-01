import GammaDensity
import Mathlib.Probability.CDF

open Set MeasureTheory Filter ProbabilityTheory
open scoped ENNReal BigOperators ProbabilityTheory
noncomputable section
namespace GammaPrediction.Density

instance shareLaw_prob (k : ℕ) : IsProbabilityMeasure (shareLaw k) := by
  constructor
  rw [shareLaw, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    sharePDF, lintegral_indicator measurableSet_Ioo]
  let f := fun q : ℝ => (k+1:ℝ)*(1-q)^k
  have hc : Continuous f := by unfold f; fun_prop
  have hi : IntegrableOn f (Ioo (0:ℝ) 1) := hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hn : 0 ≤ᵐ[volume.restrict (Ioo (0:ℝ) 1)] f := by
    apply (ae_restrict_iff' measurableSet_Ioo).mpr
    apply ae_of_all
    intro q hq
    exact mul_nonneg (by positivity) (pow_nonneg (sub_pos.mpr hq.2).le _)
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (zero_le_one : (0:ℝ) ≤ 1)]
  unfold f
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_left (fun x : ℝ => x^k) (1:ℝ)]
  simp [integral_pow, ne_of_gt (by positivity : 0 < (k+1:ℝ))]

instance referenceDispersion_prob (k : ℕ) : IsProbabilityMeasure (referenceDispersion k) := by
  induction k with
  | zero => unfold referenceDispersion; infer_instance
  | succ k ih =>
    rw [referenceDispersion]
    exact isProbabilityMeasure_map (measurable_snd.add ((measurableJ _).comp measurable_fst)).aemeasurable

instance referenceJoint_prob (k : ℕ) : IsProbabilityMeasure (referenceJoint k) :=
  isProbabilityMeasure_map ((measurable_snd.add ((measurableJ _).comp measurable_fst)).prodMk
    measurable_fst).aemeasurable

theorem continuous_cdf_of_atomless (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ] :
    Continuous (cdf μ : ℝ → ℝ) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  rw [(cdf μ).mono.continuousAt_iff_leftLim_eq_rightLim, (cdf μ).rightLim_eq]
  have h := (cdf μ).measure_singleton x
  rw [measure_cdf, measure_singleton] at h
  exact le_antisymm ((cdf μ).mono.leftLim_le le_rfl)
    (sub_nonpos.mp (ENNReal.ofReal_eq_zero.mp h.symm))

def score (k : ℕ) (t q : ℝ) : ℝ :=
  ((∫⁻ u in Iic q, referenceDensity k (t,u)) / marginalDensity (referenceDensity k) t).toReal

theorem measurable_score (k : ℕ) : Measurable (fun z : ℝ × ℝ => score k z.1 z.2) := by
  have hK : Measurable (referenceDensity k) :=
    measurable_jointDensity _ (measurable_sharePDF _) (Measure.measurable_rnDeriv _ _)
  let H := fun z : (ℝ × ℝ) × ℝ => if z.2 ≤ z.1.2 then referenceDensity k (z.1.1,z.2) else 0
  have hH : Measurable H := Measurable.ite
    (measurableSet_le measurable_snd (measurable_snd.comp measurable_fst))
    (hK.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)) measurable_const
  have hnum : Measurable (fun z : ℝ × ℝ => ∫⁻ u in Iic z.2, referenceDensity k (z.1,u)) := by
    convert hH.lintegral_prod_right' (ν := (volume : Measure ℝ)) using 1
    funext z
    rw [← lintegral_indicator measurableSet_Iic]
    rfl
  exact (hnum.div (hK.lintegral_prod_right'.comp measurable_fst)).ennreal_toReal

theorem reference_pit (k : ℕ) {p : ℝ} (hp : p ∈ Ico (0:ℝ) 1)
    (B : Set ℝ) (hB : MeasurableSet B) :
    referenceJoint k {z | z.1 ∈ B ∧ score k z.1 z.2 ≤ p} =
      ENNReal.ofReal p * (referenceJoint k).fst B := by
  let ρ := referenceJoint k
  have hf : ∀ᵐ t ∂ρ.fst, Continuous (score k t) ∧ Monotone (score k t) ∧
      score k t 0 = 0 ∧ score k t 1 = 1 ∧ ∀ q : ℝ,
      ρ.condKernel t (Iic q) = ENNReal.ofReal (score k t q) := by
    filter_upwards [reference_conditional_density k, reference_conditional_cdf k] with t ht hc
    let μ := ρ.condKernel t
    have hu : μ = _ := ht
    haveI : NoAtoms μ := by
      constructor
      intro q
      rw [hu, Measure.smul_apply, withDensity_apply _ (measurableSet_singleton q)]
      simp
    have hzero : μ (Ioo (0:ℝ) 1)ᶜ = 0 := by
      rw [hu, Measure.smul_apply, withDensity_apply _ measurableSet_Ioo.compl]
      have h : (∫⁻ u in (Ioo (0:ℝ) 1)ᶜ, referenceDensity k (t,u)) = 0 := by
        have hm : Measurable (referenceDensity k) :=
          measurable_jointDensity _ (measurable_sharePDF _) (Measure.measurable_rnDeriv _ _)
        apply (lintegral_eq_zero_iff (hm.comp (measurable_const.prodMk measurable_id))).mpr
        apply (ae_restrict_iff' measurableSet_Ioo.compl).mpr
        apply ae_of_all
        intro u hu
        change u ∉ Ioo (0:ℝ) 1 at hu
        simp [referenceDensity, jointDensity, sharePDF, hu]
      simp [h]
    have hfun : score k t = cdf μ := by
      funext q
      rw [score, ← hc, cdf_eq_real]
      rfl
    have h0 : μ (Iic 0) = 0 := measure_mono_null (t := (Ioo (0:ℝ) 1)ᶜ) (by intro x hx hm; exact (not_lt_of_ge hx) hm.1) hzero
    have h1 : μ (Iic 1) = 1 := (prob_compl_eq_zero_iff measurableSet_Iic).mp
      (measure_mono_null (t := (Ioo (0:ℝ) 1)ᶜ) (by intro x hx hm; exact hx hm.2.le) hzero)
    rw [hfun]
    exact ⟨continuous_cdf_of_atomless μ, monotone_cdf μ,
      by simp [cdf_eq_real, Measure.real, h0], by simp [cdf_eq_real, Measure.real, h1],
      fun q => (ofReal_cdf μ q).symm⟩
  have h := conditional_pit ρ.fst ρ.condKernel (score k) (measurable_score k) hf hp B hB
  rwa [Measure.disintegrate] at h

#print axioms reference_pit
/-- Exact calibration is preserved by every measurable reweighting depending
only on the augmented statistic. The right side retains the total mass so
the result also applies to an unnormalised tilt. -/
theorem tilted_reference_pit (k : ℕ) {p : ℝ} (hp : p ∈ Ico (0:ℝ) 1)
    (w : ℝ → ℝ≥0∞) (hw : Measurable w) :
    ((referenceJoint k).withDensity (w ∘ Prod.fst)) {z | score k z.1 z.2 ≤ p} =
    ENNReal.ofReal p * ((referenceJoint k).withDensity (w ∘ Prod.fst)) univ := by
  let ρ := referenceJoint k
  let E := {z : ℝ × ℝ | score k z.1 z.2 ≤ p}
  have hE : MeasurableSet E := measurableSet_le (measurable_score k) measurable_const
  have hm : (ρ.restrict E).map Prod.fst = ENNReal.ofReal p • ρ.fst := by
    ext B hB
    rw [Measure.map_apply measurable_fst hB, Measure.restrict_apply (measurable_fst hB),
      Measure.smul_apply]
    exact reference_pit k hp B hB
  have h := lintegral_map (μ := ρ.restrict E) hw (measurable_fst : Measurable (@Prod.fst ℝ ℝ))
  rw [hm, lintegral_smul_measure, smul_eq_mul] at h
  rw [withDensity_apply _ hE, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  change (∫⁻ z, w z.1 ∂ρ.restrict E) = ENNReal.ofReal p * ∫⁻ z, w z.1 ∂ρ
  rw [← h]
  congr 1
  exact lintegral_map hw measurable_fst

#print axioms tilted_reference_pit

end GammaPrediction.Density
