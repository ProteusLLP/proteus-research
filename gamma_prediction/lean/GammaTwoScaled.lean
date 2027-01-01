import GammaTwoIntegrability
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace GammaPrediction.Denominator
open Branches Density

theorem twoDelta_pos {δ : ℝ → ℝ} (hd : δ = deltaMinus 2 ∨ δ = deltaPlus 2) {v : ℝ} (hv : 0<v) : 0<δ v := by
  rcases hd with rfl|rfl
  · exact (deltaMinus_range (by norm_num) hv).1
  · exact (deltaPlus_range (by norm_num) hv).1

theorem twoDelta_cont {δ : ℝ → ℝ} (hd : δ = deltaMinus 2 ∨ δ = deltaPlus 2) {v : ℝ} (hv : 0<v) : ContinuousAt δ v := by
  rcases hd with rfl|rfl
  · exact deltaMinus_cont (by norm_num) hv
  · exact deltaPlus_cont (by norm_num) hv

theorem twoScaled_integrable {δ : ℝ → ℝ} (hd : δ = deltaMinus 2 ∨ δ = deltaPlus 2)
    {s a : ℝ} (hs : 0<s) (ha : 0≤a) : IntegrableOn (twoScaled δ s a) (Ioo 0 1) := by
  apply (twoEnvelope_integrable s).mono'
  · apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioo
    intro u hu
    have hv : 0<s*(1-u) := mul_pos hs (sub_pos.mpr hu.2)
    have hr : 0<a+s*u := add_pos_of_nonneg_of_pos ha (mul_pos hs hu.1)
    exact (continuousAt_const.mul (((tiltedTwo_cont hv).comp (f := fun z : ℝ => s*(1-z)) (by fun_prop)).div
      ((twoDelta_cont hd hr).comp (f := fun z : ℝ => a+s*z) (by fun_prop)) (twoDelta_pos hd hr).ne')).continuousWithinAt
  · filter_upwards [ae_restrict_mem (measurableSet_Ioo : MeasurableSet (Ioo (0:ℝ) 1))] with u hu
    exact twoScaled_bound hd hs le_rfl ha hu

theorem branchTwo_integrable {δ : ℝ → ℝ} (hd : δ = deltaMinus 2 ∨ δ = deltaPlus 2)
    {s a : ℝ} (hs : 0<s) (ha : 0≤a) :
    IntegrableOn (fun r => tilted ellTwo (s-r)/δ (a+r)) (Ioo 0 s) := by
  let H := fun r => tilted ellTwo (s-r)/δ (a+r)
  have he : (fun u => s⁻¹ * twoScaled δ s a u) = fun u => H (s*u) := by
    funext u
    simp only [twoScaled,H,show s*(1-u)=s-s*u by ring,← mul_assoc,inv_mul_cancel₀ hs.ne',one_mul]
  have hi : IntegrableOn (fun u => H (s*u)) (Ioo 0 1) := by
    rw [← he]
    exact (twoScaled_integrable hd hs ha).const_mul _
  rw [← integrable_indicator_iff measurableSet_Ioo] at hi ⊢
  apply (integrable_comp_mul_left_iff _ hs.ne').1
  convert hi using 1
  funext u
  have hmem : s*u ∈ Ioo 0 s ↔ u ∈ Ioo (0:ℝ) 1 := by
    simp only [mem_Ioo]
    constructor
    · intro h
      exact ⟨pos_of_mul_pos_right h.1 hs.le, (mul_lt_mul_left hs).1 (by simpa using h.2)⟩
    · intro h
      exact ⟨mul_pos hs h.1,by simpa using mul_lt_mul_of_pos_left h.2 hs⟩
  by_cases hu : u ∈ Ioo (0:ℝ) 1 <;> simp [indicator_apply,hu,hmem,H]

theorem branchTwo_scaled {δ : ℝ → ℝ} {s a : ℝ} (hs : 0<s) :
    branchNumerator s (tilted ellTwo) δ a = ∫ u in Ioo (0:ℝ) 1, twoScaled δ s a u := by
  let H := fun r => tilted ellTwo (s-r)/δ (a+r)
  have h := intervalIntegral.smul_integral_comp_mul_left H (a := 0) (b := 1) s
  rw [mul_zero,mul_one,intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le hs.le,
    integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo] at h
  rw [branchNumerator,← h,smul_eq_mul,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro u hu
  simp only [twoScaled,H]
  rw [show s*(1-u)=s-s*u by ring]

theorem branchTwo_cont {δ : ℝ → ℝ} (hd : δ = deltaMinus 2 ∨ δ = deltaPlus 2)
    {s : ℝ} (hs : 0<s) : ContinuousAt (fun t => branchNumerator t (tilted ellTwo) δ 0) s := by
  apply ContinuousAt.congr (f := fun t => ∫ u in Ioo (0:ℝ) 1, twoScaled δ t 0 u)
  · apply continuousAt_of_dominated (bound := twoEnvelope (s+1))
    · filter_upwards [Ioi_mem_nhds hs] with t ht
      exact (twoScaled_integrable hd ht le_rfl).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhds hs (show s<s+1 by linarith)] with t ht
      filter_upwards [ae_restrict_mem (measurableSet_Ioo : MeasurableSet (Ioo (0:ℝ) 1))] with u hu
      exact twoScaled_bound hd ht.1 ht.2.le le_rfl hu
    · exact twoEnvelope_integrable _
    · filter_upwards [ae_restrict_mem (measurableSet_Ioo : MeasurableSet (Ioo (0:ℝ) 1))] with u hu
      exact continuousAt_id.mul (((tiltedTwo_cont (mul_pos hs (sub_pos.mpr hu.2))).comp
        (f := fun t : ℝ => t*(1-u)) (by fun_prop)).div
        ((twoDelta_cont hd (show 0<0+s*u by simpa using mul_pos hs hu.1)).comp
        (f := fun t : ℝ => 0+t*u) (by fun_prop))
        (twoDelta_pos hd (show 0<0+s*u by simpa using mul_pos hs hu.1)).ne')
  · filter_upwards [Ioi_mem_nhds hs] with t ht
    exact (branchTwo_scaled ht).symm

#print axioms branchTwo_integrable
#print axioms branchTwo_cont
end GammaPrediction.Denominator
