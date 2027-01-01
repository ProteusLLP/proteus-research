import GammaBaseIdentity
import GammaTwoCalibration
import GammaBranchContinuity
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace GammaPrediction.Denominator
open Branches Density

theorem two_delta_bounds {v : ℝ} (hv : 0<v) :
    Real.sqrt (1-Real.exp (-v)) ≤ deltaMinus 2 v ∧
      Real.sqrt (1-Real.exp (-v)) ≤ deltaPlus 2 v := by
  have hn : 0<(2:ℝ) := by norm_num
  obtain ⟨hm,hmJ⟩ := minus_spec hn hv
  obtain ⟨hp,hpJ⟩ := plus_spec hn hv
  have hl := stick_two ⟨hm.1,hm.2.trans (centre_mem hn).2⟩
  have hr := stick_two ⟨(centre_mem hn).1.trans hp.1,hp.2⟩
  unfold stick at hl hr
  rw [hmJ] at hl
  rw [hpJ] at hr
  have hdm := deltaMinus_range hn hv
  have hdp := deltaPlus_range hn hv
  constructor
  · apply (Real.sqrt_le_left hdm.1.le).2
    have he : 1-Real.exp (-v) = (deltaMinus 2 v)^2*(3+deltaMinus 2 v)/4 := by
      rw [hl,deltaMinus]; ring
    rw [he]
    nlinarith [mul_nonneg (sq_nonneg (deltaMinus 2 v)) (sub_nonneg.mpr hdm.2.le)]
  · apply (Real.sqrt_le_left hdp.1.le).2
    have he : 1-Real.exp (-v) = (deltaPlus 2 v)^2*(3-deltaPlus 2 v)/4 := by
      rw [hr,deltaPlus]; ring
    rw [he]
    nlinarith [mul_nonneg (sq_nonneg (deltaPlus 2 v)) hdp.1.le]

theorem exp_gap_bound {v M : ℝ} (hv : 0<v) (hM : v≤M) :
    Real.sqrt v / Real.sqrt (1+M) ≤ Real.sqrt (1-Real.exp (-v)) := by
  have hM' : 0<1+M := by linarith
  rw [← Real.sqrt_div hv.le]
  apply Real.sqrt_le_sqrt
  have he := Real.add_one_le_exp v
  have h : Real.exp (-v) ≤ 1/(1+v) := by
    rw [Real.exp_neg,one_div]
    exact inv_anti₀ (by linarith) (by linarith)
  calc
    v/(1+M) ≤ v/(1+v) := div_le_div_of_nonneg_left hv.le (by linarith) (by linarith)
    _ = 1-1/(1+v) := by field_simp <;> ring
    _ ≤ 1-Real.exp (-v) := by linarith

theorem tiltedTwo_eq {v : ℝ} (hv : 0<v) :
    tilted ellTwo v = 1/(2*Real.sqrt (1-Real.exp (-v))) := by
  rw [tilted,ellTwo,if_pos hv,← mul_div_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero]

theorem tiltedTwo_pos {v : ℝ} (hv : 0<v) : 0 < tilted ellTwo v :=
  mul_pos (Real.exp_pos _) (ellTwo_pos hv)

theorem tiltedTwo_cont {v : ℝ} (hv : 0<v) : ContinuousAt (tilted ellTwo) v := by
  apply ContinuousAt.congr (f := fun z : ℝ => 1/(2*Real.sqrt (1-Real.exp (-z))))
  · apply continuousAt_const.div (by fun_prop)
    exact (mul_pos (by norm_num) (Real.sqrt_pos.2 (sub_pos.2 (Real.exp_lt_one_iff.mpr (by linarith))))).ne'
  · filter_upwards [Ioi_mem_nhds hv] with z hz
    exact (tiltedTwo_eq hz).symm

def twoEnvelope (M u : ℝ) := ((1+M)/2)*(u^((1/2:ℝ)-1)*(1-u)^((1/2:ℝ)-1))
def twoScaled (δ : ℝ → ℝ) (s a u : ℝ) := s*(tilted ellTwo (s*(1-u))/δ (a+s*u))

theorem twoEnvelope_integrable (M : ℝ) : IntegrableOn (twoEnvelope M) (Ioo 0 1) :=
  (B_integrable (by norm_num : 0<(1/2:ℝ)) (by norm_num : 0<(1/2:ℝ))).const_mul _

theorem twoScaled_bound {δ : ℝ → ℝ} (hd : δ = deltaMinus 2 ∨ δ = deltaPlus 2)
    {s M a u : ℝ} (hs : 0<s) (hsM : s≤M) (ha : 0≤a) (hu : u ∈ Ioo (0:ℝ) 1) :
    ‖twoScaled δ s a u‖ ≤ twoEnvelope M u := by
  have hsu : 0<s*u := mul_pos hs hu.1
  have hsv : 0<s*(1-u) := mul_pos hs (sub_pos.mpr hu.2)
  have hM : 0<1+M := by linarith
  have hm : MonotoneOn δ (Ioi 0) := by
    rcases hd with rfl|rfl
    · exact (delta_increasing (by norm_num : 0<(2:ℝ))).1.monotoneOn
    · exact (delta_increasing (by norm_num : 0<(2:ℝ))).2.monotoneOn
  have hδ : ∀ v>0, Real.sqrt (1-Real.exp (-v)) ≤ δ v := by
    intro v hv
    rcases hd with rfl|rfl
    · exact (two_delta_bounds hv).1
    · exact (two_delta_bounds hv).2
  have hA : Real.sqrt (s*u)/Real.sqrt (1+M) ≤ δ (a+s*u) :=
    (exp_gap_bound hsu (le_trans (mul_le_of_le_one_right hs.le hu.2.le) hsM)).trans
      ((hδ _ hsu).trans (hm hsu (add_pos_of_nonneg_of_pos ha hsu) (by linarith)))
  have hB := exp_gap_bound hsv (le_trans (mul_le_of_le_one_right hs.le (by linarith [hu.1])) hsM)
  have hAu : 0<Real.sqrt (s*u)/Real.sqrt (1+M) := div_pos (Real.sqrt_pos.2 hsu) (Real.sqrt_pos.2 hM)
  have hBu : 0<Real.sqrt (s*(1-u))/Real.sqrt (1+M) := div_pos (Real.sqrt_pos.2 hsv) (Real.sqrt_pos.2 hM)
  have hprod := mul_le_mul hB hA hAu.le (hBu.trans_le hB).le
  rw [twoScaled,Real.norm_eq_abs,tiltedTwo_eq hsv,div_div,← mul_div_assoc,mul_one]
  rw [abs_of_nonneg (div_nonneg hs.le (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (hAu.trans_le hA).le))]
  calc
    s/(2*Real.sqrt (1-Real.exp (-(s*(1-u))))*δ (a+s*u)) ≤ s/(2*(Real.sqrt (s*(1-u))/Real.sqrt (1+M) * (Real.sqrt (s*u)/Real.sqrt (1+M)))) := by
      apply div_le_div_of_nonneg_left hs.le (mul_pos (by norm_num) (mul_pos hBu hAu))
      nlinarith [hprod]
    _ = twoEnvelope M u := by
      rw [Real.sqrt_mul hs.le,Real.sqrt_mul hs.le,twoEnvelope]
      rw [show (1/2:ℝ)-1 = -(1/2) by norm_num]
      rw [Real.rpow_neg hu.1.le,Real.rpow_neg (sub_nonneg.mpr hu.2.le),← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow]
      field_simp [(Real.sqrt_pos.2 hs).ne', (Real.sqrt_pos.2 hu.1).ne',
        (Real.sqrt_pos.2 (sub_pos.mpr hu.2)).ne', (Real.sqrt_pos.2 hM).ne']
      have h1 := Real.sq_sqrt hs.le
      have h2 := Real.sq_sqrt hM.le
      ring_nf
      rw [h1]
      ring

#print axioms twoScaled_bound
end GammaPrediction.Denominator
