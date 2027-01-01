import GammaProductIdentification
import Mathlib.Analysis.SpecialFunctions.Integrals
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology Interval
noncomputable section
namespace GammaPrediction.Denominator

/-- Logarithmic divergence of the base Euler density. -/
theorem base_log_lower {z : ℝ} (hz : z ∈ Ioo (0:ℝ) (1/2)) :
    (2/9 : ℝ) * (2:ℝ)^(-(2/3:ℝ)) * Real.log ((1/2)/z) ≤ f 0 z := by
  have hz' : z ∈ Ioo (0:ℝ) 1 := ⟨hz.1, hz.2.trans (by norm_num)⟩
  let C := (2:ℝ)^(-(2/3:ℝ))
  let K := betaPairKernel (1/3) (2/3) z
  have hK := pair_integrable (a := 1/3) (b := 2/3) (by norm_num) (by norm_num) hz'
  have hsub : Ioo z (1/2) ⊆ Ioo (0:ℝ) 1 := fun u hu =>
    ⟨hz.1.trans hu.1, hu.2.trans (by norm_num)⟩
  have hmono : ∀ u ∈ Ioo z (1/2), C * u⁻¹ ≤ K u := by
    intro u hu
    have hu0 := hz.1.trans hu.1
    have hu1 : u < 1 := hu.2.trans (by norm_num)
    have hpos : 0 < z+(1-z)*u := add_pos hz.1 (mul_pos (sub_pos.mpr hz'.2) hu0)
    have hle : z+(1-z)*u ≤ 2*u := by nlinarith [mul_nonneg hz.1.le hu0.le, hu.1]
    have hA := Real.rpow_le_rpow_of_nonpos hpos hle (by norm_num : -(2/3:ℝ) ≤ 0)
    have hB : 1 ≤ (1-u)^((1/3:ℝ)-1) := by
      calc
        (1 : ℝ) = (1:ℝ)^((1/3:ℝ)-1) := (Real.one_rpow _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hu1) (show 1-u ≤ 1 by linarith) (show (1/3:ℝ)-1 ≤ 0 by norm_num)
    have he : (2*u)^(-(2/3:ℝ)) * u^((2/3:ℝ)-1) = C * u⁻¹ := by
      rw [Real.mul_rpow (by norm_num : 0 ≤ (2:ℝ)) hu0.le, mul_assoc,
        ← Real.rpow_add hu0, show -(2/3:ℝ)+(2/3-1) = -1 by ring, Real.rpow_neg_one]
    calc
      C * u⁻¹ = _ := he.symm
      _ ≤ (z+(1-z)*u)^(-(2/3:ℝ)) * u^((2/3:ℝ)-1) :=
        mul_le_mul_of_nonneg_right hA (Real.rpow_nonneg hu0.le _)
      _ ≤ K u := by
        unfold K betaPairKernel
        exact le_mul_of_one_le_right (by positivity) hB
  have hInt : IntegrableOn (fun u : ℝ => C*u⁻¹) (Ioo z (1/2)) := by
    have hc : ContinuousOn (fun u : ℝ => C*u⁻¹) (Icc z (1/2)) := continuousOn_const.mul (continuousOn_id.inv₀ (fun u hu => (hz.1.trans_le hu.1).ne'))
    exact hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hL := setIntegral_mono_on hInt (hK.mono_set hsub) measurableSet_Ioo hmono
  have hR := setIntegral_mono_set hK (by
    filter_upwards [ae_restrict_mem (measurableSet_Ioo : MeasurableSet (Ioo (0:ℝ) 1))] with u hu
    unfold betaPairKernel
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (add_nonneg hz.1.le (mul_nonneg (sub_nonneg.mpr hz'.2.le) hu.1.le)) _) (Real.rpow_nonneg hu.1.le _)) (Real.rpow_nonneg (sub_nonneg.mpr hu.2.le) _)) (Eventually.of_forall hsub)
  have hEval : (∫ u in Ioo z (1/2), C*u⁻¹) = C * Real.log ((1/2)/z) := by
    rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hz.2.le,
      integral_inv_of_pos hz.1 (by norm_num)]
  rw [hEval] at hL
  change _ ≤ (1/3:ℝ)*(2/3) * ∫ u in Ioo (0:ℝ) 1, K u
  rw [show (1/3:ℝ)*(2/3) = 2/9 by norm_num, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hL.trans hR) (by norm_num)

theorem tilted_tendsto_atTop (k : ℕ) : Tendsto (fun t : ℝ => f k (Real.exp (-t))) atTop atTop := by
  induction k with
  | zero =>
    rw [tendsto_atTop]
    intro M
    let C := (2/9:ℝ)*(2:ℝ)^(-(2/3:ℝ))
    have hC : 0 < C := by dsimp [C]; positivity
    filter_upwards [eventually_ge_atTop (max (Real.log 2 + 1) (M/C + Real.log 2))] with t ht
    have hz : Real.exp (-t) ∈ Ioo (0:ℝ) (1/2) := by
      refine ⟨Real.exp_pos _,?_⟩
      rw [← Real.exp_log (show 0 < (1/2:ℝ) by norm_num),Real.exp_lt_exp,Real.log_div (by norm_num) (by norm_num),Real.log_one]
      have := (le_max_left (Real.log 2+1) (M/C+Real.log 2)).trans ht
      linarith
    have he := base_log_lower hz
    rw [Real.log_div (by norm_num) (Real.exp_ne_zero _),Real.log_exp,
      Real.log_div (by norm_num) (by norm_num),Real.log_one] at he
    have hc := (le_max_right (Real.log 2+1) (M/C+Real.log 2)).trans ht
    have hh : M ≤ C*(t-Real.log 2) := by
      rw [mul_comm, ← div_le_iff₀ hC]
      linarith
    exact hh.trans (by simpa [C,sub_eq_add_neg,add_comm] using he)
  | succ k ih =>
    let μ := stickLaw (k+2)
    let A := Ioo (1/2:ℝ) 1
    have hμ : 0 < μ.real A := by
      exact ENNReal.toReal_pos (mass_near_one _ (by constructor <;> norm_num)) (measure_ne_top _ _)
    rw [tendsto_atTop] at ih ⊢
    intro M
    have he := ih (M/μ.real A)
    have hm : ∀ᶠ t : ℝ in atTop, M/μ.real A ≤ f k (Real.exp (-(t-Real.log 2))) :=
      (tendsto_atTop_add_const_right _ _ tendsto_id).eventually he
    filter_upwards [hm,eventually_gt_atTop (Real.log 2)] with t ht htl
    let z := Real.exp (-t)
    have hz : z ∈ Ioo (0:ℝ) (1/2) := by
      refine ⟨Real.exp_pos _,?_⟩
      rw [← Real.exp_log (show 0 < (1/2:ℝ) by norm_num),Real.exp_lt_exp,Real.log_div (by norm_num) (by norm_num),Real.log_one]
      linarith
    have hz' : z ∈ Ioo (0:ℝ) 1 := ⟨hz.1,hz.2.trans (by norm_num)⟩
    have hz2 : 2*z ∈ Ioo (0:ℝ) 1 := ⟨by positivity,by linarith [hz.2]⟩
    have hExp : Real.exp (-(t-Real.log 2)) = 2*z := by
      rw [show -(t-Real.log 2) = Real.log 2 + (-t) by ring,Real.exp_add,Real.exp_log (by norm_num)]
    rw [hExp] at ht
    obtain ⟨hmg,hng,hag⟩ := density_properties k
    have hI := scaled_integrable μ hmg hng hag hz'
    have hcompare : ∀ w ∈ A, f k (2*z) ≤ scaledKernel (f k) z w := by
      intro w hw
      have hw0 : 0 < w := by linarith [hw.1]
      have hzw : z < w := hz.2.trans hw.1
      have hu : z/w ∈ Ioo (0:ℝ) 1 := ⟨div_pos hz.1 hw0,(div_lt_one hw0).mpr hzw⟩
      have hle : z/w ≤ 2*z := (div_le_iff₀ hw0).mpr (by nlinarith [mul_nonneg hz.1.le (sub_nonneg.mpr hw.1.le)])
      have hi : 1 ≤ w⁻¹ := (one_le_inv₀ hw0).mpr hw.2.le
      rw [scaledKernel,if_pos ⟨hzw,hw.2.le⟩]
      exact (hag.antitoneOn hu hz2 hle).trans (le_mul_of_one_le_left (hng _ hu) hi)
    have h1 := setIntegral_mono_on (integrable_const (f k (2*z))) hI.integrableOn measurableSet_Ioo hcompare
    rw [setIntegral_const, smul_eq_mul] at h1
    have h2 := setIntegral_le_integral hI (by
      apply ae_of_all
      intro w
      unfold scaledKernel
      split_ifs with hw
      · have hw0 := hz.1.trans hw.1
        exact mul_nonneg (inv_nonneg.mpr hw0.le) (hng _ ⟨div_pos hz.1 hw0,(div_lt_one hw0).mpr hw.1⟩)
      · exact le_rfl) (s := A)
    change M ≤ productDensity μ (f k) z
    unfold productDensity
    exact ((div_le_iff₀ hμ).mp ht).trans (by simpa only [A, mul_comm (μ.real (Ioo (1/2:ℝ) 1))] using h1.trans h2)
#print axioms tilted_tendsto_atTop
end GammaPrediction.Denominator
