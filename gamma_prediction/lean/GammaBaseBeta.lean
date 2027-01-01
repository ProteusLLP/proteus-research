import GammaProductIdentification
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology Interval
noncomputable section
namespace GammaPrediction.Denominator

/-- The real Euler beta integral on its open support. -/
def B (a b : ℝ) : ℝ := ∫ x in Ioo (0:ℝ) 1, x^(a-1)*(1-x)^(b-1)

theorem B_integrable {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    IntegrableOn (fun x : ℝ => x^(a-1)*(1-x)^(b-1)) (Ioo 0 1) := by
  simpa [mul_comm] using (euler_integrable (a := b) (b := a) hb ha)

theorem B_complex (a b : ℝ) :
    (B a b : ℂ) = Complex.betaIntegral (a:ℂ) (b:ℂ) := by
  rw [B,Complex.betaIntegral,intervalIntegral.integral_of_le (zero_le_one : (0:ℝ)≤1),
    integral_Ioc_eq_integral_Ioo]
  have hh : (∫ x in Ioo (0:ℝ) 1, ((x^(a-1)*(1-x)^(b-1):ℝ):ℂ)) =
      (((∫ x : ℝ in Ioo (0:ℝ) 1, x^(a-1)*(1-x)^(b-1)) : ℝ) : ℂ) :=
    integral_ofReal (𝕜 := ℂ) (μ := volume.restrict (Ioo (0:ℝ) 1)) (f := fun x : ℝ => x^(a-1)*(1-x)^(b-1))
  rw [← hh]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro x hx
  dsimp only
  rw [Complex.ofReal_mul,Complex.ofReal_cpow hx.1.le,Complex.ofReal_cpow (sub_nonneg.mpr hx.2.le)]
  push_cast
  rfl

theorem B_gamma {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    B a b = Real.Gamma a * Real.Gamma b / Real.Gamma (a+b) := by
  have h := Complex.Gamma_mul_Gamma_eq_betaIntegral (s := (a:ℂ)) (t := (b:ℂ))
    (by exact_mod_cast ha) (by exact_mod_cast hb)
  rw [← B_complex,← Complex.ofReal_add,Complex.Gamma_ofReal,Complex.Gamma_ofReal,Complex.Gamma_ofReal,
    ← Complex.ofReal_mul,← Complex.ofReal_mul] at h
  exact (eq_div_iff (Real.Gamma_pos_of_pos (add_pos ha hb)).ne').mpr (by
    have hh := Complex.ofReal_injective h
    linarith [mul_comm (Real.Gamma (a+b)) (B a b)])

theorem B_one_left {a : ℝ} (ha : 0<a) : B 1 a = 1/a := by
  rw [B_gamma zero_lt_one ha,Real.Gamma_one,one_mul,add_comm,Real.Gamma_add_one ha.ne']
  field_simp [(Real.Gamma_pos_of_pos ha).ne',ha.ne']
  ring

def betaReal (b x : ℝ) := b*(1-x)^(b-1)
def betaPDF (b : ℝ) := productPDF (betaReal b)
def betaLaw (b : ℝ) := volume.withDensity (betaPDF b)

theorem betaPDF_meas (b : ℝ) : Measurable (betaPDF b) := by
  apply measurable_productPDF
  unfold betaReal
  fun_prop

theorem betaReal_nonneg {b x : ℝ} (hb : 0<b) (hx : x ∈ Ioo (0:ℝ) 1) :
    0 ≤ betaReal b x := mul_nonneg hb.le (Real.rpow_nonneg (sub_nonneg.mpr hx.2.le) _)

/-- A normalised Beta(1,b) law for arbitrary positive real b. -/
theorem betaLaw_prob {b : ℝ} (hb : 0<b) : IsProbabilityMeasure (betaLaw b) := by
  constructor
  rw [betaLaw,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,betaPDF,productPDF,
    lintegral_indicator measurableSet_Ioo]
  have hi : IntegrableOn (betaReal b) (Ioo (0:ℝ) 1) := by
    have h := (B_integrable zero_lt_one hb).const_mul b
    simpa [betaReal,Real.rpow_zero] using h
  rw [← ofReal_integral_eq_lintegral_ofReal hi (by
    filter_upwards [ae_restrict_mem (measurableSet_Ioo : MeasurableSet (Ioo (0:ℝ) 1))] with x hx
    exact betaReal_nonneg hb hx)]
  have h : ∫ x in Ioo (0:ℝ) 1, betaReal b x = b * B 1 b := by
    unfold betaReal B
    rw [integral_const_mul]
    simp
  rw [h,B_one_left hb]
  rw [mul_one_div_cancel hb.ne',ENNReal.ofReal_one]

theorem betaLaw_support (b : ℝ) : ∀ᵐ x ∂betaLaw b, x ∈ Ioo (0:ℝ) 1 := by
  rw [betaLaw,ae_withDensity_iff (betaPDF_meas b)]
  apply ae_of_all
  intro x hx
  by_contra h
  exact hx (by simp [betaPDF,productPDF,h])

/-- Moments, including fractional beta shape. -/
theorem betaLaw_moment {b : ℝ} (hb : 0<b) (j : ℕ) :
    (∫ x, x^j ∂betaLaw b) = b * B ((j:ℝ)+1) b := by
  unfold betaLaw
  rw [integral_withDensity_eq_integral_toReal_smul (betaPDF_meas b)
    (by apply ae_of_all; intro x; by_cases hx : x ∈ Ioo (0:ℝ) 1 <;> simp [betaPDF,productPDF,hx])]
  have hfun : (fun x : ℝ => (betaPDF b x).toReal • x^j) =
      (Ioo (0:ℝ) 1).indicator (fun x => b * (x^((j:ℝ)+1-1)*(1-x)^(b-1))) := by
    funext x
    by_cases hx : x ∈ Ioo (0:ℝ) 1
    · rw [betaPDF,productPDF,indicator_of_mem hx,ENNReal.toReal_ofReal (betaReal_nonneg hb hx)]
      simp only [smul_eq_mul,betaReal,add_sub_cancel_right,Real.rpow_natCast,indicator_of_mem hx]
      ring
    · simp [betaPDF,productPDF,hx]
  rw [hfun,integral_indicator measurableSet_Ioo,integral_const_mul]
  rfl
#print axioms betaLaw_moment
end GammaPrediction.Denominator
