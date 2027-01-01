import GammaBaseBeta
import GammaTwoObservation
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace GammaPrediction.Denominator
open Density

def mulLaw (μ ν : Measure ℝ) : Measure ℝ :=
    (μ.prod ν).map (fun x : ℝ × ℝ => x.1*x.2)

theorem mulLaw_moment (μ ν : Measure ℝ) [SFinite μ] [SFinite ν] (j : ℕ) :
    (∫ x, x^j ∂mulLaw μ ν) = (∫ x, x^j ∂μ) * (∫ x, x^j ∂ν) := by
  unfold mulLaw
  rw [integral_map (measurable_fst.mul measurable_snd).aemeasurable (show Measurable (fun x : ℝ => x^j) from measurable_id.pow_const j).aestronglyMeasurable]
  simp_rw [mul_pow]
  exact integral_prod_mul (fun x : ℝ => x^j) (fun x : ℝ => x^j)

theorem mulLaw_support (μ ν : Measure ℝ) [SFinite μ] [SFinite ν]
    (hμ : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1) (hν : ∀ᵐ x ∂ν, x ∈ Icc (0:ℝ) 1) :
    ∀ᵐ x ∂mulLaw μ ν, x ∈ Icc (0:ℝ) 1 := by
  unfold mulLaw
  rw [ae_map_iff (p := fun x : ℝ => x ∈ Icc (0:ℝ) 1) (measurable_fst.mul measurable_snd).aemeasurable measurableSet_Icc]
  apply (Measure.ae_prod_iff_ae_ae ((measurable_fst.mul measurable_snd) measurableSet_Icc)).2
  filter_upwards [hμ] with x hx
  filter_upwards [hν] with y hy
  exact ⟨mul_nonneg hx.1 hy.1,mul_le_one₀ hx.2 hy.1 hy.2⟩

theorem productLaw_one : productLaw 1 = stickLaw 0 := by
  unfold productLaw stickLaw
  rw [two_dispersion_map, Measure.map_map (show Measurable (fun t : ℝ => Real.exp (-t)) from measurable_id.neg.exp) (measurableJ _)]
  norm_num [Function.comp_def,stick]
  rfl

theorem productLaw_two : productLaw 2 = mulLaw (stickLaw 1) (stickLaw 0) := by
  rw [show (2:ℕ)=1+1 by decide,productLaw_succ,productLaw_one]
  rfl

theorem stick_two {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) :
    stick 2 q = (27/4)*q*(1-q)^2 := by
  have e : -J 2 q =
      (Real.log 3+Real.log 3+Real.log 3) - (Real.log 2+Real.log 2) +
        Real.log q + (Real.log (1-q)+Real.log (1-q)) := by
    unfold J
    norm_num
    ring
  unfold stick
  rw [e,Real.exp_add,Real.exp_add,Real.exp_sub,Real.exp_add,Real.exp_add,Real.exp_add,Real.exp_add,
    Real.exp_log (by norm_num : 0<(3:ℝ)),Real.exp_log (by norm_num : 0<(2:ℝ)),Real.exp_log hq.1,Real.exp_log (sub_pos.mpr hq.2)]
  ring

/-- Beta(1,k+1) share moments with two integer exponents. -/
theorem share_poly_moment (k j m : ℕ) :
    (∫ q, q^j*(1-q)^m ∂shareLaw k) =
      (k+1:ℝ)*B ((j:ℝ)+1) ((m:ℝ)+k+1) := by
  unfold shareLaw
  rw [integral_withDensity_eq_integral_toReal_smul (measurable_sharePDF k)
    (by apply ae_of_all; intro q; by_cases hq : q ∈ Ioo (0:ℝ) 1 <;> simp [sharePDF,hq])]
  have hfun : (fun q : ℝ => (sharePDF k q).toReal • (q^j*(1-q)^m)) =
      (Ioo (0:ℝ) 1).indicator (fun q => (k+1:ℝ)*(q^((j:ℝ)+1-1)*(1-q)^((m:ℝ)+k+1-1))) := by
    funext q
    by_cases hq : q ∈ Ioo (0:ℝ) 1
    · rw [sharePDF,indicator_of_mem hq,ENNReal.toReal_ofReal (mul_nonneg (by positivity) (pow_nonneg (sub_nonneg.mpr hq.2.le) _)),
        indicator_of_mem hq,smul_eq_mul,add_sub_cancel_right,add_sub_cancel_right,Real.rpow_natCast,
        ← Nat.cast_add,Real.rpow_natCast,pow_add]
      ring
    · simp [sharePDF,hq]
  rw [hfun,integral_indicator measurableSet_Ioo,integral_const_mul]
  rfl

theorem stick_zero_moment (j : ℕ) :
    (∫ x, x^j ∂stickLaw 0) = (4:ℝ)^j * B ((j:ℝ)+1) ((j:ℝ)+1) := by
  unfold stickLaw
  rw [integral_map (show Measurable (stick (↑(0:ℕ)+1)) from (measurableJ _).neg.exp).aemeasurable (show Measurable (fun x : ℝ => x^j) from measurable_id.pow_const j).aestronglyMeasurable]
  have he : (∫ q, (stick ((0:ℕ)+1) q)^j ∂shareLaw 0) =
      ∫ q, (4:ℝ)^j * (q^j*(1-q)^j) ∂shareLaw 0 := by
    apply integral_congr_ae
    filter_upwards [shareLaw_supported 0] with q hq
    norm_num only [Nat.cast_zero,zero_add]
    change (Real.exp (-J 1 q))^j = _
    rw [stick_one hq]
    simp [mul_pow,mul_assoc]
  rw [he,integral_const_mul,share_poly_moment]
  norm_num

theorem stick_one_moment (j : ℕ) :
    (∫ x, x^j ∂stickLaw 1) = (27/4:ℝ)^j * (2*B ((j:ℝ)+1) (2*(j:ℝ)+2)) := by
  unfold stickLaw
  rw [integral_map (show Measurable (stick (↑(1:ℕ)+1)) from (measurableJ _).neg.exp).aemeasurable (show Measurable (fun x : ℝ => x^j) from measurable_id.pow_const j).aestronglyMeasurable]
  have he : (∫ q, (stick ((1:ℕ)+1) q)^j ∂shareLaw 1) =
      ∫ q, (27/4:ℝ)^j * (q^j*(1-q)^(2*j)) ∂shareLaw 1 := by
    apply integral_congr_ae
    filter_upwards [shareLaw_supported 1] with q hq
    norm_num only [Nat.cast_one,show (1:ℝ)+1=2 by norm_num]
    rw [stick_two hq]
    simp [mul_pow,pow_mul,mul_assoc]
  rw [he,integral_const_mul,share_poly_moment]
  push_cast
  ring_nf

def actualMoment (j : ℕ) : ℝ :=
  2 * (27:ℝ)^j * Real.Gamma ((j:ℝ)+1)^3 / Real.Gamma (3*(j:ℝ)+3)

def betaMoment (j : ℕ) : ℝ :=
  ((1/3:ℝ)*Real.Gamma ((j:ℝ)+1)*Real.Gamma (1/3)/Real.Gamma ((j:ℝ)+4/3)) *
  ((2/3:ℝ)*Real.Gamma ((j:ℝ)+1)*Real.Gamma (2/3)/Real.Gamma ((j:ℝ)+5/3))

theorem actual_moment_formula (j : ℕ) :
    (∫ z, z^j ∂productLaw 2) = actualMoment j := by
  rw [productLaw_two,mulLaw_moment,stick_one_moment,stick_zero_moment,
    B_gamma (by positivity) (by positivity),B_gamma (by positivity) (by positivity)]
  unfold actualMoment
  rw [show ((j:ℝ)+1)+(2*(j:ℝ)+2)=3*(j:ℝ)+3 by ring,
    show ((j:ℝ)+1)+((j:ℝ)+1)=2*(j:ℝ)+2 by ring]
  have hc : (27/4:ℝ)^j * 4^j = 27^j := by rw [← mul_pow]; norm_num
  have h1 := (Real.Gamma_pos_of_pos (show 0<2*(j:ℝ)+2 by positivity)).ne'
  have h2 := (Real.Gamma_pos_of_pos (show 0<3*(j:ℝ)+3 by positivity)).ne'
  field_simp [h1,h2]
  rw [← hc]
  ring

theorem beta_moment_formula (j : ℕ) :
    (∫ z, z^j ∂mulLaw (betaLaw (1/3)) (betaLaw (2/3))) = betaMoment j := by
  haveI := betaLaw_prob (show 0<(1/3:ℝ) by norm_num)
  haveI := betaLaw_prob (show 0<(2/3:ℝ) by norm_num)
  rw [mulLaw_moment,betaLaw_moment (by norm_num : 0<(1/3:ℝ)),betaLaw_moment (by norm_num : 0<(2/3:ℝ)),
    B_gamma (by positivity) (by norm_num),B_gamma (by positivity) (by norm_num)]
  unfold betaMoment
  rw [show (j:ℝ)+1+1/3=(j:ℝ)+4/3 by ring,show (j:ℝ)+1+2/3=(j:ℝ)+5/3 by ring]
  ring

def momentRatio (j : ℕ) : ℝ := 9*((j:ℝ)+1)^2 / ((3*(j:ℝ)+4)*(3*(j:ℝ)+5))

theorem actualMoment_succ (j : ℕ) : actualMoment (j+1) = momentRatio j * actualMoment j := by
  unfold actualMoment momentRatio
  push_cast
  rw [pow_succ,show (j:ℝ)+1+1=(j:ℝ)+2 by ring,
    show 3*((j:ℝ)+1)+3=3*(j:ℝ)+5+1 by ring,
    Real.Gamma_add_one (show 3*(j:ℝ)+5 ≠ 0 by positivity),
    show 3*(j:ℝ)+5=3*(j:ℝ)+4+1 by ring,
    Real.Gamma_add_one (show 3*(j:ℝ)+4 ≠ 0 by positivity),
    show 3*(j:ℝ)+4=3*(j:ℝ)+3+1 by ring,
    Real.Gamma_add_one (show 3*(j:ℝ)+3 ≠ 0 by positivity),
    show (j:ℝ)+2=(j:ℝ)+1+1 by ring,
    Real.Gamma_add_one (show (j:ℝ)+1 ≠ 0 by positivity)]
  field_simp [(Real.Gamma_pos_of_pos (show 0<3*(j:ℝ)+3 by positivity)).ne']
  ring

theorem betaMoment_succ (j : ℕ) : betaMoment (j+1) = momentRatio j * betaMoment j := by
  unfold betaMoment momentRatio
  push_cast
  rw [show (j:ℝ)+1+4/3=(j:ℝ)+4/3+1 by ring,
    show (j:ℝ)+1+5/3=(j:ℝ)+5/3+1 by ring,
    Real.Gamma_add_one (show (j:ℝ)+4/3 ≠ 0 by positivity),
    Real.Gamma_add_one (show (j:ℝ)+5/3 ≠ 0 by positivity),
    Real.Gamma_add_one (show (j:ℝ)+1 ≠ 0 by positivity)]
  field_simp [(Real.Gamma_pos_of_pos (show 0<(j:ℝ)+4/3 by positivity)).ne',
    (Real.Gamma_pos_of_pos (show 0<(j:ℝ)+5/3 by positivity)).ne']
  ring

theorem actualMoment_eq_betaMoment (j : ℕ) : actualMoment j = betaMoment j := by
  induction j with
  | zero =>
    rw [← actual_moment_formula,← beta_moment_formula]
    haveI := betaLaw_prob (show 0<(1/3:ℝ) by norm_num)
    haveI := betaLaw_prob (show 0<(2/3:ℝ) by norm_num)
    haveI : IsProbabilityMeasure (mulLaw (betaLaw (1/3)) (betaLaw (2/3))) :=
      isProbabilityMeasure_map (measurable_fst.mul measurable_snd).aemeasurable
    haveI : IsProbabilityMeasure (productLaw 2) := isProbabilityMeasure_map measurable_id.neg.exp.aemeasurable
    simp only [pow_zero,integral_const,smul_eq_mul,measureReal_def,measure_univ,ENNReal.toReal_one,mul_one]
  | succ j ih => rw [actualMoment_succ,betaMoment_succ,ih]

#print axioms actualMoment_eq_betaMoment
end GammaPrediction.Denominator
