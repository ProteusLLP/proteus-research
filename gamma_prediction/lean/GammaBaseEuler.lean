import GammaBaseMoments
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace GammaPrediction.Denominator

/-- Euler transformation of the product density, before integration.
The factors of 1-z cancel exactly when a+b=1. -/
theorem beta_euler_kernel {a b z u : ℝ} (ha : 0<a) (hb : 0<b) (hab : a+b=1)
    (hz : z ∈ Ioo (0:ℝ) 1) (hu : u ∈ Ioo (0:ℝ) 1) :
    let w := z+(1-z)*u
    (1-z)*(w⁻¹ * betaReal b (z/w) * betaReal a w) = a*b*betaPairKernel a b z u := by
  dsimp only
  let d := 1-z
  let w := z+d*u
  have hd : 0<d := sub_pos.mpr hz.2
  have hw : 0<w := add_pos hz.1 (mul_pos hd hu.1)
  have hw1 : 1-w = d*(1-u) := by dsimp [w,d]; ring
  have hw2 : 1-z/w = d*u/w := by dsimp [w]; field_simp <;> ring
  have hdp : d * d^(b-1)*d^(a-1) = 1 := by
    conv_lhs => lhs; lhs; rw [← Real.rpow_one d]
    rw [← Real.rpow_add hd,← Real.rpow_add hd,show 1+(b-1)+(a-1)=0 by linarith,Real.rpow_zero]
  have hwp : w⁻¹ / w^(b-1) = w^(-b) := by
    rw [← Real.rpow_neg_one,← Real.rpow_sub hw,show -1-(b-1) = -b by ring]
  change d*(w⁻¹ * betaReal b (z/w) * betaReal a w) =
    a*b*(w^(-b)*u^(b-1)*(1-u)^(a-1))
  rw [betaReal,betaReal,hw1,hw2,Real.div_rpow (mul_nonneg hd.le hu.1.le) hw.le,
    Real.mul_rpow hd.le hu.1.le,Real.mul_rpow hd.le (sub_nonneg.mpr hu.2.le)]
  calc
    _ = (d*d^(b-1)*d^(a-1))*(w⁻¹/w^(b-1))*(a*b)*(u^(b-1)*(1-u)^(a-1)) := by ring
    _ = _ := by rw [hdp,hwp]; ring

theorem beta_scaled_density {a b : ℝ} (ha : 0<a) (hb : 0<b) (hab : a+b=1) (z : ℝ) :
    (∫⁻ w, ENNReal.ofReal w⁻¹ * betaPDF b (z/w) ∂betaLaw a) =
      productPDF (betaPairDensity a b) z := by
  let W := fun w : ℝ => ENNReal.ofReal (w⁻¹ * betaReal b (z/w) * betaReal a w)
  have hW : Measurable W := by unfold W betaReal; fun_prop
  by_cases hz : z ∈ Ioo (0:ℝ) 1
  · rw [betaLaw,lintegral_withDensity_eq_lintegral_mul _ (betaPDF_meas a)
      (show Measurable (fun w : ℝ => ENNReal.ofReal w⁻¹ * betaPDF b (z/w)) from measurable_id.inv.ennreal_ofReal.mul ((betaPDF_meas b).comp (measurable_const.div measurable_id)))]
    simp only [Pi.mul_apply,productPDF,indicator_of_mem hz]
    have hfun : (fun w : ℝ => betaPDF a w * (ENNReal.ofReal w⁻¹ * betaPDF b (z/w))) =
        (Ioo z 1).indicator W := by
      funext w
      by_cases hw : w ∈ Ioo (0:ℝ) 1
      · by_cases hzw : z<w
        · have hdiv : z/w ∈ Ioo (0:ℝ) 1 := ⟨div_pos hz.1 hw.1,(div_lt_one hw.1).mpr hzw⟩
          rw [betaPDF,productPDF,indicator_of_mem hw,betaPDF,productPDF,indicator_of_mem hdiv,
            indicator_of_mem (show w ∈ Ioo z 1 from ⟨hzw,hw.2⟩)]
          unfold W
          rw [ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr hw.1.le) (betaReal_nonneg hb hdiv)),
            ENNReal.ofReal_mul (inv_nonneg.mpr hw.1.le)]
          ac_rfl
        · have hdiv : z/w ∉ Ioo (0:ℝ) 1 := fun h => hzw ((div_lt_one hw.1).mp h.2)
          simp [betaPDF,productPDF,hw,hdiv,show w ∉ Ioo z 1 from fun h => hzw h.1]
      · have hw' : w ∉ Ioo z 1 := fun h => hw ⟨hz.1.trans h.1,h.2⟩
        simp [betaPDF,productPDF,hw,hw']
    rw [hfun,lintegral_indicator measurableSet_Ioo]
    let E := fun u : ℝ => z+(1-z)*u
    have hE : E '' Ioo (0:ℝ) 1 = Ioo z 1 := by
      ext w
      constructor
      · rintro ⟨u,hu,rfl⟩
        constructor
        · exact lt_add_of_pos_right _ (mul_pos (sub_pos.mpr hz.2) hu.1)
        · change z+(1-z)*u < 1
          nlinarith [mul_pos (sub_pos.mpr hz.2) (sub_pos.mpr hu.2)]
      · intro hw
        refine ⟨(w-z)/(1-z),⟨div_pos (sub_pos.mpr hw.1) (sub_pos.mpr hz.2), (div_lt_one (sub_pos.mpr hz.2)).mpr (by linarith [hw.2])⟩,?_⟩
        dsimp [E]
        field_simp [sub_ne_zero.mpr hz.2.ne']
    rw [← hE]
    have hder (u : ℝ) : HasDerivAt E (1-z) u := by
      simpa [E] using ((hasDerivAt_id u).const_mul (1-z)).const_add z
    rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume measurableSet_Ioo
      (fun u hu => (hder u).hasDerivWithinAt.hasFDerivWithinAt)
      (by intro u hu v hv he
          dsimp [E] at he
          exact mul_left_cancel₀ (sub_ne_zero.mpr hz.2.ne') (add_left_cancel he))]
    have hEq : (∫⁻ u in Ioo (0:ℝ) 1, ENNReal.ofReal |1-z| * W (E u)) =
        ∫⁻ u in Ioo (0:ℝ) 1, ENNReal.ofReal (a*b*betaPairKernel a b z u) := by
      apply setLIntegral_congr_fun measurableSet_Ioo
      apply ae_of_all
      intro u hu
      rw [abs_of_pos (sub_pos.mpr hz.2)]
      unfold W E
      rw [← ENNReal.ofReal_mul (sub_nonneg.mpr hz.2.le),beta_euler_kernel ha hb hab hz hu]
    simp only [ContinuousLinearMap.det_one_smulRight]
    rw [hEq,← ofReal_integral_eq_lintegral_ofReal ((pair_integrable ha hb hz).const_mul (a*b)) (by
      filter_upwards [ae_restrict_mem (measurableSet_Ioo : MeasurableSet (Ioo (0:ℝ) 1))] with u hu
      have hp := add_pos hz.1 (mul_pos (sub_pos.mpr hz.2) hu.1)
      unfold betaPairKernel
      exact mul_nonneg (mul_nonneg ha.le hb.le) (mul_nonneg (mul_nonneg (Real.rpow_nonneg hp.le _) (Real.rpow_nonneg hu.1.le _)) (Real.rpow_nonneg (sub_nonneg.mpr hu.2.le) _))),
      integral_const_mul]
    rfl
  · rw [productPDF,indicator_of_not_mem hz]
    apply (lintegral_eq_zero_iff
      (measurable_id.inv.ennreal_ofReal.mul ((betaPDF_meas b).comp (measurable_const.div measurable_id)))).mpr
    filter_upwards [betaLaw_support a] with w hw
    have hz' : z/w ∉ Ioo (0:ℝ) 1 := by
      intro h
      exact hz ⟨(div_pos_iff_of_pos_right hw.1).mp h.1,((div_lt_one hw.1).mp h.2).trans hw.2⟩
    simp [betaPDF,productPDF,hz']

/-- The product of independent Beta(1,a) and Beta(1,b), a+b=1, has
the paper's Euler-integral density. The proof does not assume a density
bounded at either endpoint. -/
theorem beta_product_density {a b : ℝ} (ha : 0<a) (hb : 0<b) (hab : a+b=1) :
    mulLaw (betaLaw a) (betaLaw b) = volume.withDensity (productPDF (betaPairDensity a b)) := by
  haveI := betaLaw_prob ha
  haveI := betaLaw_prob hb
  let K := fun z : ℝ × ℝ => ENNReal.ofReal z.1⁻¹ * betaPDF b (z.2/z.1)
  have hK : Measurable K := measurable_fst.inv.ennreal_ofReal.mul ((betaPDF_meas b).comp (measurable_snd.div measurable_fst))
  apply Measure.ext_of_lintegral
  intro h hh
  unfold mulLaw
  have hmul : Measurable (fun z : ℝ × ℝ => z.1*z.2) := measurable_fst.mul measurable_snd
  rw [lintegral_map hh hmul,lintegral_prod _ (show Measurable (fun z : ℝ × ℝ => h (z.1*z.2)) from hh.comp hmul).aemeasurable,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_productPDF (mpair a b)) hh]
  simp only [Pi.mul_apply]
  have hs : (∫⁻ w, ∫⁻ z, h (w*z) ∂betaLaw b ∂betaLaw a) =
      ∫⁻ w, ∫⁻ z, K (w,z)*h z ∂(volume : Measure ℝ) ∂betaLaw a := by
    apply lintegral_congr_ae
    filter_upwards [betaLaw_support a] with w hw
    exact scale_lintegral (betaPDF_meas b) hh hw.1
  have hKh : Measurable (fun z : ℝ × ℝ => K z * h z.2) := hK.mul (hh.comp measurable_snd)
  rw [hs,← lintegral_prod _ hKh.aemeasurable,lintegral_prod_symm _ hKh.aemeasurable]
  apply lintegral_congr
  intro z
  have hm : Measurable (fun w => K (w,z)) := hK.comp (measurable_id.prodMk measurable_const)
  simp only [Prod.snd]
  rw [lintegral_mul_const _ hm]
  rw [beta_scaled_density ha hb hab]
#print axioms beta_product_density
end GammaPrediction.Denominator
