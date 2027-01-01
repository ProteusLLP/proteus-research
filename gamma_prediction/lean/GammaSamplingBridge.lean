import GammaShapeTilt

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace GammaPrediction.Sampling

/-- Positive-support version of a gamma density. We change only its
value at the Lebesgue-null point zero. -/
def positiveGammaPDF (a r : ℝ) : ℝ → ℝ≥0∞ :=
  (Ioi (0:ℝ)).indicator (gammaPDF a r)

theorem measurable_positiveGammaPDF (a r : ℝ) : Measurable (positiveGammaPDF a r) :=
  ((measurable_gammaPDFReal a r).ennreal_ofReal).indicator measurableSet_Ioi

theorem positiveGammaPDF_law (a r : ℝ) :
    volume.withDensity (positiveGammaPDF a r) = gammaMeasure a r := by
  unfold gammaMeasure
  apply withDensity_congr_ae
  have he : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 0 := by
    rw [ae_iff]
    simpa using (measure_singleton (0:ℝ) : volume {0} = 0)
  filter_upwards [he] with x hx
  by_cases h : 0 < x
  · simp [positiveGammaPDF, h]
  · have h' : x < 0 := lt_of_le_of_ne (le_of_not_gt h) hx
    simp [positiveGammaPDF, h, gammaPDF_of_neg h']

/-- Jacobian density of the map (x,y) ↦ (x+y,y/(x+y)). -/
def totalShareDensity (p r : ℝ → ℝ≥0∞) (z : ℝ × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal z.1 * p (z.1*(1-z.2)) * r (z.1*z.2)

theorem measurable_totalShareDensity {p r : ℝ → ℝ≥0∞}
    (hp : Measurable p) (hr : Measurable r) : Measurable (totalShareDensity p r) := by
  unfold totalShareDensity
  exact (measurable_fst.ennreal_ofReal.mul (hp.comp
    (measurable_fst.mul (measurable_const.sub measurable_snd)))).mul
    (hr.comp (measurable_fst.mul measurable_snd))

theorem totalShare_map_density {p r : ℝ → ℝ≥0∞}
    (hp : Measurable p) (hr : Measurable r)
    (hp0 : ∀ t ≤ 0, p t = 0) (hr0 : ∀ t ≤ 0, r t = 0) :
    ((volume.withDensity p).prod (volume.withDensity r)).map
      (fun z : ℝ × ℝ => (z.1+z.2,z.2/(z.1+z.2))) =
      ((volume : Measure ℝ).prod volume).withDensity (totalShareDensity p r) := by
  let T := fun z : ℝ × ℝ => (z.1+z.2,z.2/(z.1+z.2))
  have hT : Measurable T := (measurable_fst.add measurable_snd).prodMk
    (measurable_snd.div (measurable_fst.add measurable_snd))
  rw [prod_withDensity hp hr]
  apply Measure.ext_of_lintegral
  intro g hg
  have hbase : Measurable (fun z : ℝ × ℝ => p z.1 * r z.2) :=
    (hp.comp measurable_fst).mul (hr.comp measurable_snd)
  have htest : Measurable (fun z => g (T z)) := hg.comp hT
  rw [lintegral_map hg hT, lintegral_withDensity_eq_lintegral_mul _ hbase htest,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_totalShareDensity hp hr) hg]
  simp only [Pi.mul_apply]
  rw [lintegral_prod_symm _ (hbase.mul htest).aemeasurable,
    lintegral_prod _ ((measurable_totalShareDensity hp hr).mul hg).aemeasurable]
  let H := fun z : ℝ × ℝ => p (z.1-z.2) * r z.2 * g (z.1,z.2/z.1)
  have hH : Measurable H := ((hp.comp (measurable_fst.sub measurable_snd)).mul
    (hr.comp measurable_snd)).mul (hg.comp (measurable_fst.prodMk
      (measurable_snd.div measurable_fst)))
  have ht : (∫⁻ y, ∫⁻ x, p x * r y * g (x+y,y/(x+y))) =
      ∫⁻ y, ∫⁻ t, H (t,y) := by
    apply lintegral_congr
    intro y
    have h := lintegral_add_right_eq_self (μ := (volume : Measure ℝ))
      (fun t => H (t,y)) y
    simpa [H] using h
  change (∫⁻ y, ∫⁻ x, p x * r y * g (x+y,y/(x+y))) = _
  rw [ht, ← lintegral_prod_symm _ hH.aemeasurable, lintegral_prod _ hH.aemeasurable]
  apply lintegral_congr
  intro t
  by_cases ht : 0 < t
  · have hm : Measurable (fun y => H (t,y)) :=
      hH.comp (measurable_const.prodMk measurable_id)
    have h := lintegral_map (μ := (volume : Measure ℝ)) hm (measurable_const_mul t)
    rw [Real.map_volume_mul_left ht.ne', abs_of_pos (inv_pos.mpr ht),
      lintegral_smul_measure, smul_eq_mul] at h
    have hmul : ENNReal.ofReal t * ENNReal.ofReal t⁻¹ = 1 := by
      rw [← ENNReal.ofReal_mul ht.le, mul_inv_cancel₀ ht.ne', ENNReal.ofReal_one]
    calc
      _ = ENNReal.ofReal t * (∫⁻ y, H (t,t*y)) := by
        rw [← h, ← mul_assoc, hmul, one_mul]
      _ = _ := by
        have hm' : Measurable (fun y => H (t,t*y)) := hm.comp (measurable_const_mul t)
        rw [← lintegral_const_mul _ hm']
        apply lintegral_congr
        intro q
        have he : t*q/t=q := by field_simp
        simp only [H, totalShareDensity, he]
        rw [show t-t*q=t*(1-q) by ring]
        ac_rfl
  · have hzero : ∀ y : ℝ, H (t,y) = 0 := by
      intro y
      by_cases hy : y ≤ 0
      · simp [H, hr0 y hy]
      · have hty : t-y ≤ 0 := by linarith
        simp [H, hp0 _ hty]
    simp [hzero, totalShareDensity, ENNReal.ofReal_eq_zero.mpr (le_of_not_gt ht)]

/-- Algebraic beta-gamma factorisation, including the Jacobian t. -/
theorem gamma_beta_factor {a b r t q : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hr : 0 < r) (ht : 0 < t) (hq : q ∈ Ioo (0:ℝ) 1) :
    t * gammaPDFReal a r (t*(1-q)) * gammaPDFReal b r (t*q) =
      gammaPDFReal (a+b) r t *
        (Real.Gamma (a+b)/(Real.Gamma a*Real.Gamma b) *
          ((1-q)^(a-1)*q^(b-1))) := by
  have hq' := sub_pos.mpr hq.2
  simp only [gammaPDFReal, if_pos (mul_pos ht hq').le, if_pos (mul_pos ht hq.1).le,
    if_pos ht.le, Real.mul_rpow ht.le hq'.le, Real.mul_rpow ht.le hq.1.le,
    Real.rpow_add hr, show -(r * (t * (1-q))) + -(r * (t*q)) = -(r*t) by ring]
  have hp : t * t^(a-1) * t^(b-1) = t^(a+b-1) := by
    conv_lhs => lhs; lhs; rw [← Real.rpow_one t]
    rw [← Real.rpow_add ht, ← Real.rpow_add ht]
    congr 1
    ring
  have hE : Real.exp (-(r*(t*(1-q)))) * Real.exp (-(r*(t*q))) = Real.exp (-(r*t)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have haG := Real.Gamma_pos_of_pos ha
  have hbG := Real.Gamma_pos_of_pos hb
  have habG := Real.Gamma_pos_of_pos (add_pos ha hb)
  calc
    _ = ((r^a*r^b) * (t * t^(a-1) * t^(b-1)) * ((1-q)^(a-1)*q^(b-1)) *
      (Real.exp (-(r*(t*(1-q)))) * Real.exp (-(r*(t*q))))) /
      (Real.Gamma a * Real.Gamma b) := by
        field_simp [haG.ne',hbG.ne']
        ring
    _ = _ := by
      rw [hp,hE]
      field_simp [haG.ne',hbG.ne',habG.ne']
      ring

/-- Beta-gamma independence for a pair with shapes nα and α, and an
arbitrary common positive rate. -/
theorem gamma_totalShare {n α r : ℝ} (hn : 0 < n) (hα : 0 < α) (hr : 0 < r) :
    ((gammaMeasure (n*α) r).prod (gammaMeasure α r)).map
      (fun z : ℝ × ℝ => (z.1+z.2,z.2/(z.1+z.2))) =
      (gammaMeasure ((n+1)*α) r).prod
        (volume.withDensity (Density.shapeSharePDF n α)) := by
  rw [← positiveGammaPDF_law (n*α) r, ← positiveGammaPDF_law α r,
    ← positiveGammaPDF_law ((n+1)*α) r]
  rw [totalShare_map_density (measurable_positiveGammaPDF _ _) (measurable_positiveGammaPDF _ _)
    (fun t ht => by simp [positiveGammaPDF, not_lt.mpr ht])
    (fun t ht => by simp [positiveGammaPDF, not_lt.mpr ht]),
    prod_withDensity (measurable_positiveGammaPDF _ _) (Density.measurable_shapeSharePDF _ _)]
  congr 1
  funext z
  obtain ⟨t,q⟩ := z
  by_cases ht : 0 < t
  · by_cases hq : q ∈ Ioo (0:ℝ) 1
    · have hqt := mul_pos ht hq.1
      have hq't := mul_pos ht (sub_pos.mpr hq.2)
      simp only [totalShareDensity, positiveGammaPDF,
        indicator_of_mem (show t ∈ Ioi (0:ℝ) from ht),
        indicator_of_mem (show t*q ∈ Ioi (0:ℝ) from hqt),
        indicator_of_mem (show t*(1-q) ∈ Ioi (0:ℝ) from hq't), Density.shapeSharePDF, indicator_of_mem hq,
        gammaPDF, ← ENNReal.ofReal_mul ht.le,
        ← ENNReal.ofReal_mul (mul_nonneg ht.le (gammaPDFReal_nonneg (mul_pos hn hα) hr _)),
        ← ENNReal.ofReal_mul (gammaPDFReal_nonneg (mul_pos (by linarith : 0<n+1) hα) hr _)]
      have h := gamma_beta_factor (a := n*α) (b := α) (mul_pos hn hα) hα hr ht hq
      rw [show (n*α)+α=(n+1)*α by ring] at h
      rw [h]
      congr 2
      ring
    · simp only [Density.shapeSharePDF, indicator_of_not_mem hq, mul_zero]
      rcases le_or_gt q 0 with hq0 | hq0
      · have he := mul_nonpos_of_nonneg_of_nonpos ht.le hq0
        simp [totalShareDensity, positiveGammaPDF, not_lt.mpr he]
      · have he : 1 ≤ q := le_of_not_gt (fun hq1 => hq ⟨hq0,hq1⟩)
        have htq := mul_nonpos_of_nonneg_of_nonpos ht.le (sub_nonpos.mpr he)
        simp [totalShareDensity, positiveGammaPDF, not_lt.mpr htq]
  · simp [totalShareDensity, positiveGammaPDF, ht, ENNReal.ofReal_eq_zero.mpr (le_of_not_gt ht)]

#print axioms gamma_totalShare
#print axioms totalShare_map_density
#print axioms gamma_beta_factor
end GammaPrediction.Sampling
