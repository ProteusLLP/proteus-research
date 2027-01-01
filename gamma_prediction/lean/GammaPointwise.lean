import GammaProductIdentification
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace GammaPrediction.Denominator
open Density Branches

/-- The chosen continuous-on-positive-support version of the past density. -/
def ell (k : ℕ) (t : ℝ) : ℝ := if 0<t then Real.exp (-t) * f k (Real.exp (-t)) else 0

theorem ell_meas (k : ℕ) : Measurable (ell k) := by
  unfold ell
  exact Measurable.ite (measurableSet_lt measurable_const measurable_id)
    (measurable_id.neg.exp.mul ((density_properties k).1.comp measurable_id.neg.exp)) measurable_const

theorem ell_nonneg (k : ℕ) (t : ℝ) : 0 ≤ ell k t := by
  unfold ell
  split_ifs with h
  · exact mul_nonneg (Real.exp_nonneg _) ((density_properties k).2.1 _ ⟨Real.exp_pos _,Real.exp_lt_one_iff.mpr (by linarith)⟩)
  · exact le_rfl

theorem ell_pos (k : ℕ) {t : ℝ} (ht : 0<t) : 0 < ell k t := by
  rw [ell,if_pos ht]
  exact mul_pos (Real.exp_pos _) ((tilted_positive_increasing k).1 _ ht)

theorem ell_cont_support (k : ℕ) {t : ℝ} (ht : t ≠ 0) : ContinuousAt (ell k) t := by
  rcases lt_or_gt_of_ne ht with h|h
  · apply (show ContinuousAt (fun _ : ℝ => (0:ℝ)) t from continuousAt_const).congr
    filter_upwards [gt_mem_nhds h] with u hu
    simp [ell, not_lt.mpr hu.le]
  · have he : ContinuousAt (fun u : ℝ => Real.exp (-u)) t := Real.continuous_exp.continuousAt.comp continuousAt_id.neg
    apply (he.mul ((density_cont k (z := Real.exp (-t)) ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith)⟩).comp (f := fun u : ℝ => Real.exp (-u)) he)).congr
    filter_upwards [lt_mem_nhds h] with u hu
    simp [ell,hu]

theorem tilted_ell (k : ℕ) {t : ℝ} (ht : 0<t) : tilted (ell k) t = f k (Real.exp (-t)) := by
  rw [tilted,ell,if_pos ht,← mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul]

/-- Real joint density using the correctly normalised beta share. -/
def K (k : ℕ) (t q : ℝ) := (k+3:ℝ) * referenceKernel (k+3) (ell k) t q

theorem K_eq (k : ℕ) (t q : ℝ) :
    K k t q = if q ∈ Ioo (0:ℝ) 1 then density (k+3) q * ell k (t-J (k+3) q) else 0 := by
  unfold K referenceKernel density
  by_cases hq : q ∈ Ioo (0:ℝ) 1
  · rw [if_pos hq]
    by_cases h : J (k+3) q ≤ t
    · rw [if_pos ⟨hq,h⟩,mul_assoc]
    · rw [if_neg (not_and_of_not_right _ h),ell,if_neg (by linarith),mul_zero,mul_zero]
  · simp [hq]

theorem K_meas (k : ℕ) : Measurable (fun z : ℝ × ℝ => K k z.1 z.2) := by
  simp_rw [K_eq,density]
  exact Measurable.ite (measurable_snd measurableSet_Ioo)
    (measurable_const.mul ((measurable_const.sub measurable_snd).pow_const _) |>.mul
      ((ell_meas k).comp (measurable_fst.sub ((measurableJ _).comp measurable_snd)))) measurable_const

theorem K_nonneg (k : ℕ) (t q : ℝ) : 0 ≤ K k t q := by
  rw [K_eq]
  split_ifs with h
  · exact mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (sub_nonneg.mpr h.2.le) _)) (ell_nonneg _ _)
  · exact le_rfl

theorem K_bound (k : ℕ) {t : ℝ} (ht : 0<t) (q : ℝ) :
    K k t q ≤ (k+3:ℝ)*f k (Real.exp (-t)) := by
  let g := f k (Real.exp (-t))
  have hg := (tilted_positive_increasing k).1 _ ht
  rw [K_eq]
  split_ifs with hq
  · let v := t-J (k+3) q
    have hvle : v ≤ t := sub_le_self _ (J_nonneg (by positivity) hq)
    have hEll : ell k v ≤ g := by
      unfold ell
      split_ifs with hv
      · have hgt := (tilted_positive_increasing k).1 _ hv
        have hcmp := (tilted_positive_increasing k).2.monotoneOn hv ht hvle
        exact (mul_le_of_le_one_left hgt.le (Real.exp_le_one_iff.mpr (by linarith))).trans hcmp
      · exact hg.le
    have hd : 0 ≤ density (k+3) q := mul_nonneg (by positivity) (Real.rpow_nonneg (sub_nonneg.mpr hq.2.le) _)
    have hd' : density (k+3) q ≤ (k+3:ℝ) := by
      unfold density
      exact mul_le_of_le_one_right (by positivity) (Real.rpow_le_one (sub_nonneg.mpr hq.2.le) (by linarith [hq.1]) (by linarith [Nat.cast_nonneg (α := ℝ) k]))
    exact mul_le_mul hd' hEll (ell_nonneg _ _) (by positivity)
  · exact mul_nonneg (by positivity) hg.le

theorem K_integrable (k : ℕ) {t : ℝ} (ht : 0<t) : Integrable (K k t) := by
  have hm : Measurable (K k t) := (K_meas k).comp (show Measurable (fun q : ℝ => (t,q)) from measurable_const.prodMk measurable_id)
  let B := (k+3:ℝ)*f k (Real.exp (-t))
  have hI : Integrable ((Ioo (0:ℝ) 1).indicator (fun _ => B)) volume :=
    (integrable_indicator_iff measurableSet_Ioo).2 (integrableOn_const.mpr (Or.inr (by simp [Real.volume_Ioo])))
  apply hI.mono' hm.aestronglyMeasurable
  apply ae_of_all
  intro q
  rw [Real.norm_eq_abs,abs_of_nonneg (K_nonneg _ _ _)]
  by_cases hq : q ∈ Ioo (0:ℝ) 1
  · rw [indicator_of_mem hq]; exact K_bound _ ht _
  · rw [indicator_of_not_mem hq,K_eq,if_neg hq]

/-- Pointwise tilted normaliser, not merely an ae identity.
The recursion in product coordinates avoids convolution regularity arguments. -/
theorem K_normalizer (k : ℕ) {t : ℝ} (ht : 0<t) :
    Real.exp t * (∫ q, K k t q) = f (k+1) (Real.exp (-t)) := by
  let z := Real.exp (-t)
  let n : ℝ := k+3
  have hz : z ∈ Ioo (0:ℝ) 1 := ⟨Real.exp_pos _,Real.exp_lt_one_iff.mpr (by linarith)⟩
  obtain ⟨hm,hn,ha⟩ := density_properties k
  have hscaled : Measurable (scaledKernel (f k) z) := by
    unfold scaledKernel
    exact Measurable.ite ((measurableSet_lt measurable_const measurable_id).inter
      (measurableSet_le measurable_id measurable_const))
      (measurable_id.inv.mul (hm.comp (measurable_const.div measurable_id))) measurable_const
  change _ = productDensity (stickLaw (k+2)) (f k) z
  unfold productDensity stickLaw
  rw [integral_map (show Measurable (stick ((↑(k+2):ℝ)+1)) from (measurableJ _).neg.exp).aemeasurable hscaled.aestronglyMeasurable,
    shareLaw, integral_withDensity_eq_integral_toReal_smul (measurable_sharePDF _)
      (by apply ae_of_all; intro q; by_cases hq : q ∈ Ioo (0:ℝ) 1 <;> simp [sharePDF,hq])]
  rw [← integral_const_mul]
  apply integral_congr_ae
  apply ae_of_all
  intro q
  dsimp only
  rw [K_eq]
  by_cases hq : q ∈ Ioo (0:ℝ) 1
  · have hJ := J_nonneg (n := n) (by positivity) hq
    have he : (↑(k+2):ℝ)+1 = n := by dsimp [n]; push_cast; ring
    rw [he,if_pos hq,sharePDF,indicator_of_mem hq,ENNReal.toReal_ofReal (mul_nonneg (by positivity) (pow_nonneg (sub_nonneg.mpr hq.2.le) _)),smul_eq_mul]
    have hb : ((↑(k+2):ℝ)+1)*(1-q)^ (k+2) = density n q := by
      unfold density n
      push_cast
      rw [← Real.rpow_natCast,show (k+3:ℝ)-1 = (↑(k+2):ℝ) by push_cast; ring]
      ring
    rw [hb]
    change Real.exp t * (density n q * ell k (t-J n q)) = density n q * scaledKernel (f k) z (stick n q)
    unfold scaledKernel stick ell
    by_cases h : J n q < t
    · have hcond : z < Real.exp (-J n q) ∧ Real.exp (-J n q) ≤ 1 :=
        ⟨Real.exp_lt_exp.mpr (by linarith),Real.exp_le_one_iff.mpr (by linarith)⟩
      rw [if_pos hcond,if_pos (sub_pos.mpr h),← Real.exp_neg,← Real.exp_sub,show -t - -J n q = -(t-J n q) by ring]
      rw [neg_neg,show Real.exp (J n q) = Real.exp t * Real.exp (-(t-J n q)) by rw [← Real.exp_add]; congr 1; ring]
      ring
    · have hcond : ¬ (z < Real.exp (-J n q) ∧ Real.exp (-J n q) ≤ 1) :=
        fun hh => h (by have := Real.exp_lt_exp.mp hh.1; linarith)
      rw [if_neg hcond,if_neg (not_lt.mpr (sub_nonpos.mpr (le_of_not_gt h))),mul_zero,mul_zero]
  · simp [hq,sharePDF]
#print axioms K_normalizer
end GammaPrediction.Denominator
