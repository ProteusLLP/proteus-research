import GammaTwoScaled
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace GammaPrediction.Denominator
open Branches Density

theorem twoTail_lintegral {s a : ℝ} (hs : 0<s) (ha : 0≤a)
    {S : Set ℝ} {inv δ : ℝ → ℝ}
    (hS : S ⊆ Ioo (0:ℝ) 1) (hSm : MeasurableSet S)
    (hd : δ = deltaMinus 2 ∨ δ = deltaPlus 2)
    (habs : ∀ v>0, |(2+1)*inv v-1| = δ v)
    (hformula : (∫⁻ q in S ∩ J 2 ⁻¹' Ioo a (a+s),
        ENNReal.ofReal (density 2 q) * ENNReal.ofReal (ellTwo (a+s-J 2 q))) =
      ∫⁻ u in Ioo 0 s, ENNReal.ofReal (branchConstant 2 * Real.exp (-(u+a)) / |(2+1)*inv (u+a)-1|) * ENNReal.ofReal (ellTwo (s-u))) :
    ENNReal.ofReal (Real.exp (a+s)) *
      ∫⁻ q in S ∩ J 2 ⁻¹' Ioo a (a+s), ENNReal.ofReal (KTwo (a+s) q) =
      ENNReal.ofReal (branchConstant 2 * branchNumerator s (tilted ellTwo) δ a) := by
  have hn : 0<(2:ℝ) := by norm_num
  have hc := branchConstant_pos hn
  have he : (∫⁻ q in S ∩ J 2 ⁻¹' Ioo a (a+s), ENNReal.ofReal (KTwo (a+s) q)) =
      ∫⁻ q in S ∩ J 2 ⁻¹' Ioo a (a+s), ENNReal.ofReal (density 2 q) * ENNReal.ofReal (ellTwo (a+s-J 2 q)) := by
    apply setLIntegral_congr_fun (hSm.inter (measurableJ _ measurableSet_Ioo))
    apply ae_of_all
    intro q hq
    rw [KTwo_eq,if_pos (hS hq.1),ENNReal.ofReal_mul (mul_nonneg (by norm_num) (sub_nonneg.mpr (hS hq.1).2.le))]
    norm_num [density,Real.rpow_one]
  rw [he,hformula,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,branchNumerator,← integral_const_mul]
  rw [ofReal_integral_eq_lintegral_ofReal ((branchTwo_integrable hd hs ha).const_mul _) (by
    filter_upwards [ae_restrict_mem (measurableSet_Ioo : MeasurableSet (Ioo (0:ℝ) s))] with u hu
    exact mul_nonneg hc.le (div_nonneg (tiltedTwo_pos (sub_pos.mpr hu.2)).le (twoDelta_pos hd (add_pos_of_nonneg_of_pos ha hu.1)).le))]
  apply setLIntegral_congr_fun measurableSet_Ioo
  apply ae_of_all
  intro u hu
  rw [habs _ (add_pos_of_pos_of_nonneg hu.1 ha),← mul_assoc,← ENNReal.ofReal_mul (Real.exp_nonneg _),
    ← ENNReal.ofReal_mul (mul_nonneg (Real.exp_nonneg _) (div_nonneg (mul_nonneg hc.le (Real.exp_nonneg _)) (twoDelta_pos hd (add_pos_of_pos_of_nonneg hu.1 ha)).le))]
  congr 1
  rw [tilted,show a+u=u+a by ring]
  rw [← mul_div_assoc, mul_left_comm (Real.exp (a+s)),← Real.exp_add,show a+s+ -(u+a) = s-u by ring]
  ring

theorem twoTail_pair {s a : ℝ} (hs : 0<s) (ha : 0≤a) :
    let T := fun S => ENNReal.ofReal (Real.exp (a+s)) *
      ∫⁻ q in S ∩ J 2 ⁻¹' Ioo a (a+s), ENNReal.ofReal (KTwo (a+s) q)
    T (L 2) = ENNReal.ofReal (branchConstant 2 * branchNumerator s (tilted ellTwo) (deltaMinus 2) a) ∧
    T (R 2) = ENNReal.ofReal (branchConstant 2 * branchNumerator s (tilted ellTwo) (deltaPlus 2) a) := by
  have hn : 0<(2:ℝ) := by norm_num
  have h := tail_numerators hn ha (fun t => ENNReal.ofReal (ellTwo t)) (s := s)
  exact ⟨twoTail_lintegral hs ha (fun q hq => ⟨hq.1,hq.2.trans (centre_mem hn).2⟩)
    measurableSet_Ioo (Or.inl rfl) (fun _ hv => deltaMinus_abs hn hv) h.1,
    twoTail_lintegral hs ha (fun q hq => ⟨(centre_mem hn).1.trans hq.1,hq.2⟩)
    measurableSet_Ioo (Or.inr rfl) (fun _ hv => deltaPlus_abs hn hv) h.2⟩

theorem twoTotal_split {s : ℝ} (hs : 0<s) :
    (∫⁻ q, ENNReal.ofReal (KTwo s q)) =
      (∫⁻ q in L 2 ∩ J 2 ⁻¹' Ioo 0 s, ENNReal.ofReal (KTwo s q)) +
      ∫⁻ q in R 2 ∩ J 2 ⁻¹' Ioo 0 s, ENNReal.ofReal (KTwo s q) := by
  let A := L 2 ∩ J 2 ⁻¹' Ioo 0 s
  let B := R 2 ∩ J 2 ⁻¹' Ioo 0 s
  have hAm : MeasurableSet A := measurableSet_Ioo.inter (measurableJ _ measurableSet_Ioo)
  have hBm : MeasurableSet B := measurableSet_Ioo.inter (measurableJ _ measurableSet_Ioo)
  have hdis : Disjoint A B := by
    apply Set.disjoint_left.2
    intro q hq hq'
    exact (not_lt_of_ge hq.1.2.le) hq'.1.1
  rw [← lintegral_union hBm hdis,← lintegral_indicator (hAm.union hBm)]
  apply lintegral_congr_ae
  filter_upwards [measure_zero_iff_ae_nmem.mp (measure_singleton (centre 2) : (volume : Measure ℝ) {centre 2} = 0)] with q hq
  by_cases h : q ∈ A ∪ B
  · rw [indicator_of_mem h]
  · rw [indicator_of_not_mem h]
    have hzero : KTwo s q = 0 := by
      rw [KTwo_eq]
      split_ifs with hq'
      · have hJ : ¬ J 2 q < s := by
          intro hJs
          rcases lt_or_gt_of_ne (show q ≠ centre 2 from hq) with hL|hR
          · exact h (Or.inl ⟨⟨hq'.1,hL⟩,⟨lower_pos (by norm_num) ⟨hq'.1,hL⟩,hJs⟩⟩)
          · exact h (Or.inr ⟨⟨hR,hq'.2⟩,⟨upper_pos (by norm_num) ⟨hR,hq'.2⟩,hJs⟩⟩)
        rw [ellTwo,if_neg (by linarith [le_of_not_gt hJ]),mul_zero]
      · rfl
    simp [hzero]

def twoNormalizer (s : ℝ) := branchConstant 2 *
  (branchNumerator s (tilted ellTwo) (deltaMinus 2) 0 + branchNumerator s (tilted ellTwo) (deltaPlus 2) 0)

theorem twoNormalizer_nonneg {s : ℝ} (hs : 0<s) : 0≤twoNormalizer s := by
  apply mul_nonneg (branchConstant_pos (by norm_num : 0<(2:ℝ))).le
  apply add_nonneg
  · exact (branchNumerator_pos hs le_rfl (fun _ hv => tiltedTwo_pos hv) (fun _ hv => twoDelta_pos (Or.inl rfl) hv) (branchTwo_integrable (Or.inl rfl) hs le_rfl)).le
  · exact (branchNumerator_pos hs le_rfl (fun _ hv => tiltedTwo_pos hv) (fun _ hv => twoDelta_pos (Or.inr rfl) hv) (branchTwo_integrable (Or.inr rfl) hs le_rfl)).le

theorem twoTotal_lintegral {s : ℝ} (hs : 0<s) :
    ENNReal.ofReal (Real.exp s) * ∫⁻ q, ENNReal.ofReal (KTwo s q) = ENNReal.ofReal (twoNormalizer s) := by
  have h := twoTail_pair hs (a := 0) le_rfl
  dsimp only at h
  simp only [zero_add] at h
  rw [twoTotal_split hs,mul_add,h.1,h.2,twoNormalizer,mul_add,ENNReal.ofReal_add]
  · exact (mul_pos (branchConstant_pos (by norm_num : 0<(2:ℝ))) (branchNumerator_pos hs le_rfl
      (fun _ hv => tiltedTwo_pos hv) (fun _ hv => twoDelta_pos (Or.inl rfl) hv) (branchTwo_integrable (Or.inl rfl) hs le_rfl))).le
  · exact (mul_pos (branchConstant_pos (by norm_num : 0<(2:ℝ))) (branchNumerator_pos hs le_rfl
      (fun _ hv => tiltedTwo_pos hv) (fun _ hv => twoDelta_pos (Or.inr rfl) hv) (branchTwo_integrable (Or.inr rfl) hs le_rfl))).le

theorem KTwo_integrable {s : ℝ} (hs : 0<s) : Integrable (KTwo s) volume := by
  apply (lintegral_ofReal_ne_top_iff_integrable
    (KTwo_meas.comp (show Measurable (fun q : ℝ => (s,q)) from measurable_const.prodMk measurable_id)).aestronglyMeasurable
    (Eventually.of_forall (KTwo_nonneg s))).1
  intro h
  have he := twoTotal_lintegral hs
  change (∫⁻ q, ENNReal.ofReal (KTwo s q)) = ∞ at h
  rw [h,ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr (Real.exp_pos s))] at he
  exact ENNReal.ofReal_ne_top he.symm

theorem twoNormalizer_eq {s : ℝ} (hs : 0<s) : Real.exp s * (∫ q, KTwo s q) = twoNormalizer s := by
  have h := twoTotal_lintegral hs
  rw [← ofReal_integral_eq_lintegral_ofReal (KTwo_integrable hs) (Eventually.of_forall (KTwo_nonneg s)),
    ← ENNReal.ofReal_mul (Real.exp_nonneg _)] at h
  exact (ENNReal.ofReal_eq_ofReal_iff (mul_nonneg (Real.exp_nonneg _) (integral_nonneg (KTwo_nonneg s)))
    (twoNormalizer_nonneg hs)).mp h

theorem twoNormalizer_cont {s : ℝ} (hs : 0<s) : ContinuousAt twoNormalizer s :=
  continuousAt_const.mul ((branchTwo_cont (Or.inl rfl) hs).add (branchTwo_cont (Or.inr rfl) hs))

#print axioms KTwo_integrable
#print axioms twoNormalizer_cont
end GammaPrediction.Denominator
