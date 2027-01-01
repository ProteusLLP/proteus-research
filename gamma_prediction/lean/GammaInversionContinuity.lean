import GammaAnalyticInversion
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace GammaPrediction.Denominator
open Branches Density

theorem J_level_null {n t : ℝ} (hn : 0<n) (ht : 0<t) :
    volume (Ioo (0:ℝ) 1 ∩ J n ⁻¹' {t}) = 0 := by
  apply measure_mono_null (t := {minus n t} ∪ {plus n t})
  · intro q hq
    have hj : J n q = t := hq.2
    rcases lt_trichotomy q (centre n) with h|h|h
    · left
      rw [← hj,minus_J hn ⟨hq.1.1,h⟩]
      rfl
    · rw [h,J_centre hn] at hj
      linarith
    · right
      rw [← hj,plus_J hn ⟨h,hq.1.2⟩]
      rfl
  · exact measure_union_null (measure_singleton _) (measure_singleton _)

theorem G_continuousAt (k : ℕ) {d q : ℝ} (hd : 0<d) (hq : q ∈ Ioo (0:ℝ) 1) :
    ContinuousAt (G (k+3) d (ell k)) q := by
  let n : ℝ := k+3
  let T := fun x : ℝ => n*d+J n x
  have hn : 0<n := by positivity
  have ht : 0<T q := add_pos_of_pos_of_nonneg (mul_pos hn hd) (J_nonneg hn hq)
  have htc : ContinuousAt T q := continuousAt_const.add (hasDerivAt_J (n := n) hq).continuousAt
  let H := fun x u : ℝ => (Iic x).indicator (K k (T x)) u
  have hm (x : ℝ) : Measurable (H x) :=
    ((K_meas k).comp (show Measurable (fun u : ℝ => (T x,u)) from measurable_const.prodMk measurable_id)).indicator measurableSet_Iic
  let C := n*f k (Real.exp (-(T q+1)))
  have hC : 0<C := mul_pos hn ((tilted_positive_increasing k).1 _ (by linarith))
  have hBound : ∀ᶠ x in 𝓝 q, ∀ᵐ u ∂(volume : Measure ℝ), ‖H x u‖ ≤ (Ioo (0:ℝ) 1).indicator (fun _ => C) u := by
    filter_upwards [htc (Ioo_mem_nhds ht (show T q<T q+1 by linarith))] with x hx
    apply ae_of_all
    intro u
    have hx' : T x ∈ Ioo 0 (T q+1) := hx
    by_cases hu : u ∈ Ioo (0:ℝ) 1
    · rw [indicator_of_mem hu]
      by_cases hux : u ∈ Iic x
      · unfold H
        rw [indicator_of_mem hux,Real.norm_eq_abs,abs_of_nonneg (K_nonneg _ _ _)]
        exact (K_bound k hx'.1 u).trans (mul_le_mul_of_nonneg_left
          ((tilted_positive_increasing k).2.monotoneOn hx'.1 (show 0 < T q+1 by linarith) hx'.2.le) hn.le)
      · unfold H
        rw [indicator_of_not_mem hux,norm_zero]
        exact hC.le
    · rw [indicator_of_not_mem hu]
      have hz : K k (T x) u = 0 := by rw [K_eq,if_neg hu]
      simp [H,hz]
  have hCont : ∀ᵐ u ∂(volume : Measure ℝ), ContinuousAt (fun x => H x u) q := by
    filter_upwards [measure_zero_iff_ae_nmem.mp (J_level_null hn ht),
      measure_zero_iff_ae_nmem.mp (measure_singleton q : (volume : Measure ℝ) {q} = 0)] with u hu huq
    have hne : u ≠ q := huq
    by_cases h : u ∈ Ioo (0:ℝ) 1
    · have hJ : T q-J n u ≠ 0 := by
        intro he
        exact hu ⟨h,show J n u = T q by linarith⟩
      have hK : ContinuousAt (fun x => K k (T x) u) q := by
        simp only [K_eq,if_pos h]
        exact continuousAt_const.mul ((ell_cont_support k hJ).comp (f := fun x => T x-J n u) (htc.sub continuousAt_const))
      rcases lt_or_gt_of_ne hne with hlt|hgt
      · apply hK.congr
        filter_upwards [lt_mem_nhds hlt] with x hx
        unfold H
        rw [indicator_of_mem (show u ∈ Iic x from hx.le)]
      · apply (show ContinuousAt (fun _ : ℝ => (0:ℝ)) q from continuousAt_const).congr
        filter_upwards [gt_mem_nhds hgt] with x hx
        unfold H
        rw [indicator_of_not_mem (show u ∉ Iic x from not_le.mpr hx)]
    · have hz (x : ℝ) : K k (T x) u = 0 := by rw [K_eq,if_neg h]
      have he : (fun x => H x u) = (fun _ : ℝ => (0:ℝ)) := by
        funext x
        simp [H,indicator_apply,hz]
      rw [he]
      exact continuousAt_const
  have hI : Integrable ((Ioo (0:ℝ) 1).indicator (fun _ => C)) volume :=
    (integrable_indicator_iff measurableSet_Ioo).2 (integrableOn_const.mpr (Or.inr (by simp [Real.volume_Ioo])))
  have hnum := continuousAt_of_dominated (F := H) (Eventually.of_forall (fun x => (hm x).aestronglyMeasurable)) hBound hI hCont
  have hdens : ContinuousAt (fun x => ell (k+1) (T x)) q := (ell_cont_support _ ht.ne').comp htc
  have he : ∀ᶠ x in 𝓝 q,
      (∫ u, H x u) / ell (k+1) (T x) = G n d (ell k) x := by
    filter_upwards [htc (Ioi_mem_nhds ht)] with x hx
    have hTx : 0<T x := hx
    have hN := K_normalizer k hTx
    have heq : ∫ u, K k (T x) u = ell (k+1) (T x) := by
      rw [ell,if_pos hTx,← hN,← mul_assoc,← Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul]
    unfold H
    rw [integral_indicator measurableSet_Iic,← heq,G,F]
    exact normalize_factor (referenceKernel n (ell k) (T x)) hn.ne' x
  exact (hnum.div hdens (ell_pos _ ht).ne').congr he

theorem extendedG_continuousOn (k : ℕ) {d : ℝ} (hd : 0<d) :
    ContinuousOn (extendedG (k+3) d (ell k)) (Icc 0 1) := by
  let n : ℝ := k+3
  intro q hq
  rcases eq_or_lt_of_le hq.1 with h|h
  · subst q
    rw [← continuousWithinAt_diff_self, show Icc (0:ℝ) 1 \ {0} = Ioc 0 1 by ext x; simp,
      ContinuousWithinAt,nhdsWithin_Ioc_eq_nhdsGT zero_lt_one]
    rw [show extendedG n d (ell k) 0 = 0 by simp [extendedG]]
    apply (G_limits k hd).1.congr'
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with x hx
    exact (extendedG_eq (ell k) hx).symm
  · rcases eq_or_lt_of_le hq.2 with h'|h'
    · subst q
      rw [← continuousWithinAt_diff_self, show Icc (0:ℝ) 1 \ {1} = Ico 0 1 by ext x; simp,
        ContinuousWithinAt,nhdsWithin_Ico_eq_nhdsLT zero_lt_one]
      rw [show extendedG n d (ell k) 1 = 1 by simp [extendedG]]
      apply (G_limits k hd).2.congr'
      filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with x hx
      exact (extendedG_eq (ell k) hx).symm
    · have hq' : q ∈ Ioo (0:ℝ) 1 := ⟨h,h'⟩
      exact ((G_continuousAt k hd hq').congr (by
        filter_upwards [Ioo_mem_nhds h h'] with x hx
        exact (extendedG_eq (ell k) hx).symm)).continuousWithinAt

#print axioms G_continuousAt
end GammaPrediction.Denominator
