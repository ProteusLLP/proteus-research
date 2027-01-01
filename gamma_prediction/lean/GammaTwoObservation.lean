import GammaProductIdentification
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace GammaPrediction.Denominator
open Branches Density

def ellTwo (t : ℝ) : ℝ :=
  if 0<t then Real.exp (-t) / (2*Real.sqrt (1-Real.exp (-t))) else 0

theorem ellTwo_meas : Measurable ellTwo := by
  unfold ellTwo
  apply Measurable.ite (measurableSet_lt measurable_const measurable_id) _ measurable_const
  fun_prop

theorem ellTwo_pos {t : ℝ} (ht : 0<t) : 0 < ellTwo t := by
  rw [ellTwo,if_pos ht]
  exact div_pos (Real.exp_pos _) (mul_pos (by norm_num)
    (Real.sqrt_pos.2 (sub_pos.2 (Real.exp_lt_one_iff.mpr (by linarith)))))

theorem ellTwo_nonneg (t : ℝ) : 0 ≤ ellTwo t := by
  by_cases ht : 0<t
  · exact (ellTwo_pos ht).le
  · simp [ellTwo,ht]

theorem stick_one {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) :
    Real.exp (-J 1 q) = 4*q*(1-q) := by
  have he : -J 1 q = Real.log 2 + Real.log 2 + Real.log q + Real.log (1-q) := by
    unfold J
    norm_num
    ring
  rw [he,Real.exp_add,Real.exp_add,Real.exp_add,Real.exp_log (by norm_num : 0<(2:ℝ)),Real.exp_log hq.1,Real.exp_log (sub_pos.mpr hq.2)]
  ring

theorem branch_one_sqrt {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) :
    |2*q-1| = Real.sqrt (1-Real.exp (-J 1 q)) := by
  rw [stick_one hq,show 1-4*q*(1-q) = (2*q-1)^2 by ring,Real.sqrt_sq_eq_abs]

theorem two_branch_weight {a : ℝ} (ha : 0<a) :
    branchConstant 1 * Real.exp (-a) / |(1+1)*minus 1 a-1| +
    branchConstant 1 * Real.exp (-a) / |(1+1)*plus 1 a-1| = ellTwo a := by
  obtain ⟨hm,hm'⟩ := minus_spec (by norm_num : 0<(1:ℝ)) ha
  obtain ⟨hp,hp'⟩ := plus_spec (by norm_num : 0<(1:ℝ)) ha
  have hc := centre_mem (by norm_num : 0<(1:ℝ))
  have h1 := branch_one_sqrt ⟨hm.1,hm.2.trans hc.2⟩
  have h2 := branch_one_sqrt ⟨hc.1.trans hp.1,hp.2⟩
  rw [hm'] at h1
  rw [hp'] at h2
  rw [show (1:ℝ)+1=2 by norm_num,h1,h2,ellTwo,if_pos (show 0<a from ha)]
  have hconstant : branchConstant 1 = 1/4 := by
    unfold branchConstant
    norm_num [show (1:ℝ)+1= (2:ℕ) by norm_num,Real.rpow_natCast]
  rw [hconstant]
  ring

theorem two_dispersion_map : referenceDispersion 1 = (shareLaw 0).map (J 1) := by
  rw [referenceDispersion,referenceDispersion]; norm_num
  change ((shareLaw 0).prod (Measure.dirac (0:ℝ))).map (fun z => z.2+J 1 z.1) = _
  rw [Measure.prod_dirac,Measure.map_map (show Measurable (fun z : ℝ × ℝ => z.2+J 1 z.1) from measurable_snd.add ((measurableJ _).comp measurable_fst)) (show Measurable (fun q : ℝ => (q,(0:ℝ))) from measurable_id.prodMk measurable_const)]
  simp [Function.comp_def]

theorem reference_two_density :
    referenceDispersion 1 = volume.withDensity (fun t => ENNReal.ofReal (ellTwo t)) := by
  apply Measure.ext_of_lintegral
  intro g hg
  rw [two_dispersion_map,lintegral_map hg (measurableJ _),shareLaw,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_sharePDF _) (show Measurable (fun q => g (J 1 q)) from hg.comp (measurableJ _))]
  rw [lintegral_withDensity_eq_lintegral_mul _ ellTwo_meas.ennreal_ofReal hg]
  simp only [Pi.mul_apply]
  have he : ∀ q, sharePDF 0 q = (Ioo (0:ℝ) 1).indicator (fun q => ENNReal.ofReal (density 1 q)) q := by
    intro q
    simp [sharePDF,density]
  simp_rw [he]
  have hInd : (fun a => (Ioo (0:ℝ) 1).indicator (fun q => ENNReal.ofReal (density 1 q)) a * g (J 1 a)) =
      (Ioo (0:ℝ) 1).indicator (fun a => ENNReal.ofReal (density 1 a) * g (J 1 a)) := by
    funext a
    by_cases ha : a ∈ Ioo (0:ℝ) 1 <;> simp [ha]
  rw [hInd,lintegral_indicator measurableSet_Ioo]
  have hparts : (L 1 ∩ J 1 ⁻¹' Ioi 0) ∪ (R 1 ∩ J 1 ⁻¹' Ioi 0) = Ioo (0:ℝ) 1 \ {centre 1} := by
    ext q
    constructor
    · intro h
      rcases h with h|h
      · exact ⟨⟨h.1.1,h.1.2.trans (centre_mem (by norm_num : 0<(1:ℝ))).2⟩,h.1.2.ne⟩
      · exact ⟨⟨(centre_mem (by norm_num : 0<(1:ℝ))).1.trans h.1.1,h.1.2⟩,h.1.1.ne'⟩
    · intro h
      rcases lt_or_gt_of_ne (show q ≠ centre 1 from h.2) with hq|hq
      · exact Or.inl ⟨⟨h.1.1,hq⟩,lower_pos (by norm_num) ⟨h.1.1,hq⟩⟩
      · exact Or.inr ⟨⟨hq,h.1.2⟩,upper_pos (by norm_num) ⟨hq,h.1.2⟩⟩
  have hae : (Ioo (0:ℝ) 1 : Set ℝ) =ᵐ[(volume : Measure ℝ)] (Ioo 0 1 \ {centre 1} : Set ℝ) := by
    filter_upwards [measure_zero_iff_ae_nmem.mp (measure_singleton (centre 1) : (volume : Measure ℝ) {centre 1} = 0)] with q hq
    apply propext
    change q ∈ Ioo (0:ℝ) 1 ↔ q ∈ Ioo (0:ℝ) 1 \ {centre 1}
    exact ⟨fun h => ⟨h,hq⟩,fun h => h.1⟩
  rw [setLIntegral_congr hae,← hparts,
    lintegral_union (show MeasurableSet (R 1 ∩ J 1 ⁻¹' Ioi 0) from measurableSet_Ioo.inter ((measurableJ _) measurableSet_Ioi))]
  · have h := two_branch_substitution (n := 1) (by norm_num) (A := Ioi 0) measurableSet_Ioi (fun _ h => h) g
    dsimp only at h
    let W := fun a : ℝ => (1/4:ℝ)*Real.exp (-a)/Real.sqrt (1-Real.exp (-a))
    have hconstant : branchConstant 1 = 1/4 := by
      unfold branchConstant
      norm_num [show (1:ℝ)+1= (2:ℕ) by norm_num,Real.rpow_natCast]
    have hleft : (∫⁻ a in Ioi (0:ℝ), ENNReal.ofReal (branchConstant 1 * Real.exp (-a) / |(1+1)*minus 1 a-1|) * g a) =
        ∫⁻ a in Ioi (0:ℝ), ENNReal.ofReal (W a) * g a := by
      apply setLIntegral_congr_fun measurableSet_Ioi
      apply ae_of_all
      intro a ha
      obtain ⟨hm,hm'⟩ := minus_spec (by norm_num : 0<(1:ℝ)) ha
      have hh := branch_one_sqrt ⟨hm.1,hm.2.trans (centre_mem (by norm_num : 0<(1:ℝ))).2⟩
      rw [hm'] at hh
      rw [show (1:ℝ)+1=2 by norm_num,hh,hconstant]
    have hright : (∫⁻ a in Ioi (0:ℝ), ENNReal.ofReal (branchConstant 1 * Real.exp (-a) / |(1+1)*plus 1 a-1|) * g a) =
        ∫⁻ a in Ioi (0:ℝ), ENNReal.ofReal (W a) * g a := by
      apply setLIntegral_congr_fun measurableSet_Ioi
      apply ae_of_all
      intro a ha
      obtain ⟨hp,hp'⟩ := plus_spec (by norm_num : 0<(1:ℝ)) ha
      have hh := branch_one_sqrt ⟨(centre_mem (by norm_num : 0<(1:ℝ))).1.trans hp.1,hp.2⟩
      rw [hp'] at hh
      rw [show (1:ℝ)+1=2 by norm_num,hh,hconstant]
    rw [h.1,h.2,hleft,hright,← lintegral_add_left (show Measurable (fun a => ENNReal.ofReal (W a)*g a) by
      apply Measurable.mul _ hg
      unfold W
      fun_prop)]
    have hcut : (fun t => ENNReal.ofReal (ellTwo t) * g t) =
        (Ioi (0:ℝ)).indicator (fun t => ENNReal.ofReal (ellTwo t) * g t) := by
      funext t
      by_cases ht : 0<t
      · rw [indicator_of_mem (show t ∈ Ioi 0 from ht)]
      · rw [indicator_of_not_mem (show t ∉ Ioi 0 from ht),ellTwo,if_neg ht,ENNReal.ofReal_zero,zero_mul]
    rw [hcut,lintegral_indicator measurableSet_Ioi]
    apply setLIntegral_congr_fun measurableSet_Ioi
    apply ae_of_all
    intro a ha
    rw [← add_mul,← ENNReal.ofReal_add (by unfold W; positivity) (by unfold W; positivity),ellTwo,if_pos (show 0<a from ha)]
    congr 2
    unfold W
    ring
  · apply Disjoint.mono inter_subset_left inter_subset_left
    exact disjoint_left.mpr (fun x hx hy => (lt_asymm hx.2 hy.1))
#print axioms reference_two_density
end GammaPrediction.Denominator
