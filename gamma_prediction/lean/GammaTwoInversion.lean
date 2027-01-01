import GammaTwoNormalizer
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace GammaPrediction.Denominator
open Branches Density Sampling

theorem twoJoint_density : referenceJoint 0 = ((volume : Measure ℝ).prod volume).withDensity
    (fun z => ENNReal.ofReal (KTwo z.1 z.2)) := by
  unfold referenceJoint
  rw [reference_two_density,shareLaw,joint_density_formula _ (measurable_sharePDF _) ellTwo_meas.ennreal_ofReal]
  congr 1
  funext z
  rw [KTwo_pdf]
  norm_num

theorem twoMarginal : (referenceJoint 0).fst = referenceDispersion 2 := by
  rw [Measure.fst,referenceJoint]
  simp only [Nat.cast_zero,zero_add]
  rw [Measure.map_map measurable_fst
    (show Measurable (fun z : ℝ × ℝ => (z.2+J 2 z.1,z.1)) from
      (measurable_snd.add ((measurableJ _).comp measurable_fst)).prodMk measurable_fst)]
  conv_rhs => rw [referenceDispersion]
  norm_num [Function.comp_def]

theorem twoNormalizer_identification {s : ℝ} (hs : 0<s) : twoNormalizer s = tilted (ell 0) s := by
  have h := fst_density KTwo_meas.ennreal_ofReal twoJoint_density
  rw [twoMarginal,dispersionLaw_density_of_base three_observation_base 0] at h
  have hd := (Measure.rnDeriv_withDensity (volume : Measure ℝ) (dispersionPDF_measurable (density_properties 0).1)).symm.trans
    ((show ((volume : Measure ℝ).withDensity (dispersionPDF (f 0))).rnDeriv volume =ᵐ[volume]
      ((volume : Measure ℝ).withDensity (marginalDensity (fun z => ENNReal.ofReal (KTwo z.1 z.2)))).rnDeriv volume by rw [h]).trans
        (Measure.rnDeriv_withDensity volume KTwo_meas.ennreal_ofReal.lintegral_prod_right'))
  have hae : twoNormalizer =ᵐ[(volume : Measure ℝ).restrict (Ioi 0)] tilted (ell 0) := by
    filter_upwards [ae_restrict_of_ae hd,ae_restrict_mem (measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ)))] with t ht htp
    change dispersionPDF (f 0) t = _ at ht
    rw [dispersionPDF,indicator_of_mem htp, marginalDensity,
      ← ofReal_integral_eq_lintegral_ofReal (KTwo_integrable htp) (Eventually.of_forall (KTwo_nonneg t)),
      show Real.exp (-t) * f 0 (Real.exp (-t)) = ell 0 t by simp [ell,show 0<t from htp]] at ht
    have ht' := congrArg ENNReal.toReal ht
    rw [ENNReal.toReal_ofReal (ell_nonneg 0 t),ENNReal.toReal_ofReal (integral_nonneg (KTwo_nonneg t))] at ht'
    rw [← twoNormalizer_eq htp,tilted,ht']
  exact Measure.eqOn_open_of_ae_eq hae isOpen_Ioi
    (fun t ht => (twoNormalizer_cont ht).continuousWithinAt)
    (fun t ht => (Real.continuous_exp.continuousAt.mul (ell_cont_support 0 (ne_of_gt ht))).continuousWithinAt) hs

theorem KTwo_normalizer {s : ℝ} (hs : 0<s) : Real.exp s * (∫ q, KTwo s q) = tilted (ell 0) s :=
  (twoNormalizer_eq hs).trans (twoNormalizer_identification hs)

def tailTwo (s : ℝ) (S : Set ℝ) (a : ℝ) :=
  Real.exp (a+s) * ∫ q in S ∩ J 2 ⁻¹' Ioo a (a+s), KTwo (a+s) q

theorem tailTwo_formula {s a : ℝ} (hs : 0<s) (ha : 0≤a) :
    tailTwo s (L 2) a = branchConstant 2 * branchNumerator s (tilted ellTwo) (deltaMinus 2) a ∧
    tailTwo s (R 2) a = branchConstant 2 * branchNumerator s (tilted ellTwo) (deltaPlus 2) a := by
  have h := twoTail_pair hs ha
  dsimp only at h
  have aux (S : Set ℝ) (δ : ℝ → ℝ) (hδ : δ = deltaMinus 2 ∨ δ = deltaPlus 2)
      (he : ENNReal.ofReal (Real.exp (a+s)) * ∫⁻ q in S ∩ J 2 ⁻¹' Ioo a (a+s), ENNReal.ofReal (KTwo (a+s) q) =
        ENNReal.ofReal (branchConstant 2 * branchNumerator s (tilted ellTwo) δ a)) :
      tailTwo s S a = branchConstant 2 * branchNumerator s (tilted ellTwo) δ a := by
    rw [← ofReal_integral_eq_lintegral_ofReal (KTwo_integrable (by linarith : 0<a+s)).integrableOn
      (Eventually.of_forall (KTwo_nonneg _)),← ENNReal.ofReal_mul (Real.exp_nonneg _)] at he
    exact (ENNReal.ofReal_eq_ofReal_iff (mul_nonneg (Real.exp_nonneg _) (integral_nonneg (KTwo_nonneg _)))
      (mul_pos (branchConstant_pos (by norm_num : 0<(2:ℝ))) (branchNumerator_pos hs ha
      (fun _ hv => tiltedTwo_pos hv) (fun _ hv => twoDelta_pos hδ hv) (branchTwo_integrable hδ hs ha))).le).mp he
  exact ⟨aux _ _ (Or.inl rfl) h.1,aux _ _ (Or.inr rfl) h.2⟩

theorem tailTwo_section {s q : ℝ} (hs : 0<s)
    (hq : q ∈ Ioo (0:ℝ) 1) :
    let n : ℝ := 2
    let a := J n q
    (q ≤ centre n → tailTwo s (L n) a = Real.exp (a+s) * ∫ u in Iic q, KTwo (a+s) u) ∧
    (centre n ≤ q → tailTwo s (R n) a = Real.exp (a+s) * ∫ u in Ioi q, KTwo (a+s) u) := by
  classical
  dsimp only
  let n : ℝ := 2
  let a := J n q
  have hn : 0<n := by norm_num [n]
  have ha := J_nonneg hn hq
  have hJm := measurableJ n
  have aux (u : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) (h : ¬ J n u < a+s) : KTwo (a+s) u = 0 := by
    rw [KTwo_eq,if_pos hu,ellTwo,if_neg (by linarith [le_of_not_gt h]),mul_zero]
  constructor
  · intro hqc
    unfold tailTwo
    congr 1
    change (∫ u in L n ∩ J n ⁻¹' Ioo a (a+s), KTwo (a+s) u) = ∫ u in Iic q, KTwo (a+s) u
    rw [← integral_indicator (show MeasurableSet (L n ∩ J n ⁻¹' Ioo a (a+s)) from measurableSet_Ioo.inter (hJm measurableSet_Ioo)),
      ← integral_indicator measurableSet_Iic]
    apply integral_congr_ae
    filter_upwards [measure_zero_iff_ae_nmem.mp (measure_singleton q : (volume : Measure ℝ) {q} = 0)] with u hu
    have huq : u ≠ q := hu
    by_cases h : u ∈ Ioo (0:ℝ) 1
    · by_cases hval : J n u < a+s
      · have hh : u ∈ L n ∩ J n ⁻¹' Ioo a (a+s) ↔ u ∈ Iic q := by
          constructor
          · intro h'
            have hlt : a < J n u := h'.2.1
            by_contra hc
            have hqu : q < u := lt_of_not_ge hc
            have := J_strictAnti_left hn ⟨hq.1,hqc⟩ ⟨h.1,h'.1.2.le⟩ hqu
            exact (not_lt_of_ge this.le) hlt
          · intro hu'
            have hlt : u < q := lt_of_le_of_ne hu' huq
            exact ⟨⟨h.1,hlt.trans_le hqc⟩,
              ⟨J_strictAnti_left hn ⟨h.1,hlt.le.trans hqc⟩ ⟨hq.1,hqc⟩ hlt,hval⟩⟩
        by_cases hu' : u ∈ Iic q
        · rw [indicator_of_mem (hh.mpr hu'),indicator_of_mem hu']
        · rw [indicator_of_not_mem (fun H => hu' (hh.mp H)),indicator_of_not_mem hu']
      · simp [indicator_apply, aux u h hval]
    · have hK : KTwo (a+s) u = 0 := by rw [KTwo_eq,if_neg h]
      simp [indicator_apply, hK]
  · intro hqc
    unfold tailTwo
    congr 1
    change (∫ u in R n ∩ J n ⁻¹' Ioo a (a+s), KTwo (a+s) u) = ∫ u in Ioi q, KTwo (a+s) u
    rw [← integral_indicator (show MeasurableSet (R n ∩ J n ⁻¹' Ioo a (a+s)) from measurableSet_Ioo.inter (hJm measurableSet_Ioo)),
      ← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    apply ae_of_all
    intro u
    by_cases h : u ∈ Ioo (0:ℝ) 1
    · by_cases hval : J n u < a+s
      · have hh : u ∈ R n ∩ J n ⁻¹' Ioo a (a+s) ↔ u ∈ Ioi q := by
          constructor
          · intro h'
            by_contra hc
            have huq : u ≤ q := le_of_not_gt hc
            have := (J_strictMono_right hn).monotoneOn ⟨h'.1.1.le,h.2⟩ ⟨hqc,hq.2⟩ huq
            exact (not_lt_of_ge this) h'.2.1
          · intro hu'
            exact ⟨⟨hqc.trans_lt hu',h.2⟩,
              ⟨J_strictMono_right hn ⟨hqc,hq.2⟩ ⟨hqc.trans hu'.le,h.2⟩ hu',hval⟩⟩
        by_cases hu' : u ∈ Ioi q
        · rw [indicator_of_mem (hh.mpr hu'),indicator_of_mem hu']
        · rw [indicator_of_not_mem (fun H => hu' (hh.mp H)),indicator_of_not_mem hu']
      · simp [indicator_apply, aux u h hval]
    · have hK : KTwo (a+s) u = 0 := by rw [KTwo_eq,if_neg h]
      simp [indicator_apply, hK]

theorem GTwo_ratio {d q : ℝ} (hd : 0<d) (hq : q ∈ Ioo (0:ℝ) 1) :
    let n : ℝ := 2
    let s := n*d
    let a := J n q
    let D := tilted (ell 0) (s+a)
    (q ≤ centre n → G n d (ellTwo) q = tailTwo s (L n) a / D) ∧
    (centre n ≤ q → 1-G n d (ellTwo) q = tailTwo s (R n) a / D) := by
  dsimp only
  let n : ℝ := 2
  let s := n*d
  let a := J n q
  let D := tilted (ell 0) (s+a)
  have hn : 0<n := by norm_num [n]
  have hs : 0<s := mul_pos hn hd
  have ht : 0<s+a := add_pos_of_pos_of_nonneg hs (J_nonneg hn hq)
  have hD : 0<D := by
    change 0 < tilted (ell 0) (s+a)
    rw [tilted_ell 0 ht]
    exact (tilted_positive_increasing 0).1 _ ht
  have hnorm : Real.exp (a+s) * (∫ u, KTwo (a+s) u) = D := by
    simpa only [D,add_comm a s] using KTwo_normalizer (show 0<a+s by linarith)
  have hInt : 0 < ∫ u, KTwo (a+s) u := by
    apply pos_of_mul_pos_right _ (Real.exp_nonneg (a+s))
    linarith [hnorm]
  have hF : G n d (ellTwo) q =
      (∫ u in Iic q, KTwo (a+s) u) / (∫ u, KTwo (a+s) u) := by
    rw [G,F,show n*d+J n q = a+s by ring]
    exact (normalize_factor (referenceKernel n (ellTwo) (a+s)) hn.ne' q).symm
  have htail := tailTwo_section hs hq
  constructor
  · intro hq'
    change G n d (ellTwo) q = tailTwo s (L n) a / D
    rw [hF,htail.1 hq',← hnorm,mul_div_mul_left _ _ (Real.exp_ne_zero _)]
  · intro hq'
    change 1-G n d (ellTwo) q = tailTwo s (R n) a / D
    rw [hF,htail.2 hq',← hnorm,mul_div_mul_left _ _ (Real.exp_ne_zero _)]
    have h := integral_add_compl (s := Iic q) measurableSet_Iic (KTwo_integrable (by linarith : 0<a+s))
    rw [compl_Iic] at h
    field_simp
    linarith

def twoCertificate {d : ℝ} (hd : 0<d) : BranchCertificate 2 d ellTwo (ell 0) := by
  have hn : 0<(2:ℝ) := by norm_num
  have hs : 0<2*d := mul_pos hn hd
  refine ⟨deltaMinus 2,deltaPlus 2,?_,?_,?_,?_,?_,?_⟩
  · intro r hr
    exact (tiltedTwo_pos (sub_pos.mpr hr.2)).le
  · intro a ha b hb hab
    rw [tilted_ell 0 ha,tilted_ell 0 hb]
    exact (tilted_positive_increasing 0).2 ha hb hab
  · intro t ht
    rw [tilted_ell 0 ht]
    exact (tilted_positive_increasing 0).1 _ ht
  · intro δ hδ
    have hh : δ = deltaMinus 2 ∨ δ = deltaPlus 2 := by simpa using hδ
    refine ⟨?_,fun _ hv => twoDelta_pos hh hv,fun _ ha => branchTwo_integrable hh hs ha,?_⟩
    · rcases hh with rfl|rfl
      · exact (delta_increasing hn).1.monotoneOn
      · exact (delta_increasing hn).2.monotoneOn
    · intro a ha
      exact branchNumerator_pos hs ha (fun _ hv => tiltedTwo_pos hv) (fun _ hv => twoDelta_pos hh hv) (branchTwo_integrable hh hs ha)
  · intro q hq
    have hq' : q ∈ Ioo (0:ℝ) 1 := ⟨hq.1,hq.2.trans_lt (centre_mem hn).2⟩
    rw [(GTwo_ratio hd hq').1 hq.2,(tailTwo_formula hs (J_nonneg hn hq')).1]
  · intro q hq
    have hq' : q ∈ Ioo (0:ℝ) 1 := ⟨(centre_mem hn).1.trans_le hq.1,hq.2⟩
    rw [(GTwo_ratio hd hq').2 hq.1,(tailTwo_formula hs (J_nonneg hn hq')).2]

theorem twoInversion {d : ℝ} (hd : 0<d) :
    StrictMonoOn (G 2 d ellTwo) (Ioo 0 1) ∧ ContinuousOn (extendedG 2 d ellTwo) (Icc 0 1) := by
  apply inversion_from_continuous_certificate (by norm_num) hd (twoCertificate hd)
  · intro δ hδ t ht
    exact twoDelta_cont (by simpa [twoCertificate] using hδ) ht
  · intro t ht
    exact Real.continuous_exp.continuousAt.mul (ell_cont_support 0 ht.ne')
  · apply (tilted_tendsto_atTop 0).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    exact (tilted_ell 0 ht).symm

theorem gamma_exact_upper_two {α θ : ℝ} (hα : 0<α) (hθ : 0<θ) {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) :
    gammaExperiment 2 α θ {x | future x ≤ upperPrediction ellTwo p x} = ENNReal.ofReal p := by
  calc
    _ = gammaExperiment 2 α θ {x | F 2 ellTwo (futureShare x) (augStatistic x) ≤ p} := by
      apply measure_congr
      filter_upwards [gamma_data_regular (n := 2) (by norm_num) hα hθ] with x hx
      let d := obsDispersion x
      have hmono : StrictMonoOn (extendedG 2 d ellTwo) (Ioo 0 1) := by
        intro a ha b hb hab
        rw [extendedG_eq _ ha,extendedG_eq _ hb]
        exact (twoInversion hx.2.2).1 ha hb hab
      have hroot := exists_unique_quantile hmono (twoInversion hx.2.2).2 (by simp [extendedG]) (by simp [extendedG]) hp
      have hspec := qQuantile_spec hroot.exists
      apply propext
      change future x ≤ upperPrediction ellTwo p x ↔ F 2 ellTwo (futureShare x) (augStatistic x) ≤ p
      rw [sample_aug_identity (by norm_num : 0<2) hx.1 hx.2.1]
      norm_num
      change _ ↔ G 2 d ellTwo (futureShare x) ≤ p
      unfold upperPrediction predictionShare
      norm_num
      rw [multiplier_formula (by norm_num : 0<(2:ℝ))]
      unfold futureShare
      rw [← extendedG_eq ellTwo (share_mem hx.1 hx.2.1)]
      exact (quantile_upper_event hmono hx.1 hx.2.1 hspec.1 hspec.2).symm
    _ = _ := iid_two_pit hα hθ ⟨hp.1.le,hp.2⟩

#print axioms KTwo_normalizer
#print axioms twoInversion
#print axioms gamma_exact_upper_two
end GammaPrediction.Denominator
