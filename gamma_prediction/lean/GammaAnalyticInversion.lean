import GammaPointwise
import GammaInversionLimits
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace GammaPrediction.Denominator
open Branches Density

def tail (k : ℕ) (s : ℝ) (S : Set ℝ) (a : ℝ) :=
  Real.exp (a+s) * ∫ q in S ∩ J (k+3) ⁻¹' Ioo a (a+s), K k (a+s) q

theorem tail_ennreal (k : ℕ) {s a : ℝ} (hs : 0<s) (ha : 0≤a)
    {S : Set ℝ} (hS : S ⊆ Ioo (0:ℝ) 1) (hM : MeasurableSet S) :
    ENNReal.ofReal (tail k s S a) =
      ENNReal.ofReal (Real.exp (a+s)) *
      ∫⁻ q in S ∩ J (k+3) ⁻¹' Ioo a (a+s),
        ENNReal.ofReal (density (k+3) q) * ENNReal.ofReal (ell k (a+s-J (k+3) q)) := by
  rw [tail,ENNReal.ofReal_mul (Real.exp_nonneg _),
    ofReal_integral_eq_lintegral_ofReal (K_integrable k (by linarith)).integrableOn
      (Eventually.of_forall (K_nonneg k _))]
  congr 1
  apply setLIntegral_congr_fun
  · exact hM.inter (measurableJ _ measurableSet_Ioo)
  · apply ae_of_all
    intro q hq
    rw [K_eq,if_pos (hS hq.1)]
    exact ENNReal.ofReal_mul (show 0 ≤ density (k+3) q from mul_nonneg (by positivity) (Real.rpow_nonneg (sub_nonneg.mpr (hS hq.1).2.le) _))

theorem tail_pos (k : ℕ) {s a : ℝ} (hs : 0<s) (ha : 0≤a)
    {S : Set ℝ} (hS : S = L (k+3) ∨ S = R (k+3)) :
    0 < tail k s S a := by
  let n : ℝ := k+3
  have hn : 0<n := by positivity
  let A := S ∩ J n ⁻¹' Ioo a (a+s)
  have hpos : ∀ q ∈ A, 0 < K k (a+s) q := by
    intro q hq
    have hq' : q ∈ Ioo (0:ℝ) 1 := by
      rcases hS with rfl|rfl
      · exact ⟨hq.1.1,hq.1.2.trans (centre_mem hn).2⟩
      · exact ⟨(centre_mem hn).1.trans hq.1.1,hq.1.2⟩
    rw [K_eq,if_pos hq']
    exact mul_pos (mul_pos hn (Real.rpow_pos_of_pos (sub_pos.mpr hq'.2) _)) (ell_pos _ (sub_pos.mpr hq.2.2))
  have hA : volume A ≠ 0 := by
    let v := a+s/2
    have hv : 0<v := by dsimp [v]; linarith
    have hV : v ∈ Ioo a (a+s) := by constructor <;> dsimp [v] <;> linarith
    have hx : ∃ q ∈ S, J n q = v := by
      rcases hS with rfl|rfl
      · exact ⟨minus n v,(minus_spec hn hv).1,(minus_spec hn hv).2⟩
      · exact ⟨plus n v,(plus_spec hn hv).1,(plus_spec hn hv).2⟩
    obtain ⟨q,hq,hJ⟩ := hx
    have hSopen : IsOpen S := by rcases hS with rfl|rfl <;> exact isOpen_Ioo
    have hq' : q ∈ Ioo (0:ℝ) 1 := by
      rcases hS with rfl|rfl
      · exact ⟨hq.1,hq.2.trans (centre_mem hn).2⟩
      · exact ⟨(centre_mem hn).1.trans hq.1,hq.2⟩
    have hj : J n ⁻¹' Ioo a (a+s) ∈ 𝓝 q :=
      (hasDerivAt_J (n := n) hq').continuousAt (Ioo_mem_nhds (hJ ▸ hV.1) (hJ ▸ hV.2))
    exact (Measure.measure_pos_of_mem_nhds (μ := volume) (Filter.inter_mem (hSopen.mem_nhds hq) hj)).ne'
  apply mul_pos (Real.exp_pos _)
  apply (integral_pos_iff_support_of_nonneg_ae (Eventually.of_forall (K_nonneg k _))
    (K_integrable k (by linarith)).integrableOn).2
  have hAm : MeasurableSet A := by
    apply MeasurableSet.inter _ (measurableJ _ measurableSet_Ioo)
    rcases hS with rfl|rfl <;> exact measurableSet_Ioo
  apply pos_iff_ne_zero.mpr
  intro h
  apply hA
  have hh := measure_mono_null (μ := volume.restrict A)
    (show A ⊆ Function.support (K k (a+s)) from fun x hx => (hpos x hx).ne') (show (volume.restrict A) (Function.support (K k (a+s))) = 0 from by simpa using h)
  simpa [Measure.restrict_apply hAm] using hh

theorem tail_antitone (k : ℕ) {s : ℝ} (hs : 0<s) :
    AntitoneOn (tail k s (L (k+3))) (Ici 0) ∧ AntitoneOn (tail k s (R (k+3))) (Ici 0) := by
  have hn : 0 < (k+3:ℝ) := by positivity
  have h := tilted_numerators_antitone (n := k+3) (s := s) hn (fun x => ENNReal.ofReal (ell k x))
  dsimp only at h
  have gen (S : Set ℝ) (hS : S ⊆ Ioo (0:ℝ) 1) (hM : MeasurableSet S)
      (hA : S = L (k+3) ∨ S = R (k+3))
      (hanti : AntitoneOn (fun a => ENNReal.ofReal (Real.exp (a+s)) *
        ∫⁻ q in S ∩ J (k+3) ⁻¹' Ioo a (a+s), ENNReal.ofReal (density (k+3) q) *
          ENNReal.ofReal (ell k (a+s-J (k+3) q))) (Ici 0)) :
      AntitoneOn (tail k s S) (Ici 0) := by
    intro a ha b hb hab
    have he := hanti ha hb hab
    dsimp only at he
    rw [← tail_ennreal k hs hb hS hM, ← tail_ennreal k hs ha hS hM] at he
    exact (ENNReal.ofReal_le_ofReal_iff (tail_pos k hs ha hA).le).mp he
  exact ⟨gen _ (fun q hq => ⟨hq.1,hq.2.trans (centre_mem hn).2⟩) measurableSet_Ioo (Or.inl rfl) h.1,
    gen _ (fun q hq => ⟨(centre_mem hn).1.trans hq.1,hq.2⟩) measurableSet_Ioo (Or.inr rfl) h.2⟩

/-- Match the real lower/upper CDF tails to the shifted branch integrals,
including the central share (the excluded equality point is null). -/
theorem tail_section (k : ℕ) {s q : ℝ} (hs : 0<s)
    (hq : q ∈ Ioo (0:ℝ) 1) :
    let n : ℝ := k+3
    let a := J n q
    (q ≤ centre n → tail k s (L n) a = Real.exp (a+s) * ∫ u in Iic q, K k (a+s) u) ∧
    (centre n ≤ q → tail k s (R n) a = Real.exp (a+s) * ∫ u in Ioi q, K k (a+s) u) := by
  classical
  dsimp only
  let n : ℝ := k+3
  let a := J n q
  have hn : 0<n := by positivity
  have ha := J_nonneg hn hq
  have hJm := measurableJ n
  have aux (u : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) (h : ¬ J n u < a+s) : K k (a+s) u = 0 := by
    rw [K_eq,if_pos hu,ell,if_neg (by linarith [le_of_not_gt h]),mul_zero]
  constructor
  · intro hqc
    unfold tail
    congr 1
    change (∫ u in L n ∩ J n ⁻¹' Ioo a (a+s), K k (a+s) u) = ∫ u in Iic q, K k (a+s) u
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
    · have hK : K k (a+s) u = 0 := by rw [K_eq,if_neg h]
      simp [indicator_apply, hK]
  · intro hqc
    unfold tail
    congr 1
    change (∫ u in R n ∩ J n ⁻¹' Ioo a (a+s), K k (a+s) u) = ∫ u in Ioi q, K k (a+s) u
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
    · have hK : K k (a+s) u = 0 := by rw [K_eq,if_neg h]
      simp [indicator_apply, hK]

theorem G_ratio (k : ℕ) {d q : ℝ} (hd : 0<d) (hq : q ∈ Ioo (0:ℝ) 1) :
    let n : ℝ := k+3
    let s := n*d
    let a := J n q
    let D := f (k+1) (Real.exp (-(s+a)))
    (q ≤ centre n → G n d (ell k) q = tail k s (L n) a / D) ∧
    (centre n ≤ q → 1-G n d (ell k) q = tail k s (R n) a / D) := by
  dsimp only
  let n : ℝ := k+3
  let s := n*d
  let a := J n q
  let D := f (k+1) (Real.exp (-(s+a)))
  have hn : 0<n := by positivity
  have hs : 0<s := mul_pos hn hd
  have ht : 0<s+a := add_pos_of_pos_of_nonneg hs (J_nonneg hn hq)
  have hD : 0<D := (tilted_positive_increasing (k+1)).1 _ ht
  have hnorm : Real.exp (a+s) * (∫ u, K k (a+s) u) = D := by
    simpa only [D,add_comm a s] using K_normalizer k (show 0<a+s by linarith)
  have hInt : 0 < ∫ u, K k (a+s) u := by
    apply pos_of_mul_pos_right _ (Real.exp_nonneg (a+s))
    linarith [hnorm]
  have hF : G n d (ell k) q =
      (∫ u in Iic q, K k (a+s) u) / (∫ u, K k (a+s) u) := by
    rw [G,F,show n*d+J n q = a+s by ring]
    exact (normalize_factor (referenceKernel n (ell k) (a+s)) hn.ne' q).symm
  have htail := tail_section k hs hq
  constructor
  · intro hq'
    change G n d (ell k) q = tail k s (L n) a / D
    rw [hF,htail.1 hq',← hnorm,mul_div_mul_left _ _ (Real.exp_ne_zero _)]
  · intro hq'
    change 1-G n d (ell k) q = tail k s (R n) a / D
    rw [hF,htail.2 hq',← hnorm,mul_div_mul_left _ _ (Real.exp_ne_zero _)]
    have h := integral_add_compl (s := Iic q) measurableSet_Iic (K_integrable k (by linarith : 0<a+s))
    rw [compl_Iic] at h
    field_simp
    linarith

theorem G_strictMono (k : ℕ) {d : ℝ} (hd : 0<d) :
    StrictMonoOn (G (k+3) d (ell k)) (Ioo 0 1) := by
  let n : ℝ := k+3
  let s := n*d
  let D := fun a => f (k+1) (Real.exp (-(s+a)))
  have hn : 0<n := by positivity
  have hs : 0<s := mul_pos hn hd
  have hD : StrictMonoOn D (Ici 0) := by
    intro a ha b hb hab
    exact (tilted_positive_increasing (k+1)).2 (add_pos_of_pos_of_nonneg hs ha)
      (add_pos_of_pos_of_nonneg hs hb) (add_lt_add_left hab _)
  have hDp : ∀ a ≥ 0, 0 < D a := fun a ha =>
    (tilted_positive_increasing _).1 _ (add_pos_of_pos_of_nonneg hs ha)
  have hA := tail_antitone k hs
  apply branch_inversion hn
    (ratio_strictAnti hA.1 hD (fun a ha => tail_pos k hs ha (Or.inl rfl)) hDp)
    (ratio_strictAnti hA.2 hD (fun a ha => tail_pos k hs ha (Or.inr rfl)) hDp)
  · intro q hq
    exact (G_ratio k hd ⟨hq.1,hq.2.trans_lt (centre_mem hn).2⟩).1 hq.2
  · intro q hq
    exact (G_ratio k hd ⟨(centre_mem hn).1.trans_le hq.1,hq.2⟩).2 hq.1

theorem G_limits (k : ℕ) {d : ℝ} (hd : 0<d) :
    Tendsto (G (k+3) d (ell k)) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (G (k+3) d (ell k)) (𝓝[<] 1) (𝓝 1) := by
  let n : ℝ := k+3
  let s := n*d
  let D := fun a => f (k+1) (Real.exp (-(s+a)))
  have hn : 0<n := by positivity
  have hs : 0<s := mul_pos hn hd
  have hD : Tendsto D atTop atTop := (tilted_tendsto_atTop (k+1)).comp (tendsto_atTop_add_const_left _ s tendsto_id)
  have hA := tail_antitone k hs
  constructor
  · apply ((branch_ratio_limit hA.1 (fun a ha => (tail_pos k hs ha (Or.inl rfl)).le) hD).comp
      (J_tendsto_zero_right n hn)).congr'
    filter_upwards [Ioo_mem_nhdsGT (centre_mem hn).1] with q hq
    exact ((G_ratio k hd ⟨hq.1,hq.2.trans (centre_mem hn).2⟩).1 hq.2.le).symm
  · have hh := ((branch_ratio_limit hA.2 (fun a ha => (tail_pos k hs ha (Or.inr rfl)).le) hD).comp
      (J_tendsto_one_left n hn)).congr' (show ∀ᶠ q in 𝓝[<] (1:ℝ),
          tail k s (R n) (J n q) / D (J n q) = 1-G n d (ell k) q from by
        filter_upwards [Ioo_mem_nhdsLT (centre_mem hn).2] with q hq
        exact ((G_ratio k hd ⟨(centre_mem hn).1.trans hq.1,hq.2⟩).2 hq.1.le).symm)
    simpa only [sub_sub_cancel,sub_zero] using (tendsto_const_nhds (x := (1:ℝ))).sub hh
#print axioms G_strictMono
#print axioms G_limits
end GammaPrediction.Denominator
