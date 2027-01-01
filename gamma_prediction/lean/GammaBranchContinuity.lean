import GammaBranchGeometry
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace GammaPrediction.Branches

def deltaMinus (n a : ℝ) := 1-(n+1)*minus n a
def deltaPlus (n a : ℝ) := (n+1)*plus n a-1

theorem deltaMinus_range {n a : ℝ} (hn : 0<n) (ha : 0<a) : deltaMinus n a ∈ Ioo (0:ℝ) 1 := by
  have hm := (minus_spec hn ha).1
  have hn1 : 0<n+1 := by linarith
  have hv := (lt_div_iff₀ hn1).mp hm.2
  unfold deltaMinus
  constructor
  · nlinarith
  · have := mul_pos hn1 hm.1
    linarith

theorem deltaPlus_range {n a : ℝ} (hn : 0<n) (ha : 0<a) : deltaPlus n a ∈ Ioo (0:ℝ) n := by
  have hm := (plus_spec hn ha).1
  have hn1 : 0<n+1 := by linarith
  have hv := (div_lt_iff₀ hn1).mp hm.1
  unfold deltaPlus
  constructor
  · nlinarith
  · nlinarith [mul_pos hn1 (sub_pos.mpr hm.2)]

theorem deltaMinus_cont {n a : ℝ} (hn : 0<n) (ha : 0<a) : ContinuousAt (deltaMinus n) a := by
  apply (delta_increasing hn).1.continuousAt_of_image_mem_nhds (Ioi_mem_nhds ha)
  apply mem_of_superset (Ioo_mem_nhds (deltaMinus_range hn ha).1 (deltaMinus_range hn ha).2)
  intro x hx
  let q := (1-x)/(n+1)
  have hn1 : 0<n+1 := by linarith
  have hq : q ∈ L n := by
    constructor
    · exact div_pos (sub_pos.mpr hx.2) hn1
    · exact div_lt_div_of_pos_right (by linarith [hx.1]) hn1
  refine ⟨J n q,lower_pos hn hq,?_⟩
  change deltaMinus n (J n q) = x
  rw [deltaMinus,minus_J hn hq]
  dsimp [q]
  field_simp

theorem deltaPlus_cont {n a : ℝ} (hn : 0<n) (ha : 0<a) : ContinuousAt (deltaPlus n) a := by
  apply (delta_increasing hn).2.continuousAt_of_image_mem_nhds (Ioi_mem_nhds ha)
  apply mem_of_superset (Ioo_mem_nhds (deltaPlus_range hn ha).1 (deltaPlus_range hn ha).2)
  intro x hx
  let q := (x+1)/(n+1)
  have hn1 : 0<n+1 := by linarith
  have hq : q ∈ R n := by
    constructor
    · exact div_lt_div_of_pos_right (by linarith [hx.1]) hn1
    · exact (div_lt_one hn1).mpr (by linarith [hx.2])
  refine ⟨J n q,upper_pos hn hq,?_⟩
  change deltaPlus n (J n q) = x
  rw [deltaPlus,plus_J hn hq]
  dsimp [q]
  field_simp

theorem deltaMinus_abs {n a : ℝ} (hn : 0<n) (ha : 0<a) :
    |(n+1)*minus n a-1| = deltaMinus n a := by
  rw [abs_of_nonpos]
  · unfold deltaMinus; ring
  · have := (deltaMinus_range hn ha).1
    unfold deltaMinus at this
    linarith

theorem deltaPlus_abs {n a : ℝ} (hn : 0<n) (ha : 0<a) :
    |(n+1)*plus n a-1| = deltaPlus n a := abs_of_pos (deltaPlus_range hn ha).1

#print axioms deltaMinus_cont
#print axioms deltaPlus_cont
end GammaPrediction.Branches

namespace GammaPrediction

/-- The shifted numerator is continuous even at a=0. The zero-shift
integrand dominates all shifts, so no bound on the singularity at zero
is needed beyond integrability at that point. -/
theorem branchNumerator_continuousOn {s : ℝ} {w δ : ℝ → ℝ}
    (hw : ∀ r ∈ Ioo (0:ℝ) s, 0 ≤ w (s-r))
    (hδ : MonotoneOn δ (Ioi 0))
    (hδp : ∀ r > 0, 0 < δ r)
    (hδc : ∀ r > 0, ContinuousAt δ r)
    (hint : ∀ a ≥ 0, IntegrableOn (fun r => w (s-r)/δ (a+r)) (Ioo 0 s)) :
    ContinuousOn (branchNumerator s w δ) (Ici 0) := by
  intro a ha
  unfold branchNumerator
  apply continuousWithinAt_of_dominated (bound := fun r => w (s-r)/δ r)
  · filter_upwards [self_mem_nhdsWithin] with b hb
    exact (hint b hb).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with b hb
    filter_upwards [ae_restrict_mem (measurableSet_Ioo : MeasurableSet (Ioo (0:ℝ) s))] with r hr
    have hbr : 0 < b+r := add_pos_of_nonneg_of_pos hb hr.1
    rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (hw r hr) (hδp _ hbr).le)]
    exact div_le_div_of_nonneg_left (hw r hr) (hδp _ hr.1) (hδ hr.1 hbr (le_add_of_nonneg_left (show 0≤b from hb)))
  · simpa using hint 0 le_rfl
  · filter_upwards [ae_restrict_mem (measurableSet_Ioo : MeasurableSet (Ioo (0:ℝ) s))] with r hr
    have har : 0<a+r := add_pos_of_nonneg_of_pos ha hr.1
    exact (continuousAt_const.div ((hδc _ har).comp (f := fun z : ℝ => z+r)
      (continuousAt_id.add continuousAt_const)) (hδp _ har).ne').continuousWithinAt

/-- Inversion is fully discharged for any BranchCertificate with continuous
inverse-branch denominators and a continuous divergent augmented density. -/
theorem inversion_from_continuous_certificate {n d : ℝ} (hn : 0<n) (hd : 0<d)
    {ell ellAug : ℝ → ℝ} (B : BranchCertificate n d ell ellAug)
    (hδc : ∀ δ ∈ ({B.dm,B.dp} : Set (ℝ → ℝ)), ∀ a>0, ContinuousAt δ a)
    (hDc : ∀ t>0, ContinuousAt (tilted ellAug) t)
    (hDlim : Tendsto (tilted ellAug) atTop atTop) :
    StrictMonoOn (G n d ell) (Ioo 0 1) ∧ ContinuousOn (extendedG n d ell) (Icc 0 1) := by
  let s := n*d
  let C := branchConstant n
  let D := fun a => tilted ellAug (s+a)
  let Nm := fun a => C * branchNumerator s (tilted ell) B.dm a
  let Np := fun a => C * branchNumerator s (tilted ell) B.dp a
  have hs : 0<s := mul_pos hn hd
  have hc : 0<C := branchConstant_pos hn
  have hprop (δ : ℝ → ℝ) (hδ : δ ∈ ({B.dm,B.dp} : Set (ℝ → ℝ))) :=
    B.delta_properties δ hδ
  have hm := hprop _ (by simp : B.dm ∈ ({B.dm,B.dp} : Set (ℝ → ℝ)))
  have hp := hprop _ (by simp : B.dp ∈ ({B.dm,B.dp} : Set (ℝ → ℝ)))
  have hNm : ContinuousOn Nm (Ici 0) := continuousOn_const.mul (branchNumerator_continuousOn B.nonnegative hm.1 hm.2.1 (hδc _ (by simp)) hm.2.2.1)
  have hNp : ContinuousOn Np (Ici 0) := continuousOn_const.mul (branchNumerator_continuousOn B.nonnegative hp.1 hp.2.1 (hδc _ (by simp)) hp.2.2.1)
  have hDa (a : ℝ) (ha : a ∈ Ici 0) : 0 < D a := B.denominator_pos _ (add_pos_of_pos_of_nonneg hs ha)
  have hD : ContinuousOn D (Ici 0) := fun a ha => ((hDc _ (add_pos_of_pos_of_nonneg hs ha)).comp
    (f := fun a : ℝ => s+a) (continuousAt_const.add continuousAt_id)).continuousWithinAt
  have hManti : AntitoneOn Nm (Ici 0) := fun a ha b hb hab => mul_le_mul_of_nonneg_left
    (numerator_antitone B.nonnegative hm.1 hm.2.1 hm.2.2.1 ha hb hab) hc.le
  have hPanti : AntitoneOn Np (Ici 0) := fun a ha b hb hab => mul_le_mul_of_nonneg_left
    (numerator_antitone B.nonnegative hp.1 hp.2.1 hp.2.2.1 ha hb hab) hc.le
  have hlim : Tendsto D atTop atTop := hDlim.comp (tendsto_atTop_add_const_left _ s tendsto_id)
  have hJleft : Tendsto (G n d ell) (𝓝[>] 0) (𝓝 0) := by
    apply ((branch_ratio_limit hManti (fun a ha => (mul_pos hc (hm.2.2.2 a ha)).le) hlim).comp
      (J_tendsto_zero_right n hn)).congr'
    filter_upwards [Ioo_mem_nhdsGT (centre_mem hn).1] with q hq
    exact (B.lower_formula q ⟨hq.1,hq.2.le⟩).symm
  have hJright : Tendsto (G n d ell) (𝓝[<] 1) (𝓝 1) := by
    have he := ((branch_ratio_limit hPanti (fun a ha => (mul_pos hc (hp.2.2.2 a ha)).le) hlim).comp
      (J_tendsto_one_left n hn)).congr' (show ∀ᶠ q in 𝓝[<] (1:ℝ),
      Np (J n q)/D (J n q) = 1-G n d ell q from by
        filter_upwards [Ioo_mem_nhdsLT (centre_mem hn).2] with q hq
        exact (B.upper_formula q ⟨hq.1.le,hq.2⟩).symm)
    simpa only [sub_sub_cancel,sub_zero] using (tendsto_const_nhds (x := (1:ℝ))).sub he
  refine ⟨gamma_monotone_from_certificate hn hd B,?_⟩
  have hLeft : ContinuousOn (extendedG n d ell) (Ioc 0 (centre n)) := by
    apply ((hNm.div hD (fun a ha => (hDa a ha).ne')).comp
      (fun q hq => (hasDerivAt_J (n := n) ⟨hq.1,hq.2.trans_lt (centre_mem hn).2⟩).continuousAt.continuousWithinAt)
      (fun q hq => J_nonneg hn ⟨hq.1,hq.2.trans_lt (centre_mem hn).2⟩)).congr
    intro q hq
    rw [extendedG_eq _ ⟨hq.1,hq.2.trans_lt (centre_mem hn).2⟩,B.lower_formula q hq]
    rfl
  have hRight : ContinuousOn (extendedG n d ell) (Ico (centre n) 1) := by
    apply (continuousOn_const.sub ((hNp.div hD (fun a ha => (hDa a ha).ne')).comp
      (fun q hq => (hasDerivAt_J (n := n) ⟨(centre_mem hn).1.trans_le hq.1,hq.2⟩).continuousAt.continuousWithinAt)
      (fun q hq => J_nonneg hn ⟨(centre_mem hn).1.trans_le hq.1,hq.2⟩))).congr
    intro q hq
    rw [extendedG_eq _ ⟨(centre_mem hn).1.trans_le hq.1,hq.2⟩]
    change G n d ell q = 1 - C * branchNumerator s (tilted ell) B.dp (J n q) / D (J n q)
    rw [show C * branchNumerator s (tilted ell) B.dp (J n q) / D (J n q) = 1-G n d ell q from (B.upper_formula q hq).symm]
    ring
  have hLeft' : ContinuousOn (extendedG n d ell) (Icc 0 (centre n)) := by
    intro q hq
    rcases eq_or_lt_of_le hq.1 with h|h
    · subst q
      rw [← continuousWithinAt_diff_self,show Icc 0 (centre n) \ {0} = Ioc 0 (centre n) by ext x; simp,
        ContinuousWithinAt,nhdsWithin_Ioc_eq_nhdsGT (centre_mem hn).1]
      rw [show extendedG n d ell 0 = 0 by simp [extendedG]]
      apply hJleft.congr'
      filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with x hx
      exact (extendedG_eq ell hx).symm
    · have hne : q ≠ 0 := h.ne'
      rw [← continuousWithinAt_diff_singleton (y := (0:ℝ))]
      apply (hLeft q ⟨h,hq.2⟩).mono
      intro x hx
      exact ⟨lt_of_le_of_ne hx.1.1 (show x ≠ 0 from hx.2).symm,hx.1.2⟩
  have hRight' : ContinuousOn (extendedG n d ell) (Icc (centre n) 1) := by
    intro q hq
    rcases eq_or_lt_of_le hq.2 with h|h
    · subst q
      rw [← continuousWithinAt_diff_self,show Icc (centre n) 1 \ {1} = Ico (centre n) 1 by ext x; simp,
        ContinuousWithinAt,nhdsWithin_Ico_eq_nhdsLT (centre_mem hn).2]
      rw [show extendedG n d ell 1 = 1 by simp [extendedG]]
      apply hJright.congr'
      filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with x hx
      exact (extendedG_eq ell hx).symm
    · rw [← continuousWithinAt_diff_singleton (y := (1:ℝ))]
      exact (hRight q ⟨hq.1,h⟩).mono (fun x hx => ⟨hx.1.1,lt_of_le_of_ne hx.1.2 hx.2⟩)
  have hU := ContinuousOn.union_isClosed isClosed_Icc isClosed_Icc hLeft' hRight'
  rw [Icc_union_Icc_eq_Icc (centre_mem hn).1.le (centre_mem hn).2.le] at hU
  exact hU
#print axioms branchNumerator_continuousOn
#print axioms inversion_from_continuous_certificate
end GammaPrediction
