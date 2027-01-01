import GammaPredictionEndpointProof
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Group.LIntegral

open Set Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace GammaPrediction.Branches

def L (n : ℝ) := Ioo 0 (centre n)
def R (n : ℝ) := Ioo (centre n) 1

theorem lower_exists {n a : ℝ} (hn : 0<n) (ha : 0<a) :
    ∃ q ∈ L n, J n q = a := by
  have hc := centre_mem hn
  have hfar := (J_tendsto_zero_right n hn).eventually_gt_atTop a
  have hnear : ∀ᶠ q in 𝓝[>] (0:ℝ), q < centre n :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hc.1)
  have hself : ∀ᶠ q in 𝓝[>] (0:ℝ), 0<q := self_mem_nhdsWithin
  obtain ⟨x,hx,hxc,hxa⟩ := (hself.and (hnear.and hfar)).exists
  have hcont : ContinuousOn (J n) (Icc x (centre n)) := fun q hq =>
    (hasDerivAt_J ⟨lt_of_lt_of_le hx hq.1,lt_of_le_of_lt hq.2 hc.2⟩).continuousAt.continuousWithinAt
  obtain ⟨q,hq,he⟩ := intermediate_value_Ioo' hxc.le hcont
    (show a ∈ Ioo (J n (centre n)) (J n x) by simpa [J_centre hn] using And.intro ha hxa)
  exact ⟨q,⟨lt_trans hx hq.1,hq.2⟩,he⟩

theorem upper_exists {n a : ℝ} (hn : 0<n) (ha : 0<a) :
    ∃ q ∈ R n, J n q = a := by
  have hc := centre_mem hn
  have hfar := (J_tendsto_one_left n hn).eventually_gt_atTop a
  have hnear : ∀ᶠ q in 𝓝[<] (1:ℝ), centre n < q :=
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hc.2)
  have hself : ∀ᶠ q in 𝓝[<] (1:ℝ), q<1 := self_mem_nhdsWithin
  obtain ⟨x,hx,hxc,hxa⟩ := (hself.and (hnear.and hfar)).exists
  have hcont : ContinuousOn (J n) (Icc (centre n) x) := fun q hq =>
    (hasDerivAt_J ⟨lt_of_lt_of_le hc.1 hq.1,lt_of_le_of_lt hq.2 hx⟩).continuousAt.continuousWithinAt
  obtain ⟨q,hq,he⟩ := intermediate_value_Ioo hxc.le hcont
    (show a ∈ Ioo (J n (centre n)) (J n x) by simpa [J_centre hn] using And.intro ha hxa)
  exact ⟨q,⟨hq.1,lt_trans hq.2 hx⟩,he⟩

def minus (n a : ℝ) : ℝ := by classical exact if h : ∃ q ∈ L n, J n q = a then Classical.choose h else centre n
def plus (n a : ℝ) : ℝ := by classical exact if h : ∃ q ∈ R n, J n q = a then Classical.choose h else centre n

theorem minus_spec {n a : ℝ} (hn : 0<n) (ha : 0<a) :
    minus n a ∈ L n ∧ J n (minus n a) = a := by
  rw [minus,dif_pos (lower_exists hn ha)]; exact Classical.choose_spec (lower_exists hn ha)
theorem plus_spec {n a : ℝ} (hn : 0<n) (ha : 0<a) :
    plus n a ∈ R n ∧ J n (plus n a) = a := by
  rw [plus,dif_pos (upper_exists hn ha)]; exact Classical.choose_spec (upper_exists hn ha)

theorem lower_pos {n q : ℝ} (hn : 0<n) (hq : q ∈ L n) : 0 < J n q := by
  rw [← J_centre hn]
  exact J_strictAnti_left hn ⟨hq.1,hq.2.le⟩ ⟨(centre_mem hn).1,le_rfl⟩ hq.2
theorem upper_pos {n q : ℝ} (hn : 0<n) (hq : q ∈ R n) : 0 < J n q := by
  rw [← J_centre hn]
  exact J_strictMono_right hn ⟨le_rfl,(centre_mem hn).2⟩ ⟨hq.1.le,hq.2⟩ hq.1

theorem minus_J {n q : ℝ} (hn : 0<n) (hq : q ∈ L n) : minus n (J n q) = q := by
  obtain ⟨hm,he⟩ := minus_spec hn (lower_pos hn hq)
  exact (J_strictAnti_left hn).injOn ⟨hm.1,hm.2.le⟩ ⟨hq.1,hq.2.le⟩ he
theorem plus_J {n q : ℝ} (hn : 0<n) (hq : q ∈ R n) : plus n (J n q) = q := by
  obtain ⟨hm,he⟩ := plus_spec hn (upper_pos hn hq)
  exact (J_strictMono_right hn).injOn ⟨hm.1.le,hm.2⟩ ⟨hq.1.le,hq.2⟩ he

theorem delta_increasing {n : ℝ} (hn : 0<n) :
    StrictMonoOn (fun a => 1-(n+1)*minus n a) (Ioi 0) ∧
    StrictMonoOn (fun a => (n+1)*plus n a-1) (Ioi 0) :=
  ⟨lower_delta_strictMono hn _ (fun _ ha => minus_spec hn ha),
   upper_delta_strictMono hn _ (fun _ ha => plus_spec hn ha)⟩

def slope (n q : ℝ) := ((n+1)*q-1)/(q*(1-q))
def density (n q : ℝ) := n * (1-q)^(n-1)
def weight (n : ℝ) (inv : ℝ → ℝ) (a : ℝ) := density n (inv a) / |slope n (inv a)|

theorem slope_ne_zero {n q : ℝ} (hn : 0<n) (hq : q ∈ Ioo (0:ℝ) 1) (h : q ≠ centre n) :
    slope n q ≠ 0 := by
  refine div_ne_zero (fun he => h ?_) (mul_ne_zero hq.1.ne' (sub_pos.mpr hq.2).ne')
  apply (eq_div_iff (by positivity : n+1 ≠ 0)).mpr
  linarith only [sub_eq_zero.mp he,mul_comm q (n+1)]

/-- Change variables on any measurable portion of either regular branch.
The test function may have endpoint singularities. The equality is between
nonnegative integrals and does not presuppose their finiteness. -/
theorem branch_integral {n : ℝ} (hn : 0<n) {S : Set ℝ} (hS : MeasurableSet S)
    (hs : S ⊆ Ioo (0:ℝ) 1) (hc : centre n ∉ S) (hi : InjOn (J n) S)
    (inv : ℝ → ℝ) (hinv : ∀ q ∈ S, inv (J n q) = q) (g : ℝ → ℝ≥0∞) :
    (∫⁻ q in S, ENNReal.ofReal (density n q) * g (J n q)) =
    ∫⁻ a in (J n) '' S, ENNReal.ofReal (weight n inv a) * g a := by
  have hd (q : ℝ) (hq : q ∈ S) : HasDerivWithinAt (J n) (slope n q) S q :=
    (hasDerivAt_J (hs hq)).hasDerivWithinAt
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hS
    (fun q hq => (hd q hq).hasFDerivWithinAt) hi]
  apply setLIntegral_congr_fun hS
  apply ae_of_all
  intro q hq
  rw [ContinuousLinearMap.det_one_smulRight,weight,hinv q hq,← mul_assoc,
    ← ENNReal.ofReal_mul (abs_nonneg _)]
  have hnz := abs_ne_zero.mpr (slope_ne_zero hn (hs hq) (fun h => hc (h ▸ hq)))
  rw [show |slope n q| * (density n q / |slope n q|) = density n q by field_simp]

#print axioms delta_increasing
#print axioms branch_integral


/-- The factorisation of the Jacobian weight is pointwise on the regular
part of the interval. This is the constant in the paper. -/
theorem weight_factor {n q : ℝ} (hn : 0<n) (hq : q ∈ Ioo (0:ℝ) 1) :
    density n q / |slope n q| =
      branchConstant n * Real.exp (-J n q) / |(n+1)*q-1| := by
  have hc := sub_pos.mpr hq.2
  have hn1 : 0<n+1 := by linarith
  have hpos : 0<q*(1-q) := mul_pos hq.1 hc
  have hpow : (1-q)^(n-1) * (1-q) = (1-q)^n := by
    conv_lhs => rhs; rw [← Real.rpow_one (1-q)]
    rw [← Real.rpow_add hc,sub_add_cancel]
  have hid : branchConstant n * Real.exp (-J n q) = n*q*(1-q)^n := by
    calc
      _ = Real.exp (Real.log n + Real.log q + Real.log (1-q)*n) := by
        unfold branchConstant J
        rw [Real.rpow_def_of_pos (div_pos hn hn1),Real.log_div hn.ne' hn1.ne',← Real.exp_add]
        congr 1
        ring
      _ = _ := by rw [Real.exp_add,Real.exp_add,Real.exp_log hn,Real.exp_log hq.1,
                      Real.rpow_def_of_pos hc]
  rw [hid]
  unfold density slope
  rw [abs_div,abs_of_pos hpos,div_div_eq_mul_div]
  congr 1
  calc
    _ = n*q*((1-q)^(n-1)*(1-q)) := by ring
    _ = _ := by rw [hpow]

/-- Images of portions of a regular branch are exactly the requested
positive levels. -/
theorem lower_image {n : ℝ} (hn : 0<n) {A : Set ℝ} (hA : A ⊆ Ioi 0) :
    J n '' (L n ∩ J n ⁻¹' A) = A := by
  ext a
  constructor
  · rintro ⟨q,hq,rfl⟩; exact hq.2
  · intro ha
    obtain ⟨hq,he⟩ := minus_spec hn (hA ha)
    exact ⟨_,⟨hq,show J n _ ∈ A by rw [he]; exact ha⟩,he⟩

theorem upper_image {n : ℝ} (hn : 0<n) {A : Set ℝ} (hA : A ⊆ Ioi 0) :
    J n '' (R n ∩ J n ⁻¹' A) = A := by
  ext a
  constructor
  · rintro ⟨q,hq,rfl⟩; exact hq.2
  · intro ha
    obtain ⟨hq,he⟩ := plus_spec hn (hA ha)
    exact ⟨_,⟨hq,show J n _ ∈ A by rw [he]; exact ha⟩,he⟩

/-- On either branch the pushforward of the beta weight has the paper's
density on every measurable set of positive levels. -/
theorem two_branch_substitution {n : ℝ} (hn : 0<n) {A : Set ℝ}
    (hA : MeasurableSet A) (hpos : A ⊆ Ioi 0) (g : ℝ → ℝ≥0∞) :
    let formula := fun (S : Set ℝ) (inv : ℝ → ℝ) =>
      (∫⁻ q in S ∩ J n ⁻¹' A, ENNReal.ofReal (density n q) * g (J n q)) =
      ∫⁻ a in A, ENNReal.ofReal (branchConstant n * Real.exp (-a) / |(n+1)*inv a-1|) * g a
    formula (L n) (minus n) ∧ formula (R n) (plus n) := by
  have hm : Measurable (J n) := by unfold J; fun_prop
  have hc := centre_mem hn
  dsimp only
  constructor
  · rw [branch_integral hn (S := L n ∩ J n ⁻¹' A) (measurableSet_Ioo.inter (hm hA))
        (fun q hq => ⟨hq.1.1,hq.1.2.trans hc.2⟩)
        (fun h => (lt_irrefl _) h.1.2)
        ((J_strictAnti_left hn).injOn.mono (by intro q hq; exact  ⟨hq.1.1,hq.1.2.le⟩))
        (minus n) (fun q hq => minus_J hn hq.1) g,lower_image hn hpos]
    apply setLIntegral_congr_fun hA
    apply ae_of_all
    intro a ha
    obtain ⟨h,he⟩ := minus_spec hn (hpos ha)
    rw [weight,weight_factor hn ⟨h.1,h.2.trans hc.2⟩,he]
  · rw [branch_integral hn (S := R n ∩ J n ⁻¹' A) (measurableSet_Ioo.inter (hm hA))
        (fun q hq => ⟨hc.1.trans hq.1.1,hq.1.2⟩)
        (fun h => (lt_irrefl _) h.1.1)
        ((J_strictMono_right hn).injOn.mono (by intro q hq; exact  ⟨hq.1.1.le,hq.1.2⟩))
        (plus n) (fun q hq => plus_J hn hq.1) g,upper_image hn hpos]
    apply setLIntegral_congr_fun hA
    apply ae_of_all
    intro a ha
    obtain ⟨h,he⟩ := plus_spec hn (hpos ha)
    rw [weight,weight_factor hn ⟨hc.1.trans h.1,h.2⟩,he]

#print axioms weight_factor
#print axioms two_branch_substitution


theorem shift_window (a s : ℝ) (f : ℝ → ℝ≥0∞) :
    (∫⁻ v in Ioo a (a+s), f v) = ∫⁻ u in Ioo 0 s, f (u+a) := by
  rw [← lintegral_indicator measurableSet_Ioo,← lintegral_indicator measurableSet_Ioo]
  have h := lintegral_add_right_eq_self (μ := (volume : Measure ℝ))
    ((Ioo a (a+s)).indicator f) a
  rw [← h]
  apply lintegral_congr
  intro u
  by_cases hu : u ∈ Ioo (0:ℝ) s
  · have hu' : u+a ∈ Ioo a (a+s) := ⟨by linarith [hu.1],by linarith [hu.2]⟩
    simp [hu,hu']
  · have hu' : u+a ∉ Ioo a (a+s) := fun h => hu ⟨by linarith [h.1],by linarith [h.2]⟩
    simp [hu,hu']

/-- Both unnormalised tail numerators at augmented level a+s, expressed on
the fixed interval 0<u<s. The formula includes a=0 (the central share).
ell is any nonnegative density, supplied as an extended nonnegative function. -/
theorem tail_numerators {n a s : ℝ} (hn : 0<n) (ha : 0≤a) (ell : ℝ → ℝ≥0∞) :
    let formula := fun (S : Set ℝ) (inv : ℝ → ℝ) =>
      (∫⁻ q in S ∩ J n ⁻¹' Ioo a (a+s),
        ENNReal.ofReal (density n q) * ell (a+s-J n q)) =
      ∫⁻ u in Ioo 0 s, ENNReal.ofReal
        (branchConstant n * Real.exp (-(u+a)) / |(n+1)*inv (u+a)-1|) * ell (s-u)
    formula (L n) (minus n) ∧ formula (R n) (plus n) := by
  have hh := two_branch_substitution hn (A := Ioo a (a+s)) measurableSet_Ioo
    (fun _ hx => lt_of_le_of_lt ha hx.1) (fun v => ell (a+s-v))
  dsimp only at hh ⊢
  constructor
  · rw [hh.1,shift_window]
    apply lintegral_congr
    intro u
    rw [show a+s-(u+a) = s-u by ring]
  · rw [hh.2,shift_window]
    apply lintegral_congr
    intro u
    rw [show a+s-(u+a) = s-u by ring]

#print axioms tail_numerators

/-- The exponentially tilted branch numerator decreases weakly as the trial
level a increases. This needs only nonnegativity of the past density and
holds for both inverse branches. -/
theorem tilted_numerators_antitone {n s : ℝ} (hn : 0<n) (ell : ℝ → ℝ≥0∞) :
    let N := fun (S : Set ℝ) (a : ℝ) =>
      ENNReal.ofReal (Real.exp (a+s)) *
      ∫⁻ q in S ∩ J n ⁻¹' Ioo a (a+s), ENNReal.ofReal (density n q) * ell (a+s-J n q)
    AntitoneOn (N (L n)) (Ici 0) ∧ AntitoneOn (N (R n)) (Ici 0) := by
  let C := branchConstant n
  have hC : 0 < C := branchConstant_pos hn
  have transform (S : Set ℝ) (inv : ℝ → ℝ) (a : ℝ)
      (h : (∫⁻ q in S ∩ J n ⁻¹' Ioo a (a+s), ENNReal.ofReal (density n q) * ell (a+s-J n q)) =
        ∫⁻ u in Ioo 0 s, ENNReal.ofReal (C * Real.exp (-(u+a)) / |(n+1)*inv (u+a)-1|) * ell (s-u)) :
      ENNReal.ofReal (Real.exp (a+s)) * (∫⁻ q in S ∩ J n ⁻¹' Ioo a (a+s),
        ENNReal.ofReal (density n q) * ell (a+s-J n q)) =
      ∫⁻ u in Ioo 0 s, ENNReal.ofReal (C * Real.exp (s-u) / |(n+1)*inv (u+a)-1|) * ell (s-u) := by
    rw [h,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr
    intro u
    rw [← mul_assoc,← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    congr 2
    rw [← mul_div_assoc, mul_left_comm,← Real.exp_add]
    ring_nf
  have cmp (inv : ℝ → ℝ) (a b : ℝ) (ha : 0≤a) (hab : a≤b)
      (hdelta : MonotoneOn (fun v => |(n+1)*inv v-1|) (Ioi 0))
      (hpos : ∀ v > 0, 0 < |(n+1)*inv v-1|) :
      (∫⁻ u in Ioo 0 s, ENNReal.ofReal (C * Real.exp (s-u) / |(n+1)*inv (u+b)-1|) * ell (s-u)) ≤
      ∫⁻ u in Ioo 0 s, ENNReal.ofReal (C * Real.exp (s-u) / |(n+1)*inv (u+a)-1|) * ell (s-u) := by
    apply setLIntegral_mono' measurableSet_Ioo
    intro u hu
    apply mul_le_mul_right'
    apply ENNReal.ofReal_le_ofReal
    have hu' := add_pos_of_pos_of_nonneg hu.1 ha
    have huv := add_le_add_left hab u
    exact div_le_div_of_nonneg_left (mul_nonneg hC.le (Real.exp_nonneg _)) (hpos _ hu')
      (hdelta hu' (hu'.trans_le huv) huv)
  have hl (v : ℝ) (hv : 0<v) : (n+1)*minus n v < 1 := by
    have h := (minus_spec hn hv).1.2
    have := (lt_div_iff₀ (by linarith : 0<n+1)).mp h
    linarith only [this,mul_comm (minus n v) (n+1)]
  have hr (v : ℝ) (hv : 0<v) : 1 < (n+1)*plus n v := by
    have h := (plus_spec hn hv).1.1
    have := (div_lt_iff₀ (by linarith : 0<n+1)).mp h
    linarith only [this,mul_comm (plus n v) (n+1)]
  dsimp only
  constructor
  · intro a ha b hb hab
    dsimp only
    rw [transform _ _ _ (tail_numerators hn hb ell).1,transform _ _ _ (tail_numerators hn ha ell).1]
    refine cmp _ _ _ ha hab ?_ ?_
    · intro v hv w hw hvw
      dsimp only
      rw [abs_of_neg (sub_neg.mpr (hl v hv)),abs_of_neg (sub_neg.mpr (hl w hw))]
      simp only [neg_sub]; exact (delta_increasing hn).1.monotoneOn hv hw hvw
    · intro v hv; exact abs_pos.mpr (sub_ne_zero.mpr (hl v hv).ne)
  · intro a ha b hb hab
    dsimp only
    rw [transform _ _ _ (tail_numerators hn hb ell).2,transform _ _ _ (tail_numerators hn ha ell).2]
    refine cmp _ _ _ ha hab ?_ ?_
    · intro v hv w hw hvw
      dsimp only
      rw [abs_of_pos (sub_pos.mpr (hr v hv)),abs_of_pos (sub_pos.mpr (hr w hw))]
      exact (delta_increasing hn).2.monotoneOn hv hw hvw
    · intro v hv; exact abs_pos.mpr (sub_ne_zero.mpr (hr v hv).ne')
#print axioms tilted_numerators_antitone

end GammaPrediction.Branches
