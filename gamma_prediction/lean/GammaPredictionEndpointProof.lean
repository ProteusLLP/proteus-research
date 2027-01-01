import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Distributions.Gamma
import Mathlib.Tactic

/-!
# Exact Gamma prediction intervals

Formal core of James P. Norman, *Exact Frequentist Prediction Intervals for a
Gamma Distribution with Unknown Shape and Scale*, Sections 2–3 and Appendix A.
The paper's probability-density and change-of-variables interfaces are kept
as hypotheses, rather than asserted as axioms.
-/

open Set MeasureTheory Filter
open scoped ENNReal BigOperators Topology
noncomputable section
namespace GammaPrediction

def J (n q : ℝ) : ℝ :=
  n * Real.log n - (n + 1) * Real.log (n + 1) -
    Real.log q - n * Real.log (1 - q)

def centre (n : ℝ) : ℝ := 1 / (n + 1)

def share (s y : ℝ) : ℝ := y / (s + y)

def multiplier (n q : ℝ) : ℝ := n * q / (1 - q)

theorem centre_mem {n : ℝ} (hn : 0 < n) : centre n ∈ Ioo (0 : ℝ) 1 := by
  unfold centre
  constructor
  · positivity
  · apply (div_lt_iff₀ (by linarith : 0 < n + 1)).2
    linarith

theorem share_mem {s y : ℝ} (hs : 0 < s) (hy : 0 < y) :
    share s y ∈ Ioo (0 : ℝ) 1 := by
  unfold share
  constructor
  · positivity
  · apply (div_lt_iff₀ (by linarith : 0 < s + y)).2
    linarith

theorem share_strictMono {s : ℝ} (hs : 0 < s) :
    StrictMonoOn (share s) (Ioi 0) := by
  intro x hx y hy hxy
  change 0 < x at hx
  change 0 < y at hy
  unfold share
  apply (div_lt_div_iff₀ (by positivity : 0 < s + x)
    (by positivity : 0 < s + y)).2
  nlinarith [mul_pos hs (sub_pos.mpr hxy)]

theorem share_inverse {s q : ℝ} (hs : 0 < s) (hq : q ∈ Ioo (0 : ℝ) 1) :
    share s (s * q / (1 - q)) = q := by
  have h1 : 0 < 1 - q := sub_pos.mpr hq.2
  have hsum : s + s * q / (1 - q) = s / (1 - q) := by
    field_simp [ne_of_gt h1]
    ring
  unfold share
  rw [hsum]
  field_simp [ne_of_gt h1, ne_of_gt hs]

theorem share_le_iff {s y q : ℝ} (hs : 0 < s) (hy : 0 < y)
    (hq : q ∈ Ioo (0 : ℝ) 1) :
    share s y ≤ q ↔ y ≤ s * q / (1 - q) := by
  unfold share
  rw [div_le_iff₀ (by positivity : 0 < s + y),
    le_div_iff₀ (sub_pos.mpr hq.2)]
  constructor <;> intro h <;> nlinarith

theorem le_share_iff {s y q : ℝ} (hs : 0 < s) (hy : 0 < y)
    (hq : q ∈ Ioo (0 : ℝ) 1) :
    q ≤ share s y ↔ s * q / (1 - q) ≤ y := by
  unfold share
  rw [le_div_iff₀ (by positivity : 0 < s + y),
    div_le_iff₀ (sub_pos.mpr hq.2)]
  constructor <;> intro h <;> nlinarith

/-- The paper's scale-free dispersion, using the observed total and sum of logs. -/
def dispersion (n s l : ℝ) : ℝ := Real.log (s / n) - l / n

/-- Exact candidate augmentation identity, expressed in terms of sufficient statistics. -/
theorem augmentation {n s y l : ℝ} (hn : 0 < n) (hs : 0 < s) (hy : 0 < y) :
    (n + 1) * dispersion (n + 1) (s + y) (l + Real.log y) =
      n * dispersion n s l + J n (share s y) := by
  have hsy : 0 < s + y := by positivity
  have hnp : 0 < n + 1 := by positivity
  have hcomp : 1 - share s y = s / (s + y) := by
    unfold share
    field_simp [ne_of_gt hsy]
  unfold dispersion J
  rw [hcomp]
  unfold share
  rw [Real.log_div (ne_of_gt hsy) (ne_of_gt hnp),
    Real.log_div (ne_of_gt hs) (ne_of_gt hn),
    Real.log_div (ne_of_gt hy) (ne_of_gt hsy),
    Real.log_div (ne_of_gt hs) (ne_of_gt hsy)]
  field_simp [ne_of_gt hn, ne_of_gt hnp]
  ring

theorem dispersion_scale {n s l c : ℝ} (hn : 0 < n) (hs : 0 < s) (hc : 0 < c) :
    dispersion n (c * s) (l + n * Real.log c) = dispersion n s l := by
  unfold dispersion
  rw [show c * s / n = c * (s / n) by ring,
    Real.log_mul (ne_of_gt hc) (ne_of_gt (div_pos hs hn))]
  field_simp [ne_of_gt hn]
  ring

theorem share_scale {s y c : ℝ} (hs : 0 < s) (hy : 0 < y) (hc : 0 < c) :
    share (c * s) (c * y) = share s y := by
  unfold share
  rw [← mul_add]
  field_simp [ne_of_gt hc, ne_of_gt (show 0 < s + y by positivity)]
  ring

/-! Geometry of J, including both branches. -/
theorem hasDerivAt_J {n q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (J n) (((n + 1) * q - 1) / (q * (1 - q))) q := by
  have hq0 : q ≠ 0 := ne_of_gt hq.1
  have hq1 : 1 - q ≠ 0 := ne_of_gt (sub_pos.mpr hq.2)
  have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) q := by
    convert (hasDerivAt_const q (1 : ℝ)).sub (hasDerivAt_id q) using 1
    norm_num
  have hlog := (Real.hasDerivAt_log hq1).comp q hsub
  have h := ((hasDerivAt_const q (n * Real.log n - (n + 1) * Real.log (n + 1))).sub
    (Real.hasDerivAt_log hq0)).sub (hlog.const_mul n)
  convert h using 1
  · field_simp [hq0, hq1]
    ring

theorem J_centre {n : ℝ} (hn : 0 < n) : J n (centre n) = 0 := by
  have hnp : 0 < n + 1 := by positivity
  have hcomp : 1 - centre n = n / (n + 1) := by
    unfold centre
    field_simp [ne_of_gt hnp]
  unfold J
  rw [hcomp]
  unfold centre
  rw [Real.log_div one_ne_zero (ne_of_gt hnp), Real.log_one,
    Real.log_div (ne_of_gt hn) (ne_of_gt hnp)]
  ring

theorem J_strictAnti_left {n : ℝ} (hn : 0 < n) :
    StrictAntiOn (J n) (Ioc 0 (centre n)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioc _ _)
  · intro q hq
    have hq' : q ∈ Ioo (0 : ℝ) 1 := ⟨hq.1, lt_of_le_of_lt hq.2 (centre_mem hn).2⟩
    exact (hasDerivAt_J (n := n) hq').continuousAt.continuousWithinAt
  · intro q hq
    rw [interior_Ioc] at hq
    have hq' : q ∈ Ioo (0 : ℝ) 1 := ⟨hq.1, hq.2.trans (centre_mem hn).2⟩
    rw [(hasDerivAt_J (n := n) hq').deriv]
    apply div_neg_of_neg_of_pos _ (mul_pos hq'.1 (sub_pos.mpr hq'.2))
    have h := (lt_div_iff₀ (by linarith : 0 < n + 1)).1 hq.2
    nlinarith

theorem J_strictMono_right {n : ℝ} (hn : 0 < n) :
    StrictMonoOn (J n) (Ico (centre n) 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ico _ _)
  · intro q hq
    have hq' : q ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le (centre_mem hn).1 hq.1, hq.2⟩
    exact (hasDerivAt_J (n := n) hq').continuousAt.continuousWithinAt
  · intro q hq
    rw [interior_Ico] at hq
    have hq' : q ∈ Ioo (0 : ℝ) 1 := ⟨(centre_mem hn).1.trans hq.1, hq.2⟩
    rw [(hasDerivAt_J (n := n) hq').deriv]
    apply div_pos _ (mul_pos hq'.1 (sub_pos.mpr hq'.2))
    have h := (div_lt_iff₀ (by linarith : 0 < n + 1)).1 hq.1
    nlinarith

theorem J_nonneg {n q : ℝ} (hn : 0 < n) (hq : q ∈ Ioo (0 : ℝ) 1) :
    0 ≤ J n q := by
  rcases le_total q (centre n) with hl | hr
  · rw [← J_centre hn]
    exact (J_strictAnti_left hn).antitoneOn ⟨hq.1, hl⟩ ⟨(centre_mem hn).1, le_rfl⟩ hl
  · rw [← J_centre hn]
    exact (J_strictMono_right hn).monotoneOn ⟨le_rfl, (centre_mem hn).2⟩ ⟨hr, hq.2⟩ hr

/-! Shape cancellation (Lemma 2.1 / Theorem 2.2).
Use exponential kernels on the positive support, which are exactly real powers. -/
def logBetaKernel (n α q : ℝ) : ℝ :=
  (α - 1) * Real.log q + (n * α - 1) * Real.log (1 - q)

def logTiltConstant (n α : ℝ) : ℝ :=
  (α - 1) * (n * Real.log n - (n + 1) * Real.log (n + 1))

theorem log_shape_cancellation (n α q t : ℝ) :
    logBetaKernel n α q - (α - 1) * (t - J n q) =
      logTiltConstant n α - (α - 1) * t + (n - 1) * Real.log (1 - q) := by
  unfold logBetaKernel logTiltConstant J
  ring

theorem shape_cancellation {n α q t : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    q ^ (α - 1) * (1 - q) ^ (n * α - 1) *
        Real.exp (-(α - 1) * (t - J n q)) =
    Real.exp (logTiltConstant n α - (α - 1) * t) * (1 - q) ^ (n - 1) := by
  rw [Real.rpow_def_of_pos hq.1, Real.rpow_def_of_pos (sub_pos.mpr hq.2),
    Real.rpow_def_of_pos (sub_pos.mpr hq.2), ← Real.exp_add, ← Real.exp_add,
    ← Real.exp_add]
  congr 1
  have h := log_shape_cancellation n α q t
  unfold logBetaKernel at h
  linarith only [h, show Real.log q * (α - 1) = (α - 1) * Real.log q by ring,
    show Real.log (1 - q) * (n * α - 1) = (n * α - 1) * Real.log (1 - q) by ring,
    show Real.log (1 - q) * (n - 1) = (n - 1) * Real.log (1 - q) by ring]

def referenceKernel (n : ℝ) (ell : ℝ → ℝ) (t q : ℝ) : ℝ :=
  if q ∈ Ioo (0 : ℝ) 1 ∧ J n q ≤ t then (1 - q) ^ (n - 1) * ell (t - J n q) else 0

def shapeKernel (n α : ℝ) (ell : ℝ → ℝ) (t q : ℝ) : ℝ :=
  if q ∈ Ioo (0 : ℝ) 1 ∧ J n q ≤ t then
    q ^ (α - 1) * (1 - q) ^ (n * α - 1) *
      Real.exp (-(α - 1) * (t - J n q)) * ell (t - J n q)
  else 0

theorem kernel_factor (n α : ℝ) (ell : ℝ → ℝ) (t q : ℝ) :
    shapeKernel n α ell t q =
      Real.exp (logTiltConstant n α - (α - 1) * t) * referenceKernel n ell t q := by
  unfold shapeKernel referenceKernel
  split_ifs with h
  · rw [shape_cancellation h.1, mul_assoc]
  · ring

def normalize (k : ℝ → ℝ) (q : ℝ) : ℝ :=
  (∫ x in Iic q, k x) / (∫ x, k x)

theorem normalize_factor (k : ℝ → ℝ) {c : ℝ} (hc : c ≠ 0) (q : ℝ) :
    normalize (fun x => c * k x) q = normalize k q := by
  unfold normalize
  rw [integral_const_mul, integral_const_mul]
  exact mul_div_mul_left _ _ hc

/-- Normalized conditional CDF does not depend on shape. Scale has been removed by share. -/
theorem conditional_cdf_parameter_free (n α : ℝ) (ell : ℝ → ℝ) (t q : ℝ) :
    normalize (shapeKernel n α ell t) q = normalize (referenceKernel n ell t) q := by
  rw [show shapeKernel n α ell t = fun x =>
    Real.exp (logTiltConstant n α - (α - 1) * t) * referenceKernel n ell t x by
      funext x; exact kernel_factor n α ell t x]
  exact normalize_factor _ (Real.exp_ne_zero _) _

def F (n : ℝ) (ell : ℝ → ℝ) (q t : ℝ) : ℝ :=
  normalize (referenceKernel n ell t) q

def G (n d : ℝ) (ell : ℝ → ℝ) (q : ℝ) : ℝ := F n ell q (n * d + J n q)

/-! Appendix A: the key integral comparison on the two branches. -/
def branchNumerator (s : ℝ) (w delta : ℝ → ℝ) (a : ℝ) : ℝ :=
  ∫ r in Ioo (0 : ℝ) s, w (s - r) / delta (a + r)

theorem numerator_antitone {s : ℝ} {w delta : ℝ → ℝ}
    (hw : ∀ r ∈ Ioo (0 : ℝ) s, 0 ≤ w (s - r))
    (hdelta : MonotoneOn delta (Ioi 0))
    (hpos : ∀ r > 0, 0 < delta r)
    (hint : ∀ a ≥ 0, IntegrableOn (fun r => w (s - r) / delta (a + r)) (Ioo 0 s)) :
    AntitoneOn (branchNumerator s w delta) (Ici 0) := by
  intro a ha b hb hab
  unfold branchNumerator
  apply setIntegral_mono_on (hint b hb) (hint a ha) measurableSet_Ioo
  intro r hr
  have h1 : 0 < a + r := add_pos_of_nonneg_of_pos ha hr.1
  have h2 : 0 < b + r := add_pos_of_nonneg_of_pos hb hr.1
  exact div_le_div_of_nonneg_left (hw r hr) (hpos _ h1)
    (hdelta h1 h2 (by linarith))

theorem ratio_strictAnti {N D : ℝ → ℝ}
    (hN : AntitoneOn N (Ici 0)) (hD : StrictMonoOn D (Ici 0))
    (hNp : ∀ a ≥ 0, 0 < N a) (hDp : ∀ a ≥ 0, 0 < D a) :
    StrictAntiOn (fun a => N a / D a) (Ici 0) := by
  intro a ha b hb hab
  calc
    N b / D b ≤ N a / D b := div_le_div_of_nonneg_right (hN ha hb hab.le) (hDp b hb).le
    _ < N a / D a := div_lt_div_of_pos_left (hNp a ha) (hDp a ha) (hD ha hb hab)

/-- Merge the lower and upper branch formulae. Both include the shared centre
(so continuity across it is encoded by the two identities at a=0). -/
theorem branch_inversion {n : ℝ} (hn : 0 < n) {g L R : ℝ → ℝ}
    (hL : StrictAntiOn L (Ici 0)) (hR : StrictAntiOn R (Ici 0))
    (hl : ∀ q ∈ Ioc 0 (centre n), g q = L (J n q))
    (hr : ∀ q ∈ Ico (centre n) 1, 1 - g q = R (J n q)) :
    StrictMonoOn g (Ioo 0 1) := by
  have hleft : StrictMonoOn g (Ioc 0 (centre n)) := by
    intro x hx y hy hxy
    rw [hl x hx, hl y hy]
    exact hL (J_nonneg hn ⟨hy.1, hy.2.trans_lt (centre_mem hn).2⟩)
      (J_nonneg hn ⟨hx.1, hx.2.trans_lt (centre_mem hn).2⟩)
      (J_strictAnti_left hn hx hy hxy)
  have hright : StrictMonoOn g (Ico (centre n) 1) := by
    intro x hx y hy hxy
    have h := hR
      (J_nonneg hn ⟨(centre_mem hn).1.trans_le hx.1, hx.2⟩)
      (J_nonneg hn ⟨(centre_mem hn).1.trans_le hy.1, hy.2⟩)
      (J_strictMono_right hn hx hy hxy)
    rw [← hr y hy, ← hr x hx] at h
    linarith
  intro x hx y hy hxy
  by_cases hyc : y ≤ centre n
  · exact hleft ⟨hx.1, hxy.le.trans hyc⟩ ⟨hy.1, hyc⟩ hxy
  by_cases hcx : centre n ≤ x
  · exact hright ⟨hcx, hx.2⟩ ⟨hcx.trans hxy.le, hy.2⟩ hxy
  have hxc : x < centre n := lt_of_not_ge hcx
  have hcy : centre n < y := lt_of_not_ge hyc
  exact (hleft ⟨hx.1, hxc.le⟩ ⟨(centre_mem hn).1, le_rfl⟩ hxc).trans
    (hright ⟨le_rfl, (centre_mem hn).2⟩ ⟨hcy.le, hy.2⟩ hcy)

/-! Unique finite inversion: no probability argument is used here. -/
theorem exists_unique_quantile {g : ℝ → ℝ}
    (hmono : StrictMonoOn g (Ioo 0 1)) (hcont : ContinuousOn g (Icc 0 1))
    (h0 : g 0 = 0) (h1 : g 1 = 1) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    ∃! q : ℝ, q ∈ Ioo 0 1 ∧ g q = p := by
  have hp' : p ∈ Ioo (g 0) (g 1) := by rwa [h0, h1]
  obtain ⟨q, hq, heq⟩ := intermediate_value_Ioo zero_le_one hcont hp'
  refine ⟨q, ⟨hq, heq⟩, ?_⟩
  intro r hr
  exact hmono.injOn hr.1 hq (hr.2.trans heq.symm)

theorem quantile_upper_event {g : ℝ → ℝ} (hmono : StrictMonoOn g (Ioo 0 1))
    {s y q p : ℝ} (hs : 0 < s) (hy : 0 < y) (hq : q ∈ Ioo (0 : ℝ) 1)
    (hqp : g q = p) :
    g (share s y) ≤ p ↔ y ≤ s * q / (1 - q) := by
  rw [← hqp, hmono.le_iff_le (share_mem hs hy) hq, share_le_iff hs hy hq]

theorem quantile_lower_event {g : ℝ → ℝ} (hmono : StrictMonoOn g (Ioo 0 1))
    {s y q p : ℝ} (hs : 0 < s) (hy : 0 < y) (hq : q ∈ Ioo (0 : ℝ) 1)
    (hqp : g q = p) :
    p ≤ g (share s y) ↔ s * q / (1 - q) ≤ y := by
  rw [← hqp, hmono.le_iff_le hq (share_mem hs hy), le_share_iff hs hy hq]

theorem multiplier_formula {n s q : ℝ} (hn : 0 < n) :
    (s / n) * multiplier n q = s * q / (1 - q) := by
  unfold multiplier
  by_cases h : 1 - q = 0
  · simp [h]
  · field_simp [ne_of_gt hn, h]
    ring

theorem multiplier_pos {n q : ℝ} (hn : 0 < n) (hq : q ∈ Ioo (0 : ℝ) 1) :
    0 < multiplier n q := div_pos (mul_pos hn hq.1) (sub_pos.mpr hq.2)

theorem increasing_transform_event {g : ℝ → ℝ} (hg : StrictMono g) (y b : ℝ) :
    g y ≤ g b ↔ y ≤ b := hg.le_iff_le

theorem decreasing_transform_event {g : ℝ → ℝ} (hg : StrictAnti g) (y b : ℝ) :
    g y ≤ g b ↔ b ≤ y := by
  constructor
  · intro h
    by_contra hn
    exact (not_lt_of_ge h) (hg (lt_of_not_ge hn))
  · intro h; exact hg.antitone h

end GammaPrediction

namespace GammaPrediction
open ProbabilityTheory
open scoped ProbabilityTheory

/-! A probability integral transform with no strictness requirement on the
conditional CDF: flat parts of the CDF are handled via the greatest root. -/
theorem cdf_level_set {f : ℝ → ℝ} (hcont : Continuous f) (hmono : Monotone f)
    (h0 : f 0 = 0) (h1 : f 1 = 1) {p : ℝ} (hp : p ∈ Ico (0 : ℝ) 1) :
    ∃ q ∈ Icc (0 : ℝ) 1, f q = p ∧ {x | f x ≤ p} = Iic q := by
  let roots : Set ℝ := Icc 0 1 ∩ {x | f x = p}
  have hclosed : IsClosed {x | f x = p} := isClosed_eq hcont continuous_const
  have hc : IsCompact roots := isCompact_Icc.inter_right hclosed
  have hp' : p ∈ Icc (f 0) (f 1) := by rw [h0, h1]; exact ⟨hp.1, hp.2.le⟩
  obtain ⟨r, hr, hrp⟩ := intermediate_value_Icc zero_le_one hcont.continuousOn hp'
  obtain ⟨q, hq⟩ := hc.exists_isGreatest ⟨r, hr, hrp⟩
  have hqm : q ∈ Icc (0 : ℝ) 1 := hq.1.1
  have hqp : f q = p := hq.1.2
  refine ⟨q, hqm, hqp, ?_⟩
  ext x
  change f x ≤ p ↔ x ≤ q
  constructor
  · intro hx
    by_contra! hqx
    have hx1 : x < 1 := by
      by_contra! h
      have := hmono h
      rw [h1] at this
      linarith [hp.2]
    have hx0 : 0 ≤ x := hqm.1.trans hqx.le
    have heq : f x = p := le_antisymm hx (hqp ▸ hmono hqx.le)
    exact (not_le_of_gt hqx) (hq.2 ⟨⟨hx0, hx1.le⟩, heq⟩)
  · intro hx
    rw [← hqp]
    exact hmono hx

/-- PIT for any probability measure whose continuous CDF has support in [0,1]. -/
theorem pit_fibre (μ : Measure ℝ) (f : ℝ → ℝ)
    (hcont : Continuous f) (hmono : Monotone f)
    (h0 : f 0 = 0) (h1 : f 1 = 1)
    (hcdf : ∀ q : ℝ, μ (Iic q) = ENNReal.ofReal (f q))
    {p : ℝ} (hp : p ∈ Ico (0 : ℝ) 1) :
    μ {q | f q ≤ p} = ENNReal.ofReal p := by
  obtain ⟨q, _, heq, hset⟩ := cdf_level_set hcont hmono h0 h1 hp
  rw [hset, hcdf, heq]

/-- Joint probability calibration via a regular conditional distribution.
The conclusion is stronger than unconditional coverage: for every measurable B,
Pr(T ∈ B, F(Q|T) ≤ p) = p Pr(T ∈ B).
The a.e. hypotheses reflect the correct meaning of a conditional law. -/
theorem conditional_pit (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (κ : Kernel ℝ ℝ) [IsMarkovKernel κ] (f : ℝ → ℝ → ℝ)
    (hm : Measurable (fun z : ℝ × ℝ => f z.1 z.2))
    (hf : ∀ᵐ t ∂ν, Continuous (f t) ∧ Monotone (f t) ∧ f t 0 = 0 ∧ f t 1 = 1 ∧
      ∀ q : ℝ, κ t (Iic q) = ENNReal.ofReal (f t q))
    {p : ℝ} (hp : p ∈ Ico (0 : ℝ) 1) (B : Set ℝ) (hB : MeasurableSet B) :
    (ν ⊗ₘ κ) {z : ℝ × ℝ | z.1 ∈ B ∧ f z.1 z.2 ≤ p} =
      ENNReal.ofReal p * ν B := by
  classical
  have hset : MeasurableSet {z : ℝ × ℝ | z.1 ∈ B ∧ f z.1 z.2 ≤ p} :=
    (measurable_fst hB).inter (measurableSet_le hm measurable_const)
  rw [Measure.compProd_apply hset]
  calc
    _ = ∫⁻ t, B.indicator (fun _ => ENNReal.ofReal p) t ∂ν := by
      apply lintegral_congr_ae
      filter_upwards [hf] with t ht
      by_cases h : t ∈ B
      · rw [indicator_of_mem h]
        have he : Prod.mk t ⁻¹' {z : ℝ × ℝ | z.1 ∈ B ∧ f z.1 z.2 ≤ p} =
            {q | f t q ≤ p} := by ext q; simp [h]
        rw [he]
        exact pit_fibre (κ t) (f t) ht.1 ht.2.1 ht.2.2.1 ht.2.2.2.1 ht.2.2.2.2 hp
      · rw [indicator_of_not_mem h]
        have he : Prod.mk t ⁻¹' {z : ℝ × ℝ | z.1 ∈ B ∧ f z.1 z.2 ≤ p} = ∅ := by
          ext q; simp [h]
        rw [he, measure_empty]
    _ = _ := by rw [lintegral_indicator hB, lintegral_const, Measure.restrict_apply_univ]

/-- On the original experiment, disintegrate the joint law of T and Q. -/
theorem exact_pit {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T Q : Ω → ℝ) (hT : Measurable T) (hQ : Measurable Q)
    (f : ℝ → ℝ → ℝ)
    (hm : Measurable (fun z : ℝ × ℝ => f z.1 z.2))
    (hf : ∀ᵐ t ∂μ.map T, Continuous (f t) ∧ Monotone (f t) ∧ f t 0 = 0 ∧ f t 1 = 1 ∧
      ∀ q : ℝ, condDistrib Q T μ t (Iic q) = ENNReal.ofReal (f t q))
    {p : ℝ} (hp : p ∈ Ico (0 : ℝ) 1) :
    μ {ω | f (T ω) (Q ω) ≤ p} = ENNReal.ofReal p := by
  let ν := μ.map T
  haveI : IsProbabilityMeasure ν := isProbabilityMeasure_map hT.aemeasurable
  have h := conditional_pit ν (condDistrib Q T μ) f hm hf hp univ MeasurableSet.univ
  rw [measure_univ, mul_one, compProd_map_condDistrib hQ.aemeasurable] at h
  have hs : MeasurableSet {z : ℝ × ℝ | z.1 ∈ (univ : Set ℝ) ∧ f z.1 z.2 ≤ p} :=
    (measurable_fst MeasurableSet.univ).inter (measurableSet_le hm measurable_const)
  rw [Measure.map_apply (hT.prodMk hQ) hs] at h
  simpa only [preimage_setOf_eq, mem_univ, true_and] using h

end GammaPrediction

namespace GammaPrediction

/-! Exponential tilt on pushforwards.  If a change of probability measure
depends on T alone, its pushforward under T inherits the same weight. -/
theorem pushforward_tilt {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (T : Ω → ℝ) (hT : Measurable T) (w : ℝ → ℝ≥0∞) (hw : Measurable w) :
    (μ.withDensity (w ∘ T)).map T = (μ.map T).withDensity w := by
  ext s hs
  rw [Measure.map_apply hT hs, withDensity_apply _ (hT hs), withDensity_apply _ hs]
  rw [← lintegral_indicator (hT hs), ← lintegral_indicator hs]
  rw [lintegral_map (hw.indicator hs) hT]
  congr 1

/-- The log-product tilt identity for the density ratio of symmetric Dirichlet laws. -/
theorem dirichlet_log_tilt (m α : ℝ) (logProd : ℝ) :
    (α - 1) * logProd =
      -m * (α - 1) * Real.log m - (α - 1) * (-m * Real.log m - logProd) := by
  ring

/-! Appendix A.1: strictly decreasing product density.
First, a reusable strict integration comparison. -/
theorem integral_strict_compare {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hle : f ≤ᵐ[μ] g) {A : Set Ω} (hA : μ A ≠ 0) (hlt : ∀ x ∈ A, f x < g x) :
    (∫ x, f x ∂μ) < ∫ x, g x ∂μ := by
  have hn : 0 ≤ᵐ[μ] (g - f) := hle.mono (fun x hx => sub_nonneg.mpr hx)
  have hs : μ (Function.support (g - f)) ≠ 0 := by
    intro h
    apply hA
    apply measure_mono_null _ h
    intro x hx
    exact ne_of_gt (sub_pos.mpr (hlt x hx))
  have hp := (integral_pos_iff_support_of_nonneg_ae hn (hg.sub hf)).2 (pos_iff_ne_zero.mpr hs)
  rw [integral_sub' hg hf] at hp
  linarith

/-- Kernel in the base case of the paper, after x = z + (1-z)u. -/
def betaPairKernel (a b z u : ℝ) : ℝ :=
  (z + (1 - z) * u) ^ (-b) * u ^ (b - 1) * (1 - u) ^ (a - 1)

theorem betaPairKernel_strictAnti {a b x y u : ℝ} (hb : 0 < b)
    (hx : x ∈ Ioo (0 : ℝ) 1) (_hy : y ∈ Ioo (0 : ℝ) 1) (hxy : x < y)
    (hu : u ∈ Ioo (0 : ℝ) 1) :
    betaPairKernel a b y u < betaPairKernel a b x u := by
  have hpos : 0 < x + (1 - x) * u := add_pos_of_pos_of_nonneg hx.1
    (mul_nonneg (sub_nonneg.mpr hx.2.le) hu.1.le)
  have hlt : x + (1 - x) * u < y + (1 - y) * u := by
    nlinarith [mul_pos (sub_pos.mpr hxy) (sub_pos.mpr hu.2)]
  have hp := Real.rpow_lt_rpow_of_exponent_neg hpos hlt (neg_neg_of_pos hb)
  unfold betaPairKernel
  exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hp (Real.rpow_pos_of_pos hu.1 _))
    (Real.rpow_pos_of_pos (sub_pos.mpr hu.2) _)

def betaPairDensity (a b z : ℝ) : ℝ :=
  a * b * ∫ u in Ioo (0 : ℝ) 1, betaPairKernel a b z u

/-- Base case of the density monotonicity lemma, given integrability of the
Euler-type integral. The paper uses a=1/3, b=2/3, a+b=1. -/
theorem betaPairDensity_strictAnti {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hint : ∀ z ∈ Ioo (0 : ℝ) 1, IntegrableOn (betaPairKernel a b z) (Ioo 0 1)) :
    StrictAntiOn (betaPairDensity a b) (Ioo 0 1) := by
  intro x hx y hy hxy
  unfold betaPairDensity
  apply mul_lt_mul_of_pos_left _ (mul_pos ha hb)
  apply integral_strict_compare (volume.restrict (Ioo (0 : ℝ) 1)) (hint y hy) (hint x hx)
    (A := Ioo 0 1)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    exact (betaPairKernel_strictAnti (a := a) hb hx hy hxy hu).le
  · rw [Measure.restrict_apply measurableSet_Ioo, inter_self, Real.volume_Ioo]
    norm_num
  · intro u hu
    exact betaPairKernel_strictAnti hb hx hy hxy hu

/-- Scaled density of WZ given W=w. The value at the boundary w=z can
be chosen arbitrarily when the mixing law has no atoms. We use zero. -/
def scaledKernel (f : ℝ → ℝ) (z w : ℝ) : ℝ :=
  if z < w ∧ w ≤ 1 then w⁻¹ * f (z / w) else 0

def productDensity (μ : Measure ℝ) (f : ℝ → ℝ) (z : ℝ) : ℝ :=
  ∫ w, scaledKernel f z w ∂μ

theorem scaledKernel_antitone {f : ℝ → ℝ}
    (hn : ∀ z ∈ Ioo (0 : ℝ) 1, 0 ≤ f z)
    (hf : StrictAntiOn f (Ioo 0 1))
    {x y w : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1)
    (hxy : x < y) : scaledKernel f y w ≤ scaledKernel f x w := by
  unfold scaledKernel
  split_ifs with h1 h2 h2
  · have hw : 0 < w := hy.1.trans h1.1
    have hxd : x / w ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hx.1 hw, (div_lt_one hw).2 h2.1⟩
    have hyd : y / w ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hy.1 hw, (div_lt_one hw).2 h1.1⟩
    exact mul_le_mul_of_nonneg_left (hf.antitoneOn hxd hyd (div_le_div_of_nonneg_right hxy.le hw.le))
      (inv_nonneg.mpr hw.le)
  · exact False.elim (h2 ⟨hxy.trans h1.1, h1.2⟩)
  · have hw : 0 < w := hx.1.trans h2.1
    exact mul_nonneg (inv_nonneg.mpr hw.le)
      (hn _ ⟨div_pos hx.1 hw, (div_lt_one hw).2 h2.1⟩)
  · exact le_rfl

theorem scaledKernel_strictAnti {f : ℝ → ℝ} (hf : StrictAntiOn f (Ioo 0 1))
    {x y w : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1)
    (hxy : x < y) (hw : w ∈ Ioo y 1) :
    scaledKernel f y w < scaledKernel f x w := by
  have hw0 : 0 < w := hy.1.trans hw.1
  have hxd : x / w ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hx.1 hw0, (div_lt_one hw0).2 (hxy.trans hw.1)⟩
  have hyd : y / w ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hy.1 hw0, (div_lt_one hw0).2 hw.1⟩
  unfold scaledKernel
  rw [if_pos ⟨hw.1, hw.2.le⟩, if_pos ⟨hxy.trans hw.1, hw.2.le⟩]
  exact mul_lt_mul_of_pos_left (hf hxd hyd (div_lt_div_of_pos_right hxy hw0)) (inv_pos.mpr hw0)

/-- Induction step: strict decrease is preserved by multiplication with
an independent factor in (0,1) whose mixing law charges every upper subinterval. -/
theorem productDensity_strictAnti (μ : Measure ℝ) {f : ℝ → ℝ}
    (hn : ∀ z ∈ Ioo (0 : ℝ) 1, 0 ≤ f z)
    (hf : StrictAntiOn f (Ioo 0 1))
    (hμ : ∀ y ∈ Ioo (0 : ℝ) 1, μ (Ioo y 1) ≠ 0)
    (hint : ∀ z ∈ Ioo (0 : ℝ) 1, Integrable (scaledKernel f z) μ) :
    StrictAntiOn (productDensity μ f) (Ioo 0 1) := by
  intro x hx y hy hxy
  exact integral_strict_compare μ (hint y hy) (hint x hx)
    (ae_of_all _ (fun _ => scaledKernel_antitone hn hf hx hy hxy))
    (hμ y hy) (fun _ hw => scaledKernel_strictAnti hf hx hy hxy hw)

theorem tilted_strictMono {f : ℝ → ℝ} (hf : StrictAntiOn f (Ioo 0 1)) :
    StrictMonoOn (fun t => f (Real.exp (-t))) (Ioi 0) := by
  intro x hx y hy hxy
  have hx' : Real.exp (-x) ∈ Ioo (0 : ℝ) 1 :=
    ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_neg_of_pos hx)⟩
  have hy' : Real.exp (-y) ∈ Ioo (0 : ℝ) 1 :=
    ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_neg_of_pos hy)⟩
  exact hf hy' hx' (Real.exp_lt_exp.mpr (neg_lt_neg hxy))

/-- The complete order-theoretic argument in Appendix A, given its branch
change-of-variable formulae and the analytic facts about the tilted density. -/
theorem monotone_inversion_from_branches {n s C : ℝ} (hn : 0 < n) (hs : 0 < s) (hC : 0 < C)
    (w D dm dp g : ℝ → ℝ)
    (hw : ∀ r ∈ Ioo (0 : ℝ) s, 0 ≤ w (s - r))
    (hD : StrictMonoOn D (Ioi 0)) (hDpos : ∀ t > 0, 0 < D t)
    (hδ : ∀ δ ∈ ({dm, dp} : Set (ℝ → ℝ)), MonotoneOn δ (Ioi 0) ∧
      (∀ r > 0, 0 < δ r) ∧
      (∀ a ≥ 0, IntegrableOn (fun r => w (s - r) / δ (a + r)) (Ioo 0 s)) ∧
      (∀ a ≥ 0, 0 < branchNumerator s w δ a))
    (hl : ∀ q ∈ Ioc 0 (centre n), g q =
      C * branchNumerator s w dm (J n q) / D (s + J n q))
    (hr : ∀ q ∈ Ico (centre n) 1, 1 - g q =
      C * branchNumerator s w dp (J n q) / D (s + J n q)) :
    StrictMonoOn g (Ioo 0 1) := by
  have hratio (δ : ℝ → ℝ) (hδmem : δ ∈ ({dm, dp} : Set (ℝ → ℝ))) :
      StrictAntiOn (fun a => C * branchNumerator s w δ a / D (s + a)) (Ici 0) := by
    obtain ⟨hm, hp, hi, hnp⟩ := hδ δ hδmem
    apply ratio_strictAnti
    · intro a ha b hb hab
      exact mul_le_mul_of_nonneg_left (numerator_antitone hw hm hp hi ha hb hab) hC.le
    · intro a ha b hb hab
      exact hD (add_pos_of_pos_of_nonneg hs ha) (add_pos_of_pos_of_nonneg hs hb) (by linarith)
    · intro a ha; exact mul_pos hC (hnp a ha)
    · intro a ha; exact hDpos _ (add_pos_of_pos_of_nonneg hs ha)
  exact branch_inversion hn (hratio dm (by simp)) (hratio dp (by simp)) hl hr

end GammaPrediction

namespace GammaPrediction
open ProbabilityTheory
open scoped ProbabilityTheory

/-! Identification of a uniform law from its CDF on [0,1).
This supplies exact two-sided and one-sided coverage, including closed tails. -/
theorem law_uniform_of_cdf {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (U : Ω → ℝ) (hU : Measurable U)
    (hcdf : ∀ p ∈ Ico (0 : ℝ) 1, μ {ω | U ω ≤ p} = ENNReal.ofReal p) :
    μ.map U = volume.restrict (Icc (0 : ℝ) 1) := by
  haveI : IsProbabilityMeasure (μ.map U) := isProbabilityMeasure_map hU.aemeasurable
  apply Measure.ext_of_Iic
  intro p
  rw [Measure.map_apply hU measurableSet_Iic, Measure.restrict_apply measurableSet_Iic]
  change μ {ω | U ω ≤ p} = volume (Iic p ∩ Icc 0 1)
  by_cases hp : p < 0
  · have hzero : μ {ω | U ω ≤ p} = 0 := by
      apply measure_mono_null (t := {ω | U ω ≤ 0}) (fun ω h => le_trans h hp.le)
      simpa using hcdf 0 (by norm_num)
    have hset : Iic p ∩ Icc (0 : ℝ) 1 = ∅ := by
      ext x
      simp only [mem_inter_iff, mem_Iic, mem_Icc, mem_empty_iff_false, iff_false]
      rintro ⟨hx, hx0, _⟩
      linarith
    rw [hzero, hset, measure_empty]
  · have hp0 : 0 ≤ p := le_of_not_gt hp
    by_cases hp1 : p < 1
    · have hset : Iic p ∩ Icc (0 : ℝ) 1 = Icc 0 p := by
        ext x; constructor
        · rintro ⟨hxp, hx0, _⟩
          exact ⟨hx0, hxp⟩
        · rintro ⟨hx0, hxp⟩
          exact ⟨hxp, hx0, hxp.trans hp1.le⟩
      rw [hcdf p ⟨hp0, hp1⟩, hset, Real.volume_Icc, sub_zero]
    · have hp1' : 1 ≤ p := le_of_not_gt hp1
      have hset : Iic p ∩ Icc (0 : ℝ) 1 = Icc 0 1 :=
        inter_eq_right.mpr (fun x hx => hx.2.trans hp1')
      rw [hset, Real.volume_Icc]
      norm_num
      apply le_antisymm (measure_mono (subset_univ _)|>.trans_eq (measure_univ (μ := μ)))
      have hfin : μ {ω | U ω ≤ p} ≠ ∞ := measure_ne_top _ _
      apply (ENNReal.toReal_le_toReal ENNReal.one_ne_top hfin).1
      rw [ENNReal.toReal_one]
      apply le_of_forall_lt_imp_le_of_dense
      intro c hc
      by_cases hc0 : c < 0
      · exact hc0.le.trans ENNReal.toReal_nonneg
      · have hc0' := le_of_not_gt hc0
        have hle : ENNReal.ofReal c ≤ μ {ω | U ω ≤ p} := by
          rw [← hcdf c ⟨hc0', hc⟩]
          exact measure_mono (fun ω h => le_trans h (hc.le.trans hp1'))
        simpa [ENNReal.toReal_ofReal hc0'] using
          (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hfin).2 hle

theorem coverage_of_uniform {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (U : Ω → ℝ) (hU : Measurable U)
    (hu : μ.map U = volume.restrict (Icc (0 : ℝ) 1))
    {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (_hab : a ≤ b) :
    μ {ω | a ≤ U ω ∧ U ω ≤ b} = ENNReal.ofReal (b - a) := by
  have h : (μ.map U) (Icc a b) = (volume.restrict (Icc (0 : ℝ) 1)) (Icc a b) :=
    congrArg (fun m : Measure ℝ => m (Icc a b)) hu
  rw [Measure.map_apply hU measurableSet_Icc, Measure.restrict_apply measurableSet_Icc,
    inter_eq_left.mpr (Icc_subset_Icc ha hb), Real.volume_Icc] at h
  exact h

/-! Concrete sampling experiment: iid Gamma, with both parameters free.
The final coordinate of x is the future observation. -/
def gammaExperiment (n : ℕ) (α θ : ℝ) : Measure (Fin (n + 1) → ℝ) :=
  Measure.pi (fun _ => gammaMeasure α (1 / θ))

theorem gammaExperiment_prob (n : ℕ) {α θ : ℝ} (hα : 0 < α) (hθ : 0 < θ) :
    IsProbabilityMeasure (gammaExperiment n α θ) := by
  haveI : ∀ i : Fin (n + 1), IsProbabilityMeasure (gammaMeasure α (1 / θ)) :=
    fun _ => isProbabilityMeasureGamma hα (by positivity)
  unfold gammaExperiment
  infer_instance

def obsTotal {n : ℕ} (x : Fin (n + 1) → ℝ) : ℝ := ∑ i : Fin n, x i.castSucc
def obsLogSum {n : ℕ} (x : Fin (n + 1) → ℝ) : ℝ := ∑ i : Fin n, Real.log (x i.castSucc)
def obsDispersion {n : ℕ} (x : Fin (n + 1) → ℝ) : ℝ :=
  dispersion n (obsTotal x) (obsLogSum x)
def future {n : ℕ} (x : Fin (n + 1) → ℝ) : ℝ := x (Fin.last n)
def futureShare {n : ℕ} (x : Fin (n + 1) → ℝ) : ℝ := share (obsTotal x) (future x)
def augStatistic {n : ℕ} (x : Fin (n + 1) → ℝ) : ℝ :=
  (n + 1 : ℝ) * dispersion (n + 1) (obsTotal x + future x) (obsLogSum x + Real.log (future x))

theorem sample_aug_identity {n : ℕ} {x : Fin (n + 1) → ℝ}
    (hn : 0 < n) (hs : 0 < obsTotal x) (hy : 0 < future x) :
    augStatistic x = (n : ℝ) * obsDispersion x + J n (futureShare x) :=
  augmentation (by exact_mod_cast hn) hs hy

theorem measurable_obsTotal {n : ℕ} : Measurable (@obsTotal n) := by
  unfold obsTotal
  fun_prop

theorem measurable_obsLogSum {n : ℕ} : Measurable (@obsLogSum n) := by
  unfold obsLogSum
  fun_prop

theorem measurable_future {n : ℕ} : Measurable (@future n) := by
  unfold future
  fun_prop

theorem measurable_futureShare {n : ℕ} : Measurable (@futureShare n) := by
  unfold futureShare share
  exact measurable_future.div (measurable_obsTotal.add measurable_future)

theorem measurable_augStatistic {n : ℕ} : Measurable (@augStatistic n) := by
  unfold augStatistic dispersion
  have hS := @measurable_obsTotal n
  have hL := @measurable_obsLogSum n
  have hY := @measurable_future n
  fun_prop

def extendedG (n d : ℝ) (ell : ℝ → ℝ) (q : ℝ) : ℝ :=
  if q ≤ 0 then 0 else if 1 ≤ q then 1 else G n d ell q

theorem extendedG_eq {n d q : ℝ} (ell : ℝ → ℝ) (hq : q ∈ Ioo (0 : ℝ) 1) :
    extendedG n d ell q = G n d ell q := by
  simp [extendedG, not_le.mpr hq.1, not_le.mpr hq.2]

def qQuantile (g : ℝ → ℝ) (p : ℝ) : ℝ := by
  classical
  exact if h : ∃ q ∈ Ioo (0 : ℝ) 1, g q = p then Classical.choose h else 1 / 2

theorem qQuantile_spec {g : ℝ → ℝ} {p : ℝ}
    (h : ∃ q ∈ Ioo (0 : ℝ) 1, g q = p) :
    qQuantile g p ∈ Ioo (0 : ℝ) 1 ∧ g (qQuantile g p) = p := by
  classical
  unfold qQuantile
  rw [dif_pos h]
  exact Classical.choose_spec h

def predictionShare (n d : ℝ) (ell : ℝ → ℝ) (p : ℝ) : ℝ :=
  qQuantile (extendedG n d ell) p

def upperPrediction {n : ℕ} (ell : ℝ → ℝ) (p : ℝ) (x : Fin (n + 1) → ℝ) : ℝ :=
  (obsTotal x / n) * multiplier n (predictionShare n (obsDispersion x) ell p)

/-- Abstract upper-interval theorem on the actual iid Gamma sample space.

The two families of hypotheses are the still-to-be-instantiated distributional
and analytic bridge lemmas. They do NOT assume uniformity or coverage.
hcdf identifies the regular conditional distribution with the normalized
shape kernel; hInv and hCont are the analytic inversion results. -/
theorem gamma_exact_upper_from_bridges {n : ℕ} (hn : 2 ≤ n) {α θ : ℝ}
    (hα : 0 < α) (hθ : 0 < θ) (ell : ℝ → ℝ) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1)
    (hm : Measurable (fun z : ℝ × ℝ => F n ell z.2 z.1))
    (hreg : ∀ᵐ t ∂(gammaExperiment n α θ).map augStatistic,
      Continuous (fun q => F n ell q t) ∧ Monotone (fun q => F n ell q t) ∧
        F n ell 0 t = 0 ∧ F n ell 1 t = 1)
    (hcdf : letI := gammaExperiment_prob n hα hθ
      ∀ᵐ t ∂(gammaExperiment n α θ).map augStatistic, ∀ q : ℝ,
        condDistrib futureShare augStatistic (gammaExperiment n α θ) t (Iic q) =
          ENNReal.ofReal (normalize (shapeKernel n α ell t) q))
    (hData : ∀ᵐ x ∂gammaExperiment n α θ,
      0 < obsTotal x ∧ 0 < future x ∧ 0 < obsDispersion x)
    (hInv : ∀ d > 0, StrictMonoOn (G n d ell) (Ioo 0 1))
    (hCont : ∀ d > 0, ContinuousOn (extendedG n d ell) (Icc 0 1)) :
    gammaExperiment n α θ {x | future x ≤ upperPrediction ell p x} = ENNReal.ofReal p := by
  let μ := gammaExperiment n α θ
  letI : IsProbabilityMeasure μ := gammaExperiment_prob n hα hθ
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hc : ∀ᵐ t ∂μ.map augStatistic,
      Continuous (fun q => F n ell q t) ∧ Monotone (fun q => F n ell q t) ∧
      F n ell 0 t = 0 ∧ F n ell 1 t = 1 ∧
      ∀ q : ℝ, condDistrib futureShare augStatistic μ t (Iic q) = ENNReal.ofReal (F n ell q t) := by
    filter_upwards [hreg, hcdf] with t ht ht'
    refine ⟨ht.1, ht.2.1, ht.2.2.1, ht.2.2.2, ?_⟩
    intro q
    rw [ht' q, conditional_cdf_parameter_free]
    rfl
  have hpit := exact_pit μ augStatistic futureShare measurable_augStatistic measurable_futureShare
    (fun t q => F n ell q t) hm hc (show p ∈ Ico (0 : ℝ) 1 from ⟨hp.1.le, hp.2⟩)
  calc
    _ = μ {x | F n ell (futureShare x) (augStatistic x) ≤ p} := by
      apply measure_congr
      filter_upwards [hData] with x hx
      have hmono : StrictMonoOn (extendedG n (obsDispersion x) ell) (Ioo 0 1) := by
        intro a ha b hb hab
        rw [extendedG_eq ell ha, extendedG_eq ell hb]
        exact hInv _ hx.2.2 ha hb hab
      have hroot := exists_unique_quantile hmono (hCont _ hx.2.2)
        (by simp [extendedG]) (by simp [extendedG]) hp
      have hspec := qQuantile_spec hroot.exists
      apply propext
      change future x ≤ upperPrediction ell p x ↔ F n ell (futureShare x) (augStatistic x) ≤ p
      rw [sample_aug_identity (show 0 < n by omega) hx.1 hx.2.1]
      change _ ↔ G n (obsDispersion x) ell (futureShare x) ≤ p
      unfold upperPrediction predictionShare
      rw [multiplier_formula hn0]
      unfold futureShare
      rw [← extendedG_eq ell (share_mem hx.1 hx.2.1)]
      exact (quantile_upper_event hmono hx.1 hx.2.1 hspec.1 hspec.2).symm
    _ = _ := hpit

end GammaPrediction

namespace GammaPrediction
open ProbabilityTheory

theorem gamma_noAtoms (α θ : ℝ) : NoAtoms (gammaMeasure α (1 / θ)) := by
  constructor
  intro x
  exact withDensity_absolutelyContinuous _ _ (measure_singleton x)

theorem gamma_positive_ae (α θ : ℝ) : ∀ᵐ x ∂gammaMeasure α (1 / θ), 0 < x := by
  unfold gammaMeasure gammaPDF
  rw [ae_withDensity_iff ((measurable_gammaPDFReal α (1 / θ)).ennreal_ofReal)]
  filter_upwards [(Set.countable_singleton (0 : ℝ)).ae_not_mem (volume : Measure ℝ)] with x hx h
  by_contra! hneg
  have hx0 : x ≠ 0 := hx
  exact h (gammaPDF_of_neg (lt_of_le_of_ne hneg hx0))

theorem sample_positive_ae {n : ℕ} {α θ : ℝ} (hα : 0 < α) (hθ : 0 < θ) :
    ∀ᵐ x ∂gammaExperiment n α θ, ∀ i, 0 < x i := by
  haveI : ∀ i : Fin (n + 1), IsProbabilityMeasure (gammaMeasure α (1 / θ)) :=
    fun _ => isProbabilityMeasureGamma hα (by positivity)
  unfold gammaExperiment
  apply ae_all_iff.2
  intro i
  exact Measure.tendsto_eval_ae_ae (μ := fun _ : Fin (n + 1) => gammaMeasure α (1 / θ))
    (i := i) (gamma_positive_ae α θ)

/-- Jensen's strict inequality for the observed dispersion on any positive,
nonconstant sample. -/
theorem dispersion_pos_of_nonconstant {n : ℕ} (hn : 0 < n) (x : Fin (n + 1) → ℝ)
    (hx : ∀ i : Fin n, 0 < x i.castSucc)
    (hnc : ∃ i j : Fin n, x i.castSucc ≠ x j.castSucc) :
    0 < obsDispersion x := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hw : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 < (1 : ℝ) / n := by
    intro i hi; positivity
  have hsum : ∑ i : Fin n, (1 : ℝ) / n = 1 := by
    simp [ne_of_gt hnR]
  have hmem : ∀ i ∈ (Finset.univ : Finset (Fin n)), x i.castSucc ∈ Ioi (0 : ℝ) :=
    fun i _ => hx i
  obtain ⟨i, j, hij⟩ := hnc
  have h := strictConcaveOn_log_Ioi.lt_map_sum (t := Finset.univ) (w := fun _ => (1 : ℝ) / n)
    (p := fun i : Fin n => x i.castSucc) hw hsum hmem
    ⟨i, Finset.mem_univ _, j, Finset.mem_univ _, hij⟩
  simp only [smul_eq_mul, ← Finset.mul_sum, one_div, inv_mul_eq_div] at h
  simp_rw [← Finset.sum_div] at h
  unfold obsDispersion dispersion obsTotal obsLogSum
  linarith

end GammaPrediction

namespace GammaPrediction
open ProbabilityTheory

theorem gamma_two_coordinates_ae {n : ℕ} {α θ : ℝ} (hα : 0 < α) (hθ : 0 < θ)
    (i : Fin (n + 1)) (j : Fin n) :
    ∀ᵐ x ∂gammaExperiment n α θ, x (i.succAbove j) ≠ x i := by
  let μ := gammaMeasure α (1 / θ)
  haveI : IsProbabilityMeasure μ := isProbabilityMeasureGamma hα (by positivity)
  haveI : NoAtoms μ := gamma_noAtoms α θ
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
  have he := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) i
  have hm : MeasurableSet {z : ℝ × (Fin n → ℝ) | z.2 j ≠ z.1} :=
    by
      have h1 : Measurable (fun z : ℝ × (Fin n → ℝ) => z.2 j) :=
        (measurable_pi_apply j).comp measurable_snd
      have h2 : Measurable (fun z : ℝ × (Fin n → ℝ) => z.1) := measurable_fst
      exact (measurableSet_eq_fun h1 h2).compl
  have h : ∀ᵐ z ∂μ.prod (Measure.pi (fun _ : Fin n => μ)), z.2 j ≠ z.1 := by
    apply (Measure.ae_prod_iff_ae_ae hm).2
    exact ae_of_all _ (fun a => Measure.ae_eval_ne (fun _ : Fin n => μ) j a)
  have h' : ∀ᵐ z ∂(gammaExperiment n α θ).map e, z.2 j ≠ z.1 := by
    change ∀ᵐ z ∂(Measure.pi (fun _ : Fin (n + 1) => μ)).map e, z.2 j ≠ z.1
    rw [show (Measure.pi (fun _ : Fin (n + 1) => μ)).map e =
      μ.prod (Measure.pi (fun _ : Fin n => μ)) from he.map_eq]
    exact h
  exact (ae_map_iff e.measurable.aemeasurable hm).1 h'

theorem gamma_data_regular {n : ℕ} (hn : 2 ≤ n) {α θ : ℝ} (hα : 0 < α) (hθ : 0 < θ) :
    ∀ᵐ x ∂gammaExperiment n α θ,
      0 < obsTotal x ∧ 0 < future x ∧ 0 < obsDispersion x := by
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hidx : (i.castSucc).succAbove i = j.castSucc := by
    apply Fin.ext
    simp [i, j, Fin.succAbove]
  filter_upwards [sample_positive_ae (n := n) hα hθ,
    gamma_two_coordinates_ae hα hθ i.castSucc i] with x hx hne
  refine ⟨?_, hx _, ?_⟩
  · unfold obsTotal
    exact Finset.sum_pos (fun i _ => hx _) ⟨i, Finset.mem_univ _⟩
  · exact dispersion_pos_of_nonconstant (by omega) x (fun i => hx _)
      ⟨j, i, by rwa [hidx] at hne⟩

end GammaPrediction

namespace GammaPrediction
open ProbabilityTheory

def tilted (ell : ℝ → ℝ) (t : ℝ) : ℝ := Real.exp t * ell t

def branchConstant (n : ℝ) : ℝ := (n / (n + 1)) ^ (n + 1)

theorem branchConstant_pos {n : ℝ} (hn : 0 < n) :
    0 < branchConstant n := Real.rpow_pos_of_pos (div_pos hn (by linarith)) _

/-- Missing integration/change-of-variable results in Section 4 / Appendix A.
The hypotheses are expressed using the actual tilted reference densities.
They are local properties of integrals and branch coordinates, not assertions
of predictive monotonicity. -/
structure BranchCertificate (n d : ℝ) (ell ellAug : ℝ → ℝ) where
  dm : ℝ → ℝ
  dp : ℝ → ℝ
  nonnegative : ∀ r ∈ Ioo (0 : ℝ) (n*d), 0 ≤ tilted ell (n*d-r)
  denominator_strict : StrictMonoOn (tilted ellAug) (Ioi 0)
  denominator_pos : ∀ t > 0, 0 < tilted ellAug t
  delta_properties : ∀ δ ∈ ({dm, dp} : Set (ℝ → ℝ)), MonotoneOn δ (Ioi 0) ∧
    (∀ r > 0, 0 < δ r) ∧
    (∀ a ≥ 0, IntegrableOn (fun r => tilted ell (n*d-r) / δ (a+r)) (Ioo 0 (n*d))) ∧
    (∀ a ≥ 0, 0 < branchNumerator (n*d) (tilted ell) δ a)
  lower_formula : ∀ q ∈ Ioc 0 (centre n), G n d ell q =
    branchConstant n * branchNumerator (n*d) (tilted ell) dm (J n q) /
      tilted ellAug (n*d + J n q)
  upper_formula : ∀ q ∈ Ico (centre n) 1, 1 - G n d ell q =
    branchConstant n * branchNumerator (n*d) (tilted ell) dp (J n q) /
      tilted ellAug (n*d + J n q)

/-- Appendix A's conclusion instantiated with the manuscript's actual
functions and constants. -/
theorem gamma_monotone_from_certificate {n d : ℝ} (hn : 0 < n) (hd : 0 < d)
    {ell ellAug : ℝ → ℝ} (B : BranchCertificate n d ell ellAug) :
    StrictMonoOn (G n d ell) (Ioo 0 1) :=
  monotone_inversion_from_branches hn (mul_pos hn hd) (branchConstant_pos hn)
    (tilted ell) (tilted ellAug) B.dm B.dp (G n d ell) B.nonnegative
    B.denominator_strict B.denominator_pos B.delta_properties B.lower_formula B.upper_formula

/-- Unique finite upper prediction limit with exact frequentist coverage
for the actual iid Gamma model, conditional on the remaining analytical
bridges identified in the paper. Neither coverage nor monotonicity is assumed. -/
theorem gamma_exact_upper {n : ℕ} (hn : 2 ≤ n) {α θ : ℝ}
    (hα : 0 < α) (hθ : 0 < θ) (ell ellAug : ℝ → ℝ) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1)
    (hm : Measurable (fun z : ℝ × ℝ => F n ell z.2 z.1))
    (hreg : ∀ᵐ t ∂(gammaExperiment n α θ).map augStatistic,
      Continuous (fun q => F n ell q t) ∧ Monotone (fun q => F n ell q t) ∧
        F n ell 0 t = 0 ∧ F n ell 1 t = 1)
    (hcdf : letI := gammaExperiment_prob n hα hθ
      ∀ᵐ t ∂(gammaExperiment n α θ).map augStatistic, ∀ q : ℝ,
        condDistrib futureShare augStatistic (gammaExperiment n α θ) t (Iic q) =
          ENNReal.ofReal (normalize (shapeKernel n α ell t) q))
    (hBranches : ∀ d > 0, BranchCertificate n d ell ellAug)
    (hCont : ∀ d > 0, ContinuousOn (extendedG n d ell) (Icc 0 1)) :
    gammaExperiment n α θ {x | future x ≤ upperPrediction ell p x} = ENNReal.ofReal p :=
  gamma_exact_upper_from_bridges hn hα hθ ell hp hm hreg hcdf (gamma_data_regular hn hα hθ)
    (fun d hd => gamma_monotone_from_certificate (by exact_mod_cast (show 0 < n by omega)) hd
      (hBranches d hd)) hCont

-- Axiom audits. These should mention only Lean's standard foundations.
#print axioms augmentation
#print axioms conditional_cdf_parameter_free
#print axioms conditional_pit
#print axioms law_uniform_of_cdf
#print axioms betaPairDensity_strictAnti
#print axioms productDensity_strictAnti
#print axioms gamma_data_regular
#print axioms gamma_monotone_from_certificate
#print axioms gamma_exact_upper

end GammaPrediction

namespace GammaPrediction

/-- Strict positivity of either branch integral follows without differentiating
a singular integrand. -/
theorem branchNumerator_pos {s a : ℝ} (hs : 0 < s) (ha : 0 ≤ a)
    {w δ : ℝ → ℝ} (hw : ∀ t > 0, 0 < w t) (hδ : ∀ t > 0, 0 < δ t)
    (hi : IntegrableOn (fun r => w (s-r) / δ (a+r)) (Ioo 0 s)) :
    0 < branchNumerator s w δ a := by
  have hp (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) s) :
      0 < w (s-r) / δ (a+r) :=
    div_pos (hw _ (sub_pos.mpr hr.2)) (hδ _ (add_pos_of_nonneg_of_pos ha hr.1))
  have he : volume.restrict (Ioo (0 : ℝ) s) (Ioo 0 s) ≠ 0 := by
    rw [Measure.restrict_apply measurableSet_Ioo, inter_self, Real.volume_Ioo, sub_zero]
    exact ENNReal.ofReal_ne_zero_iff.mpr hs
  have hle : (fun _ : ℝ => (0 : ℝ)) ≤ᵐ[volume.restrict (Ioo (0 : ℝ) s)]
      (fun r => w (s-r) / δ (a+r)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact (hp r hr).le
  simpa [branchNumerator] using integral_strict_compare (volume.restrict (Ioo (0 : ℝ) s))
    (f := fun _ => (0 : ℝ)) (g := fun r => w (s-r) / δ (a+r))
    (integrable_zero _ _ _) hi hle (A := Ioo 0 s) he hp

/-- Monotonicity of the lower distance from the centre for any inverse branch. -/
theorem lower_delta_strictMono {n : ℝ} (hn : 0 < n) (qminus : ℝ → ℝ)
    (hq : ∀ a > 0, qminus a ∈ Ioo 0 (centre n) ∧ J n (qminus a) = a) :
    StrictMonoOn (fun a => 1 - (n+1)*qminus a) (Ioi 0) := by
  intro a ha b hb hab
  obtain ⟨hma, hea⟩ := hq a ha
  obtain ⟨hmb, heb⟩ := hq b hb
  have hqba : qminus b < qminus a := by
    by_contra! h
    have := (J_strictAnti_left hn).antitoneOn ⟨hma.1, hma.2.le⟩ ⟨hmb.1, hmb.2.le⟩ h
    rw [hea, heb] at this
    linarith
  change 1 - (n+1)*qminus a < 1 - (n+1)*qminus b
  nlinarith [mul_pos (show 0 < n+1 by linarith) (sub_pos.mpr hqba)]

/-- Monotonicity of the upper distance from the centre for any inverse branch. -/
theorem upper_delta_strictMono {n : ℝ} (hn : 0 < n) (qplus : ℝ → ℝ)
    (hq : ∀ a > 0, qplus a ∈ Ioo (centre n) 1 ∧ J n (qplus a) = a) :
    StrictMonoOn (fun a => (n+1)*qplus a - 1) (Ioi 0) := by
  intro a ha b hb hab
  obtain ⟨hma, hea⟩ := hq a ha
  obtain ⟨hmb, heb⟩ := hq b hb
  have hqab : qplus a < qplus b := by
    by_contra! h
    have := (J_strictMono_right hn).monotoneOn ⟨hmb.1.le, hmb.2⟩ ⟨hma.1.le, hma.2⟩ h
    rw [hea, heb] at this
    linarith
  change (n+1)*qplus a - 1 < (n+1)*qplus b - 1
  nlinarith [mul_pos (show 0 < n+1 by linarith) (sub_pos.mpr hqab)]

/-- Endpoint limit of either branch probability once the tilted density
denominator diverges. No explicit residue expansion is needed for this step. -/
theorem branch_ratio_limit {N D : ℝ → ℝ}
    (hN : AntitoneOn N (Ici 0)) (hn : ∀ a ≥ 0, 0 ≤ N a)
    (hD : Tendsto D atTop atTop) :
    Tendsto (fun a => N a / D a) atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.2
  intro ε hε
  obtain ⟨A, hA⟩ := tendsto_atTop_atTop.1 hD (N 0 / ε + 1)
  refine ⟨max A 0, ?_⟩
  intro a ha
  have ha0 : 0 ≤ a := (le_max_right A 0).trans ha
  have hDa := hA a ((le_max_left A 0).trans ha)
  have hDpos : 0 < D a := by
    have := div_nonneg (hn 0 le_rfl) hε.le
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (hn a ha0) hDpos.le)]
  apply (div_lt_iff₀ hDpos).2
  have hNa := hN (show (0 : ℝ) ∈ Ici 0 by simp) ha0 ha0
  have hN0 : N 0 / ε < D a := by linarith
  have := (div_lt_iff₀ hε).1 hN0
  linarith [mul_comm (D a) ε]

#print axioms branchNumerator_pos
#print axioms branch_ratio_limit

end GammaPrediction

open Set MeasureTheory Filter
open scoped Topology Interval

noncomputable section
namespace GammaPrediction

/-- The two inverse branches give a uniform lower bound without asymptotics. -/
theorem tilted_branch_lower {n dm dp : ℝ} (hn : 0 < n)
    (hm : 0 < dm) (hmp : dm ≤ 1) (hp : 0 < dp) (hpp : dp ≤ n) :
    (n / (n + 1)) ^ n ≤
      (n / (n + 1)) ^ (n + 1) * (1 / dm + 1 / dp) := by
  have hb : 0 < n / (n + 1) := by positivity
  have h1 : (1 : ℝ) ≤ 1 / dm := (le_div_iff₀ hm).2 (by simpa using hmp)
  have h2 : 1 / n ≤ 1 / dp :=
    (div_le_div_iff₀ hn hp).2 (by simpa using hpp)
  have he : n / (n + 1) * (1 + 1 / n) = 1 := by
    have hnp : n + 1 ≠ 0 := by positivity
    field_simp [hn.ne', hnp]
  rw [Real.rpow_add hb, Real.rpow_one, mul_assoc]
  calc
    _ = (n / (n + 1)) ^ n * (n / (n + 1) * (1 + 1 / n)) := by rw [he, mul_one]
    _ ≤ _ := by gcongr

/-- A lower bound for one step of positive-half-line convolution. -/
theorem convolution_poly_lower {f g : ℝ → ℝ} {a b t : ℝ} (k : ℕ)
    (ht : 0 < t) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : ∀ u > 0, a * u ^ k ≤ f u) (hg : ∀ u > 0, b ≤ g u)
    (hint : IntervalIntegrable (fun u => f u * g (t - u)) volume 0 t) :
    a * b * t ^ (k + 1) / (k + 1 : ℝ) ≤ ∫ u in (0 : ℝ)..t, f u * g (t - u) := by
  have hc : Continuous (fun u : ℝ => (a * b) * u ^ k) :=
    continuous_const.mul (continuous_id.pow k)
  calc
    _ = ∫ u in (0 : ℝ)..t, (a * b) * u ^ k := by
      rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero k), sub_zero]
      ring
    _ ≤ _ := by
      apply intervalIntegral.integral_mono_on_of_le_Ioo ht.le (hc.intervalIntegrable 0 t) hint
      intro u hu
      have hup : 0 < u := hu.1
      have hut : 0 < t - u := sub_pos.mpr hu.2
      have hlow : 0 ≤ a * u ^ k := mul_nonneg ha (pow_nonneg hup.le _)
      calc
        _ = (a * u ^ k) * b := by ring
        _ ≤ _ := mul_le_mul (hf u hup) (hg (t - u) hut) hb (hlow.trans (hf u hup))

/-- Any positive monomial of positive integral degree is sufficient at the endpoints. -/
theorem tendsto_of_positive_poly_lower {D : ℝ → ℝ} {c : ℝ} {k : ℕ}
    (hc : 0 < c) (hk : 1 ≤ k) (h : ∀ t > 0, c * t ^ k ≤ D t) :
    Tendsto D atTop atTop := by
  apply tendsto_atTop_atTop.2
  intro b
  refine ⟨max 1 (b / c), ?_⟩
  intro t ht
  have ht1 : 1 ≤ t := (le_max_left _ _).trans ht
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht1
  have hbt : b ≤ c * t := by
    have h' := (div_le_iff₀ hc).1 ((le_max_right (1 : ℝ) (b / c)).trans ht)
    simpa [mul_comm] using h'
  apply hbt.trans
  apply le_trans _ (h t ht0)
  calc
    c * t = c * t ^ (1 : ℕ) := by rw [pow_one]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht1 hk) hc.le

#print axioms tilted_branch_lower
#print axioms convolution_poly_lower
#print axioms tendsto_of_positive_poly_lower

/-- Coefficients of the monomial lower bound under repeated convolution. -/
def convolutionBound (b : ℕ → ℝ) : ℕ → ℝ
  | 0 => b 0
  | k + 1 => convolutionBound b k * b (k + 1) / (k + 1 : ℝ)

theorem convolutionBound_pos {b : ℕ → ℝ} (hb : ∀ k, 0 < b k) (k : ℕ) :
    0 < convolutionBound b k := by
  induction k with
  | zero => exact hb 0
  | succ k ih =>
    change 0 < convolutionBound b k * b (k + 1) / (k + 1 : ℝ)
    exact div_pos (mul_pos ih (hb _)) (by positivity)

/-- Generic family bound: the proof assumes the convolution identities, not
    density growth, exponential asymptotics, or any residue series. -/
theorem convolution_family_poly_lower {F K : ℕ → ℝ → ℝ} {b : ℕ → ℝ}
    (hb : ∀ k, 0 < b k) (hK : ∀ k u, 0 < u → b k ≤ K k u)
    (hbase : ∀ t > 0, F 0 t = K 0 t)
    (hconv : ∀ k t, 0 < t → F (k + 1) t =
      ∫ u in (0 : ℝ)..t, F k u * K (k + 1) (t - u))
    (hint : ∀ k t, 0 < t → IntervalIntegrable
      (fun u => F k u * K (k + 1) (t - u)) volume 0 t)
    (k : ℕ) (t : ℝ) (ht : 0 < t) :
    convolutionBound b k * t ^ k ≤ F k t := by
  induction k generalizing t with
  | zero => simpa [convolutionBound, hbase t ht] using hK 0 t ht
  | succ k ih =>
    rw [hconv k t ht]
    change convolutionBound b k * b (k + 1) / (k + 1 : ℝ) * t ^ (k + 1) ≤ _
    rw [div_mul_eq_mul_div]
    exact convolution_poly_lower k ht (convolutionBound_pos hb k).le (hb _).le ih
      (hK _) (hint k t ht)

#print axioms convolution_family_poly_lower


/-- Divergence of the tilted density for m ≥ 3. Index k corresponds to
    m = k+2, so the base case uses only the first share branch pair.
    The density and inverse-branch identities are hypotheses. -/
theorem tilted_density_tendsto_from_branches
    {F K dm dp : ℕ → ℝ → ℝ}
    (hbranch : ∀ j t, 0 < t → K j t =
      (((j : ℝ) + 1) / ((j : ℝ) + 2)) ^ ((j : ℝ) + 2) * (1 / dm j t + 1 / dp j t))
    (hdm : ∀ j t, 0 < t → 0 < dm j t ∧ dm j t ≤ 1)
    (hdp : ∀ j t, 0 < t → 0 < dp j t ∧ dp j t ≤ (j : ℝ) + 1)
    (hbase : ∀ t > 0, F 0 t = K 0 t)
    (hconv : ∀ k t, 0 < t → F (k + 1) t =
      ∫ u in (0 : ℝ)..t, F k u * K (k + 1) (t - u))
    (hint : ∀ k t, 0 < t → IntervalIntegrable
      (fun u => F k u * K (k + 1) (t - u)) volume 0 t)
    {k : ℕ} (hk : 1 ≤ k) : Tendsto (F k) atTop atTop := by
  let b : ℕ → ℝ := fun j => (((j : ℝ) + 1) / ((j : ℝ) + 2)) ^ ((j : ℝ) + 1)
  have hb : ∀ j, 0 < b j := by
    intro j
    exact Real.rpow_pos_of_pos (by positivity) _
  have hK : ∀ j t, 0 < t → b j ≤ K j t := by
    intro j t ht
    rw [hbranch j t ht]
    have h := tilted_branch_lower (n := (j : ℝ) + 1) (by positivity)
      (hdm j t ht).1 (hdm j t ht).2 (hdp j t ht).1 (hdp j t ht).2
    simpa only [b, show ((j : ℝ) + 1) + 1 = (j : ℝ) + 2 by ring] using h
  exact tendsto_of_positive_poly_lower (convolutionBound_pos hb k) hk
    (fun t ht => convolution_family_poly_lower hb hK hbase hconv hint k t ht)

#print axioms tilted_density_tendsto_from_branches

end GammaPrediction

namespace GammaPrediction

/-- Connect the polynomial bound to the existing endpoint-ratio lemma. -/
theorem branch_ratio_limit_of_poly_lower {N D : ℝ → ℝ} {c s : ℝ} {k : ℕ}
    (hN : AntitoneOn N (Ici 0)) (hn : ∀ a ≥ 0, 0 ≤ N a)
    (hc : 0 < c) (hk : 1 ≤ k) (hD : ∀ t > 0, c * t ^ k ≤ D t) :
    Tendsto (fun a => N a / D (s + a)) atTop (𝓝 0) := by
  apply branch_ratio_limit hN hn
  have hshift : Tendsto (fun a : ℝ => s + a) atTop atTop := by
    apply tendsto_atTop_atTop.2
    intro b
    refine ⟨b - s, ?_⟩
    intro a ha
    linarith
  exact (tendsto_of_positive_poly_lower hc hk hD).comp hshift

#print axioms branch_ratio_limit_of_poly_lower

/-- The augmented discrepancy goes to infinity as the share goes to zero. -/
theorem J_tendsto_zero_right (n : ℝ) (hn : 0 < n) : Tendsto (J n) (𝓝[>] 0) atTop := by
  rw [tendsto_atTop]
  intro b
  let c := n * Real.log n - (n + 1) * Real.log (n + 1)
  have hnear : Ioo (0 : ℝ) (min 1 (Real.exp (c-b))) ∈ 𝓝[>] 0 :=
    Ioo_mem_nhdsGT (lt_min zero_lt_one (Real.exp_pos _))
  filter_upwards [hnear] with q hq
  have h0 : 0 < q := hq.1
  have h1 : q < 1 := hq.2.trans_le (min_le_left _ _)
  have hl : Real.log q ≤ c - b :=
    (Real.log_le_iff_le_exp h0).2 (hq.2.le.trans (min_le_right _ _))
  have hln : Real.log (1-q) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
  change b ≤ c - Real.log q - n * Real.log (1-q)
  linarith [mul_nonpos_of_nonneg_of_nonpos hn.le hln]

/-- The augmented discrepancy goes to infinity as the share goes to one. -/
theorem J_tendsto_one_left (n : ℝ) (hn : 0 < n) : Tendsto (J n) (𝓝[<] 1) atTop := by
  rw [tendsto_atTop]
  intro b
  let c := n * Real.log n - (n + 1) * Real.log (n + 1)
  let e := Real.exp ((c - b) / n)
  have hnear : Ioo (max (0 : ℝ) (1-e)) 1 ∈ 𝓝[<] 1 :=
    Ioo_mem_nhdsLT (max_lt zero_lt_one (by have : 0 < e := Real.exp_pos _; linarith))
  filter_upwards [hnear] with q hq
  have h0 : 0 < q := (le_max_left _ _).trans_lt hq.1
  have h1 : q < 1 := hq.2
  have hqe : 1 - e < q := (le_max_right _ _).trans_lt hq.1
  have hl : Real.log (1-q) ≤ (c-b)/n :=
    (Real.log_le_iff_le_exp (sub_pos.mpr h1)).2 (show 1-q ≤ e by linarith)
  have hln : Real.log q ≤ 0 := Real.log_nonpos h0.le h1.le
  have hprod := (le_div_iff₀ hn).1 hl
  change b ≤ c - Real.log q - n * Real.log (1-q)
  linarith only [hln, hprod, show n * Real.log (1-q) = Real.log (1-q) * n by ring]

/-- One-sided limits once the branch ratios are known. Interior continuity
    and the distributional bridge are separate results. -/
theorem predictive_endpoints_from_polynomial {G Nminus Nplus D : ℝ → ℝ}
    {n s c : ℝ} {k : ℕ} (hn : 0 < n)
    (hm : AntitoneOn Nminus (Ici 0)) (hp : AntitoneOn Nplus (Ici 0))
    (hm0 : ∀ a ≥ 0, 0 ≤ Nminus a) (hp0 : ∀ a ≥ 0, 0 ≤ Nplus a)
    (hc : 0 < c) (hk : 1 ≤ k) (hD : ∀ t > 0, c * t ^ k ≤ D t)
    (hleft : ∀ᶠ q in 𝓝[>] (0 : ℝ), Nminus (J n q) / D (s + J n q) = G q)
    (hright : ∀ᶠ q in 𝓝[<] (1 : ℝ), Nplus (J n q) / D (s + J n q) = 1 - G q) :
    Tendsto G (𝓝[>] 0) (𝓝 0) ∧ Tendsto G (𝓝[<] 1) (𝓝 1) := by
  constructor
  · exact ((branch_ratio_limit_of_poly_lower (s := s) hm hm0 hc hk hD).comp
      (J_tendsto_zero_right n hn)).congr' hleft
  · have h := ((branch_ratio_limit_of_poly_lower (s := s) hp hp0 hc hk hD).comp
      (J_tendsto_one_left n hn)).congr' hright
    have h' := (tendsto_const_nhds (x := (1 : ℝ))).sub h
    simpa only [sub_sub_cancel, sub_zero] using h'

#print axioms J_tendsto_zero_right
#print axioms J_tendsto_one_left
#print axioms predictive_endpoints_from_polynomial

end GammaPrediction
