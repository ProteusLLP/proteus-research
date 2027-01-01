import GammaDenominator
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace GammaPrediction.Denominator
open GammaPrediction.Branches GammaPrediction.Density

theorem stick_singleton (k : ℕ) (z : ℝ) : stickLaw k {z} = 0 := by
  let n : ℝ := k+1
  have hn : 0 < n := by dsimp [n]; positivity
  have hac := translated_J_ac hn 0 (shareLaw k) (withDensity_absolutelyContinuous _ _) (shareLaw_supported k)
  have he := hac (measure_singleton (-Real.log z) : volume {-Real.log z} = 0)
  rw [Measure.map_apply (measurable_const.add (measurableJ n)) (measurableSet_singleton _)] at he
  rw [stickLaw,Measure.map_apply (show Measurable (stick n) from (measurableJ n).neg.exp) (measurableSet_singleton _)]
  apply measure_mono_null _ he
  intro q hq
  change Real.exp (-J n q) = z at hq
  change 0 + J n q = -Real.log z
  rw [← hq, Real.log_exp]; ring

theorem pair_cont {a b z : ℝ} (ha : 0<a) (hb : 0<b) (hz : z ∈ Ioo (0:ℝ) 1) :
    ContinuousAt (betaPairDensity a b) z := by
  let l := z/2
  have hl : l ∈ Ioo (0:ℝ) 1 := by constructor <;> dsimp [l] <;> linarith [hz.1,hz.2]
  have hlz : l < z := by dsimp [l]; linarith [hz.1]
  apply continuousAt_const.mul
  apply continuousAt_of_dominated (bound := betaPairKernel a b l)
  · exact .of_forall fun x => (show Measurable (betaPairKernel a b x) by unfold betaPairKernel; fun_prop).aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhds hlz hz.2] with x hx
    filter_upwards [ae_restrict_mem (measurableSet_Ioo : MeasurableSet (Ioo (0:ℝ) 1))] with u hu
    have hx' : x ∈ Ioo (0:ℝ) 1 := ⟨hl.1.trans hx.1,hx.2⟩
    have hp : 0 < x+(1-x)*u := add_pos hx'.1 (mul_pos (sub_pos.mpr hx'.2) hu.1)
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ betaPairKernel a b x u by
      unfold betaPairKernel
      exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hp.le _) (Real.rpow_nonneg hu.1.le _))
        (Real.rpow_nonneg (sub_pos.mpr hu.2).le _))]
    exact (betaPairKernel_strictAnti hb hl hx' hx.1 hu).le
  · exact pair_integrable ha hb hl
  · filter_upwards [ae_restrict_mem (measurableSet_Ioo : MeasurableSet (Ioo (0:ℝ) 1))] with u hu
    unfold betaPairKernel
    have hp : 0 < z+(1-z)*u := add_pos hz.1 (mul_pos (sub_pos.mpr hz.2) hu.1)
    exact (((Real.continuousAt_rpow_const _ _ (Or.inl hp.ne')).comp (f := fun x : ℝ => x+(1-x)*u)
      (continuousAt_id.add ((continuousAt_const.sub continuousAt_id).mul continuousAt_const))).mul
      continuousAt_const).mul continuousAt_const

theorem density_cont (k : ℕ) {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) : ContinuousAt (f k) z := by
  induction k generalizing z with
  | zero => exact pair_cont (by norm_num) (by norm_num) hz
  | succ k ih =>
    obtain ⟨hm,hn,hf⟩ := density_properties k
    let l := z/2
    have hl : l ∈ Ioo (0:ℝ) 1 := by constructor <;> dsimp [l] <;> linarith [hz.1,hz.2]
    have hlz : l < z := by dsimp [l]; linarith [hz.1]
    change ContinuousAt (fun x => ∫ w, scaledKernel (f k) x w ∂stickLaw (k+2)) z
    apply continuousAt_of_dominated (bound := scaledKernel (f k) l)
    · filter_upwards [Ioo_mem_nhds hz.1 hz.2] with x hx
      exact (scaled_integrable _ hm hn hf hx).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhds hlz hz.2] with x hx
      apply ae_of_all
      intro w
      have hx' : x ∈ Ioo (0:ℝ) 1 := ⟨hl.1.trans hx.1,hx.2⟩
      have hp : 0 ≤ scaledKernel (f k) x w := by
        unfold scaledKernel
        split_ifs with h
        · have hw := hx'.1.trans h.1
          exact mul_nonneg (inv_nonneg.mpr hw.le) (hn _ ⟨div_pos hx'.1 hw,(div_lt_one hw).mpr h.1⟩)
        · exact le_rfl
      rw [Real.norm_eq_abs,abs_of_nonneg hp]
      exact scaledKernel_antitone hn hf hl hx' hx.1
    · exact scaled_integrable _ hm hn hf hl
    · have hne : ∀ᵐ w ∂stickLaw (k+2), w ≠ z := by
        rw [ae_iff]; simpa using stick_singleton (k+2) z
      filter_upwards [hne] with w hw
      by_cases h : z < w ∧ w ≤ 1
      · have hw' := hz.1.trans h.1
        have hc := (ih (z := z/w) ⟨div_pos hz.1 hw',(div_lt_one hw').mpr h.1⟩).comp (f := fun x : ℝ => x/w)
          (continuousAt_id.div_const w)
        apply ((continuousAt_const (y := w⁻¹)).mul hc).congr_of_eventuallyEq
        filter_upwards [gt_mem_nhds h.1] with x hx
        simp [scaledKernel,hx,h.2,Function.comp_def]
      · apply (continuousAt_const (y := (0:ℝ))).congr_of_eventuallyEq
        by_cases hw1 : w ≤ 1
        · have hwz : w < z := lt_of_le_of_ne (le_of_not_gt (fun e => h ⟨e,hw1⟩)) hw
          filter_upwards [lt_mem_nhds hwz] with x hx
          simp [scaledKernel,not_lt.mpr hx.le]
        · exact .of_forall fun x => by simp [scaledKernel,hw1]

/-- The probability law of exp(-T) itself obeys the independent product update. -/
def productLaw (k : ℕ) := (referenceDispersion k).map (fun t => Real.exp (-t))

theorem productLaw_succ (k : ℕ) : productLaw (k+1) =
    ((stickLaw k).prod (productLaw k)).map (fun x => x.1 * x.2) := by
  let e := fun t : ℝ => Real.exp (-t)
  have he : Measurable e := measurable_id.neg.exp
  have hw : Measurable (stick (k+1)) := (measurableJ _).neg.exp
  have hsum : Measurable (fun x : ℝ × ℝ => x.2 + J (k+1) x.1) :=
    measurable_snd.add ((measurableJ _).comp measurable_fst)
  unfold productLaw stickLaw
  rw [referenceDispersion,Measure.map_map he hsum,Measure.map_prod_map _ _ hw he,
    Measure.map_map (measurable_fst.mul measurable_snd) (hw.prodMap he)]
  congr 1
  funext x
  simp [Function.comp_def,e,stick,neg_add,Real.exp_add,mul_comm]

#print axioms productLaw_succ
#print axioms density_cont
end GammaPrediction.Denominator
