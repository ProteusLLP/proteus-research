import GammaSamplingBridge
import GammaNormalizedTilt

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology BigOperators
noncomputable section
namespace GammaPrediction.Sampling
open GammaPrediction.Density

def iidGamma (m : ℕ) (α r : ℝ) : Measure (Fin m → ℝ) :=
  Measure.pi (fun _ => gammaMeasure α r)

def summary {m : ℕ} (x : Fin m → ℝ) : ℝ × ℝ :=
  (∑ i, x i, (m:ℝ) * dispersion m (∑ i, x i) (∑ i, Real.log (x i)))

theorem measurable_summary (m : ℕ) : Measurable (@summary m) := by
  unfold summary dispersion
  fun_prop

def splitLast {m : ℕ} (x : Fin (m+1) → ℝ) : ℝ × (Fin m → ℝ) :=
  (x (Fin.last m), fun i => x i.castSucc)

theorem measurable_splitLast (m : ℕ) : Measurable (@splitLast m) := by
  unfold splitLast
  exact (measurable_pi_apply _).prodMk (measurable_pi_iff.2 (fun _ => measurable_pi_apply _))

theorem iid_splitLast (m : ℕ) {α r : ℝ} (hα : 0 < α) (hr : 0 < r) :
    (iidGamma (m+1) α r).map splitLast = (gammaMeasure α r).prod (iidGamma m α r) := by
  haveI : ∀ i : Fin (m+1), IsProbabilityMeasure (gammaMeasure α r) :=
    fun _ => isProbabilityMeasureGamma hα hr
  have h := (measurePreserving_piFinSuccAbove
    (fun _ : Fin (m+1) => gammaMeasure α r) (Fin.last m)).map_eq
  simpa [iidGamma, splitLast, MeasurableEquiv.piFinSuccAbove, Fin.succAbove_last] using h

theorem iid_positive {m : ℕ} {α r : ℝ} (hα : 0 < α) (hr : 0 < r) :
    ∀ᵐ x ∂iidGamma m α r, ∀ i, 0 < x i := by
  haveI : ∀ i : Fin m, IsProbabilityMeasure (gammaMeasure α r) :=
    fun _ => isProbabilityMeasureGamma hα hr
  unfold iidGamma
  apply ae_all_iff.2
  intro i
  have h := gamma_positive_ae α (1/r)
  rw [one_div_one_div] at h
  exact Measure.tendsto_eval_ae_ae (μ := fun _ : Fin m => gammaMeasure α r) (i := i) h

def step (n : ℝ) (z : ℝ × (ℝ × ℝ)) : ℝ × (ℝ × ℝ) :=
  (z.2.1+z.1,(z.2.2 + J n (share z.2.1 z.1),share z.2.1 z.1))

theorem measurable_step (n : ℝ) : Measurable (step n) := by
  have hshare : Measurable (fun z : ℝ × (ℝ × ℝ) => share z.2.1 z.1) := by unfold share; fun_prop
  exact (((measurable_fst.comp measurable_snd).add measurable_fst).prodMk
    (((measurable_snd.comp measurable_snd).add ((measurableJ _).comp hshare)).prodMk hshare))

/-- Independent triple update. This is the distributional part of the
sampling bridge: the pair total/share factorisation applies before the
additive J update of the previous dispersion. -/
theorem step_law {n α r : ℝ} (hn : 0 < n) (hα : 0 < α) (hr : 0 < r)
    (ν : Measure ℝ) [SFinite ν] :
    ((gammaMeasure α r).prod ((gammaMeasure (n*α) r).prod ν)).map (step n) =
      (gammaMeasure ((n+1)*α) r).prod
        (((volume.withDensity (shapeSharePDF n α)).prod ν).map
          (fun z => (z.2 + J n z.1,z.1))) := by
  let A := gammaMeasure α r
  let B := gammaMeasure (n*α) r
  let C := gammaMeasure ((n+1)*α) r
  let D := volume.withDensity (shapeSharePDF n α)
  haveI : IsProbabilityMeasure A := isProbabilityMeasureGamma hα hr
  haveI : IsProbabilityMeasure B := isProbabilityMeasureGamma (mul_pos hn hα) hr
  haveI : IsProbabilityMeasure C := isProbabilityMeasureGamma (mul_pos (by linarith : 0<n+1) hα) hr
  let F : ℝ × ℝ → ℝ × ℝ := fun z => (z.2+z.1,share z.2 z.1)
  have hF : Measurable F := by unfold F share; fun_prop
  let G : ℝ × ℝ → ℝ × ℝ := fun z => (z.2+J n z.1,z.1)
  have hG : Measurable G := (measurable_snd.add ((measurableJ _).comp measurable_fst)).prodMk measurable_fst
  have hpair : (A.prod B).map F = C.prod D := by
    have h := gamma_totalShare hn hα hr
    have hswap : (A.prod B).map Prod.swap = B.prod A := Measure.prod_swap
    let U : ℝ × ℝ → ℝ × ℝ := fun z => (z.1+z.2,share z.1 z.2)
    have hU : Measurable U := by unfold U share; fun_prop
    change (B.prod A).map U = C.prod D at h
    rw [← hswap, Measure.map_map hU measurable_swap] at h
    exact h
  let E := (MeasurableEquiv.prodAssoc : (ℝ × ℝ) × ℝ ≃ᵐ ℝ × (ℝ × ℝ))
  have hA : ((A.prod B).prod ν).map E = A.prod (B.prod ν) :=
    (measurePreserving_prodAssoc A B ν).map_eq
  have hC : ((C.prod D).prod ν).map E = C.prod (D.prod ν) :=
    (measurePreserving_prodAssoc C D ν).map_eq
  change (A.prod (B.prod ν)).map (step n) = C.prod ((D.prod ν).map G)
  have hR := Measure.map_prod_map C (D.prod ν) measurable_id hG
  rw [Measure.map_id] at hR
  have hP := Measure.map_prod_map (A.prod B) ν hF measurable_id
  rw [Measure.map_id,hpair] at hP
  rw [← hA, Measure.map_map (measurable_step n) E.measurable,
    hR, ← hC, Measure.map_map (measurable_id.prodMap hG) E.measurable,
    hP, Measure.map_map ((measurable_id.prodMap hG).comp E.measurable) (hF.prodMap measurable_id)]
  rfl

/-- The recursive statistic and share of the final observation, computed
directly from the iid observations (no beta law in the definition). -/
def sampleStep {m : ℕ} (x : Fin (m+1) → ℝ) : ℝ × (ℝ × ℝ) :=
  ((summary x).1, ((summary x).2, futureShare x))

theorem measurable_sampleStep (m : ℕ) : Measurable (@sampleStep m) :=
  ((measurable_summary _).fst).prodMk
    (((measurable_summary _).snd).prodMk measurable_futureShare)

theorem sampleStep_update {m : ℕ} (hm : 0 < m) (x : Fin (m+1) → ℝ)
    (hx : ∀ i, 0 < x i) :
    sampleStep x = step m (Prod.map id (@summary m) (splitLast x)) := by
  have hs : 0 < obsTotal x := by
    unfold obsTotal
    apply Finset.sum_pos (fun i _ => hx i.castSucc)
    exact ⟨⟨0,hm⟩,Finset.mem_univ _⟩
  have hy : 0 < future x := hx _
  have h := sample_aug_identity hm hs hy
  have ht : (summary x).1 = obsTotal x + future x := by
    simp [summary,obsTotal,future,Fin.sum_univ_castSucc]
  have hd : (summary x).2 = augStatistic x := by
    simp [summary,augStatistic,obsTotal,obsLogSum,future,Fin.sum_univ_castSucc]
  rw [sampleStep,ht,hd,h]
  rfl

theorem sampleStep_law {m : ℕ} (hm : 0 < m) {α r : ℝ} (hα : 0 < α) (hr : 0 < r) :
    (iidGamma (m+1) α r).map sampleStep =
      ((gammaMeasure α r).prod ((iidGamma m α r).map summary)).map (step m) := by
  haveI : IsProbabilityMeasure (gammaMeasure α r) := isProbabilityMeasureGamma hα hr
  haveI : ∀ i : Fin m, IsProbabilityMeasure (gammaMeasure α r) := fun _ => inferInstance
  haveI : IsProbabilityMeasure (iidGamma m α r) := by unfold iidGamma; infer_instance
  have he : @sampleStep m =ᵐ[iidGamma (m+1) α r]
      step m ∘ Prod.map id (@summary m) ∘ splitLast := by
    filter_upwards [iid_positive hα hr] with x hx
    exact sampleStep_update hm x hx
  rw [Measure.map_congr he, ← Measure.map_map (measurable_step m)
    ((measurable_id.prodMap (measurable_summary m)).comp (measurable_splitLast m)),
    ← Measure.map_map (measurable_id.prodMap (measurable_summary m)) (measurable_splitLast m),
    iid_splitLast m hα hr, ← Measure.map_prod_map _ _ measurable_id (measurable_summary m),
    Measure.map_id]

/-- At every sample size, the total is Gamma and independent of the
recursively constructed dispersion. -/
theorem iid_summary_law (k : ℕ) {α r : ℝ} (hα : 0 < α) (hr : 0 < r) :
    (iidGamma (k+1) α r).map summary =
      (gammaMeasure ((k+1)*α) r).prod (shapeDispersion α k) := by
  haveI : IsProbabilityMeasure (gammaMeasure α r) := isProbabilityMeasureGamma hα hr
  induction k with
  | zero =>
    have he := (measurePreserving_funUnique (gammaMeasure α r) (Fin 1)).map_eq
    have hmap : (iidGamma 1 α r).map (fun x => x 0) = gammaMeasure α r := he
    have hfun : (@summary 1) = (fun x : ℝ => (x,0)) ∘ (fun x : Fin 1 → ℝ => x 0) := by
      funext x
      simp [summary,dispersion]
    have hp : Measurable (fun x : ℝ => (x,(0:ℝ))) := measurable_id.prodMk measurable_const
    rw [hfun, ← Measure.map_map hp (measurable_pi_apply 0),
      hmap, ← Measure.prod_dirac]
    simp [shapeDispersion]
  | succ k ih =>
    haveI : SFinite (shapeDispersion α k) := by
      rw [shapeDispersion_eq α hα, tiltedDispersion_eq]
      infer_instance
    have h := sampleStep_law (m := k+1) (by omega) hα hr
    rw [ih] at h
    have hcast : ((↑(k+1):ℝ)) = (k:ℝ)+1 := by push_cast; ring
    rw [hcast, step_law (by positivity : 0 < (k:ℝ)+1) hα hr] at h
    haveI : IsProbabilityMeasure (gammaMeasure (((k:ℝ)+1+1)*α) r) :=
      isProbabilityMeasureGamma (mul_pos (by positivity) hα) hr
    haveI : SFinite (shapeShareLaw α k) := by unfold shapeShareLaw; infer_instance
    let P : ℝ × (ℝ × ℝ) → ℝ × ℝ := Prod.map id Prod.fst
    have hP : Measurable P := measurable_id.prodMap measurable_fst
    let G : ℝ × ℝ → ℝ × ℝ := fun z => (z.2+J ((k:ℝ)+1) z.1,z.1)
    have hG : Measurable G := (measurable_snd.add ((measurableJ _).comp measurable_fst)).prodMk measurable_fst
    have hh := congrArg (fun μ : Measure (ℝ × (ℝ × ℝ)) => μ.map P) h
    change ((iidGamma (k+1+1) α r).map sampleStep).map P =
      ((gammaMeasure (((k:ℝ)+1+1)*α) r).prod (((shapeShareLaw α k).prod
        (shapeDispersion α k)).map G)).map P at hh
    rw [Measure.map_map hP (measurable_sampleStep _), ← Measure.map_prod_map _ _ measurable_id measurable_fst,
      Measure.map_id, Measure.map_map measurable_fst hG] at hh
    change (iidGamma (k+1+1) α r).map summary =
      (gammaMeasure (((k:ℝ)+1+1)*α) r).prod (shapeDispersion α (k+1)) at hh
    simpa only [Nat.cast_add,Nat.cast_one] using hh

/-- The actual augmented statistic and future share have the beta-share
recursive joint law, for every shape and rate. -/
theorem iid_augShare_law (k : ℕ) {α r : ℝ} (hα : 0 < α) (hr : 0 < r) :
    (iidGamma (k+2+1) α r).map
      (fun x => (augStatistic x, futureShare x)) = shapeJoint α k := by
  haveI : SFinite (shapeDispersion α (k+1)) := by
    rw [shapeDispersion_eq α hα, tiltedDispersion_eq]
    infer_instance
  have h := sampleStep_law (m := k+2) (by omega) hα hr
  rw [show k+2 = (k+1)+1 by omega, iid_summary_law (k+1) hα hr] at h
  have hn : 0 < ((↑(k+1+1):ℝ)) := by positivity
  have hcast : (↑(k+1+1):ℝ) = ↑(k+1)+1 := by push_cast; ring
  rw [← hcast, step_law hn hα hr] at h
  haveI : IsProbabilityMeasure (gammaMeasure ((↑(k+1+1)+1)*α) r) :=
    isProbabilityMeasureGamma (mul_pos (by positivity) hα) hr
  have hh := congrArg (fun μ : Measure (ℝ × (ℝ × ℝ)) => μ.map Prod.snd) h
  change ((iidGamma (k+1+1+1) α r).map sampleStep).map Prod.snd =
    ((gammaMeasure ((↑(k+1+1)+1)*α) r).prod
      (((volume.withDensity (shapeSharePDF (↑(k+1+1)) α)).prod
        (shapeDispersion α (k+1))).map
        (fun z => (z.2+J (↑(k+1+1)) z.1,z.1)))).map Prod.snd at hh
  rw [Measure.map_map measurable_snd (measurable_sampleStep _), Measure.map_snd_prod,
    measure_univ,one_smul] at hh
  have he : Prod.snd ∘ @sampleStep (k+2) = fun x => (augStatistic x,futureShare x) := by
    funext x
    simp [sampleStep,summary,augStatistic,obsTotal,obsLogSum,future,Fin.sum_univ_castSucc]
  rw [show k+1+1 = k+2 by omega, he] at hh
  simpa [shapeJoint,shapeShareLaw,Nat.cast_add,Nat.cast_one,add_assoc,show (1:ℝ)+1=2 by norm_num] using hh

/-- Exact probability integral transform on the original iid Gamma
experiment, without an assumed beta-gamma bridge or assumed calibration. -/
theorem iid_gamma_score_pit (k : ℕ) {α θ : ℝ} (hα : 0 < α) (hθ : 0 < θ)
    {p : ℝ} (hp : p ∈ Ico (0:ℝ) 1) :
    gammaExperiment (k+2) α θ
      {x | score k (augStatistic x) (futureShare x) ≤ p} = ENNReal.ofReal p := by
  let μ := gammaExperiment (k+2) α θ
  haveI : IsProbabilityMeasure μ := gammaExperiment_prob _ hα hθ
  have he := iid_augShare_law k hα (show 0 < 1/θ by positivity)
  change μ.map (fun x => (augStatistic x, futureShare x)) = shapeJoint α k at he
  have hm : Measurable (fun x : Fin (k+2+1) → ℝ => (augStatistic x,futureShare x)) :=
    measurable_augStatistic.prodMk measurable_futureShare
  have hEvent : MeasurableSet {z : ℝ × ℝ | score k z.1 z.2 ≤ p} :=
    measurableSet_le (measurable_score k) measurable_const
  have hmass : shapeJoint α k univ = 1 := by rw [← he, Measure.map_apply hm MeasurableSet.univ]; simp
  have h := shape_recursive_pit α hα k hp
  rw [hmass,mul_one,← he, Measure.map_apply hm hEvent] at h
  exact h

#print axioms iid_summary_law
#print axioms iid_augShare_law
#print axioms iid_gamma_score_pit
#print axioms iid_splitLast
#print axioms step_law
#print axioms sampleStep_law
end GammaPrediction.Sampling
