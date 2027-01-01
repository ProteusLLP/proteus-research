import GammaTwoObservation
import GammaInversionCoverage
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace GammaPrediction.Denominator
open Density Sampling

def KTwo (t q : ℝ) := 2 * referenceKernel 2 ellTwo t q

theorem KTwo_eq (t q : ℝ) :
    KTwo t q = if q ∈ Ioo (0:ℝ) 1 then 2*(1-q)*ellTwo (t-J 2 q) else 0 := by
  unfold KTwo referenceKernel
  by_cases hq : q ∈ Ioo (0:ℝ) 1
  · rw [if_pos hq]
    by_cases h : J 2 q ≤ t
    · rw [if_pos ⟨hq,h⟩,show (2:ℝ)-1=1 by norm_num,Real.rpow_one,mul_assoc]
    · rw [if_neg (not_and_of_not_right _ h),ellTwo,if_neg (by linarith),mul_zero,mul_zero]
  · simp [hq]

theorem KTwo_meas : Measurable (fun z : ℝ × ℝ => KTwo z.1 z.2) := by
  simp_rw [KTwo_eq]
  exact Measurable.ite (measurable_snd measurableSet_Ioo)
    ((measurable_const.mul (measurable_const.sub measurable_snd)).mul
    (ellTwo_meas.comp (measurable_fst.sub ((measurableJ _).comp measurable_snd)))) measurable_const

theorem KTwo_nonneg (t q : ℝ) : 0 ≤ KTwo t q := by
  rw [KTwo_eq]
  split_ifs with h
  · exact mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr h.2.le)) (ellTwo_nonneg _)
  · exact le_rfl

theorem KTwo_pdf (t q : ℝ) :
    ENNReal.ofReal (KTwo t q) = jointDensity 2 (sharePDF 1) (fun x => ENNReal.ofReal (ellTwo x)) (t,q) := by
  rw [KTwo_eq,jointDensity]
  simp only [Prod.fst,Prod.snd]
  by_cases hq : q ∈ Ioo (0:ℝ) 1
  · rw [if_pos hq,sharePDF,indicator_of_mem hq,ENNReal.ofReal_mul (mul_nonneg (by norm_num) (sub_nonneg.mpr hq.2.le))]
    norm_num
  · simp [hq,sharePDF]

theorem two_score_ae_volume :
    ∀ᵐ t ∂(volume : Measure ℝ), ∀ q, score 0 t q = F 2 ellTwo q t := by
  let μ := (volume : Measure ℝ).prod (volume : Measure ℝ)
  have hr := reference_joint_density 0
  have hnew : referenceJoint 0 = μ.withDensity (fun z => ENNReal.ofReal (KTwo z.1 z.2)) := by
    unfold referenceJoint
    rw [reference_two_density,shareLaw,joint_density_formula _ (measurable_sharePDF _) ellTwo_meas.ennreal_ofReal]
    congr 1
    funext z
    rw [KTwo_pdf]
    norm_num
  have hmr : Measurable (referenceDensity 0) := measurable_jointDensity _ (measurable_sharePDF _) (Measure.measurable_rnDeriv _ _)
  have hm := KTwo_meas.ennreal_ofReal
  have heq := (Measure.rnDeriv_withDensity μ hmr).symm.trans
    ((show (μ.withDensity (referenceDensity 0)).rnDeriv μ =ᵐ[μ] (μ.withDensity (fun z => ENNReal.ofReal (KTwo z.1 z.2))).rnDeriv μ by
      rw [← hr,← hnew]).trans (Measure.rnDeriv_withDensity μ hm))
  have he := Measure.ae_ae_of_ae_prod heq
  let Z := marginalDensity (fun z => ENNReal.ofReal (KTwo z.1 z.2))
  have hZ : (∫⁻ t, Z t) ≠ ∞ := by
    have h := measure_ne_top (referenceJoint 0).fst univ
    rw [fst_density hm hnew,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ] at h
    exact h
  filter_upwards [he,ae_lt_top hm.lintegral_prod_right' hZ] with t ht hfin q
  have hi : Integrable (KTwo t) volume := by
    refine ⟨((KTwo_meas.comp (show Measurable (fun q : ℝ => (t,q)) from measurable_const.prodMk measurable_id))).aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall (KTwo_nonneg t))]
    exact hfin
  rw [score,marginalDensity,lintegral_congr_ae ht,lintegral_congr_ae (ae_restrict_of_ae ht),
    ← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (KTwo_nonneg t)),
    ← ofReal_integral_eq_lintegral_ofReal hi.integrableOn (Eventually.of_forall (KTwo_nonneg t)),
    ENNReal.toReal_div,ENNReal.toReal_ofReal (integral_nonneg (KTwo_nonneg t)),
    ENNReal.toReal_ofReal (integral_nonneg (KTwo_nonneg t)),F]
  exact normalize_factor (referenceKernel 2 ellTwo t) (by norm_num : (2:ℝ) ≠ 0) q

theorem iid_two_score_ae {α θ : ℝ} (hα : 0<α) (hθ : 0<θ) :
    ∀ᵐ x ∂gammaExperiment 2 α θ, score 0 (augStatistic x) (futureShare x) =
      F 2 ellTwo (futureShare x) (augStatistic x) := by
  let μ := gammaExperiment 2 α θ
  let ρ := referenceJoint 0
  have hρ : ρ.fst ≪ volume := by
    rw [fst_density (measurable_jointDensity _ (measurable_sharePDF _) (Measure.measurable_rnDeriv _ _)) (reference_joint_density 0)]
    exact withDensity_absolutelyContinuous _ _
  have hA := hρ.ae_le two_score_ae_volume
  have hA' := ae_of_ae_map (μ := ρ) (f := Prod.fst) measurable_fst.aemeasurable hA
  have hshape : shapeJoint α 0 ≪ ρ := by
    rw [shapeJoint_eq α hα,tiltedJoint_eq]
    exact Measure.smul_absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _)
  have hA'' := hshape.ae_le hA'
  have hpush := iid_augShare_law 0 hα (show 0 < 1/θ by positivity)
  change μ.map (fun x => (augStatistic x,futureShare x)) = shapeJoint α 0 at hpush
  rw [← hpush] at hA''
  have hPull := ae_of_ae_map (measurable_augStatistic.prodMk measurable_futureShare).aemeasurable hA''
  filter_upwards [hPull] with x hx
  exact hx (futureShare x)

theorem iid_two_pit {α θ : ℝ} (hα : 0<α) (hθ : 0<θ) {p : ℝ} (hp : p ∈ Ico (0:ℝ) 1) :
    gammaExperiment 2 α θ {x | F 2 ellTwo (futureShare x) (augStatistic x) ≤ p} = ENNReal.ofReal p := by
  calc
    _ = gammaExperiment 2 α θ {x | score 0 (augStatistic x) (futureShare x) ≤ p} := by
      apply measure_congr
      filter_upwards [iid_two_score_ae hα hθ] with x hx
      apply propext
      change F 2 ellTwo (futureShare x) (augStatistic x) ≤ p ↔ score 0 (augStatistic x) (futureShare x) ≤ p
      rw [hx]
    _ = _ := iid_gamma_score_pit 0 hα hθ hp

#print axioms iid_two_pit
end GammaPrediction.Denominator
