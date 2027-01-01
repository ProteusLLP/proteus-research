import GammaPointwise
import GammaIIDSampling
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace GammaPrediction.Denominator
open Density Branches Sampling

theorem K_pdf (k : ℕ) (t q : ℝ) :
  ENNReal.ofReal (K k t q) = jointDensity (k+3) (sharePDF (k+2)) (dispersionPDF (f k)) (t,q) := by
  rw [K_eq,jointDensity]
  simp only [Prod.fst,Prod.snd]
  have he : dispersionPDF (f k) (t-J (k+3) q) = ENNReal.ofReal (ell k (t-J (k+3) q)) := by
    by_cases h : 0<t-J (k+3) q
    · rw [dispersionPDF,indicator_of_mem (show t-J (k+3) q ∈ Ioi 0 from h),ell,if_pos h]
    · rw [dispersionPDF,indicator_of_not_mem (show t-J (k+3) q ∉ Ioi 0 from h),ell,if_neg h,ENNReal.ofReal_zero]
  rw [he]
  by_cases hq : q ∈ Ioo (0:ℝ) 1
  · rw [if_pos hq,sharePDF,indicator_of_mem hq,ENNReal.ofReal_mul
      (show 0 ≤ density (k+3) q from mul_nonneg (by positivity) (Real.rpow_nonneg (sub_nonneg.mpr hq.2.le) _))]
    congr 2
    unfold density
    rw [← Real.rpow_natCast,show ((k:ℝ)+3)-1 = (↑(k+2):ℝ) by push_cast; ring]
    push_cast
    ring
  · simp [hq,sharePDF]

theorem reference_joint_density (k : ℕ) :
    referenceJoint k = ((volume : Measure ℝ).prod volume).withDensity (referenceDensity k) := by
  unfold referenceJoint referenceDensity
  exact joint_density_of_ac _ (measurable_sharePDF _) _ (referenceDispersion_ac k)

theorem reference_density_ae_candidate
    (hbase : productLaw 2 = volume.withDensity (productPDF (f 0))) (k : ℕ) :
    referenceDensity (k+1) =ᵐ[(volume : Measure ℝ).prod volume]
      (fun z => ENNReal.ofReal (K k z.1 z.2)) := by
  let μ := (volume : Measure ℝ).prod (volume : Measure ℝ)
  have hr := reference_joint_density (k+1)
  have hnew : referenceJoint (k+1) = μ.withDensity (fun z => ENNReal.ofReal (K k z.1 z.2)) := by
    unfold referenceJoint
    rw [show k+1+1 = k+2 by omega,dispersionLaw_density_of_base hbase k,shareLaw,
      joint_density_formula _ (measurable_sharePDF _) (dispersionPDF_measurable (density_properties k).1)]
    congr 1
    funext z
    rw [K_pdf]
    congr 1
    push_cast
    ring
  have hmr : Measurable (referenceDensity (k+1)) := measurable_jointDensity _ (measurable_sharePDF _) (Measure.measurable_rnDeriv _ _)
  have hm := (K_meas k).ennreal_ofReal
  exact ((Measure.rnDeriv_withDensity μ hmr).symm.trans
    ((show (μ.withDensity (referenceDensity (k+1))).rnDeriv μ =ᵐ[μ]
      (μ.withDensity (fun z => ENNReal.ofReal (K k z.1 z.2))).rnDeriv μ by rw [← hr,← hnew]).trans
      (Measure.rnDeriv_withDensity μ hm)))

theorem score_eq_F_ae
    (hbase : productLaw 2 = volume.withDensity (productPDF (f 0))) (k : ℕ) :
    ∀ᵐ t ∂(volume : Measure ℝ), 0<t → ∀ q, score (k+1) t q = F (k+3) (ell k) q t := by
  have he := Measure.ae_ae_of_ae_prod (reference_density_ae_candidate hbase k)
  filter_upwards [he] with t ht htp q
  have hI := K_integrable k htp
  have hN := K_normalizer k htp
  have hD : 0 < ∫ u, K k t u := by
    apply pos_of_mul_pos_right _ (Real.exp_nonneg t)
    rw [hN]
    exact (tilted_positive_increasing _).1 _ htp
  have hn : 0 < (k+3:ℝ) := by positivity
  rw [score,marginalDensity,lintegral_congr_ae ht,lintegral_congr_ae (ae_restrict_of_ae ht),
    ← ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall (K_nonneg k t)),
    ← ofReal_integral_eq_lintegral_ofReal hI.integrableOn (Eventually.of_forall (K_nonneg k t)),
    ENNReal.toReal_div,ENNReal.toReal_ofReal hD.le,
    ENNReal.toReal_ofReal (integral_nonneg (K_nonneg k t)),F]
  exact normalize_factor (referenceKernel (k+3) (ell k) t) hn.ne' q

theorem prediction_score_ae
    (hbase : productLaw 2 = volume.withDensity (productPDF (f 0))) (k : ℕ)
    {α θ : ℝ} (hα : 0<α) (hθ : 0<θ) :
    ∀ᵐ x ∂gammaExperiment (k+3) α θ,
      score (k+1) (augStatistic x) (futureShare x) =
        F (k+3) (ell k) (futureShare x) (augStatistic x) := by
  let μ := gammaExperiment (k+3) α θ
  let ρ := referenceJoint (k+1)
  have hρ : ρ.fst ≪ volume := by
    rw [fst_density (measurable_jointDensity _ (measurable_sharePDF _) (Measure.measurable_rnDeriv _ _)) (reference_joint_density (k+1))]
    exact withDensity_absolutelyContinuous _ _
  have hA := hρ.ae_le (score_eq_F_ae hbase k)
  have hA' := ae_of_ae_map (μ := ρ) (f := Prod.fst) measurable_fst.aemeasurable hA
  have hshape : shapeJoint α (k+1) ≪ ρ := by
    rw [shapeJoint_eq α hα,tiltedJoint_eq]
    exact Measure.smul_absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _)
  have hA'' := hshape.ae_le hA'
  have hpush := iid_augShare_law (k+1) hα (show 0 < 1/θ by positivity)
  change μ.map (fun x => (augStatistic x,futureShare x)) = shapeJoint α (k+1) at hpush
  rw [← hpush] at hA''
  have hPull := ae_of_ae_map (measurable_augStatistic.prodMk measurable_futureShare).aemeasurable hA''
  filter_upwards [hPull,gamma_data_regular (n := k+3) (by omega) hα hθ] with x hx hData
  apply hx _ (futureShare x)
  rw [sample_aug_identity (by omega : 0 < k+3) hData.1 hData.2.1]
  exact add_pos_of_pos_of_nonneg (mul_pos (by positivity) hData.2.2) (J_nonneg (by positivity) (share_mem hData.1 hData.2.1))

/-- The iid Gamma calibration now reduces coverage exclusively to monotone
continuous inversion of the specified candidate CDF. -/
theorem exact_upper_from_inversion
    (hbase : productLaw 2 = volume.withDensity (productPDF (f 0))) (k : ℕ)
    {α θ : ℝ} (hα : 0<α) (hθ : 0<θ) {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1)
    (hInv : ∀ d > 0, StrictMonoOn (G (k+3) d (ell k)) (Ioo 0 1))
    (hCont : ∀ d > 0, ContinuousOn (extendedG (k+3) d (ell k)) (Icc 0 1)) :
    gammaExperiment (k+3) α θ {x | future x ≤ upperPrediction (ell k) p x} = ENNReal.ofReal p := by
  let μ := gammaExperiment (k+3) α θ
  have hn : 0 < (k+3:ℝ) := by positivity
  calc
    _ = μ {x | score (k+1) (augStatistic x) (futureShare x) ≤ p} := by
      apply measure_congr
      filter_upwards [gamma_data_regular (n := k+3) (by omega) hα hθ,
        prediction_score_ae hbase k hα hθ] with x hx hscore
      let d := obsDispersion x
      have hmono : StrictMonoOn (extendedG (k+3) d (ell k)) (Ioo 0 1) := by
        intro a ha b hb hab
        rw [extendedG_eq _ ha,extendedG_eq _ hb]
        exact hInv _ hx.2.2 ha hb hab
      have hroot := exists_unique_quantile hmono (hCont _ hx.2.2)
        (by simp [extendedG]) (by simp [extendedG]) hp
      have hspec := qQuantile_spec hroot.exists
      apply propext
      change future x ≤ upperPrediction (ell k) p x ↔ score (k+1) (augStatistic x) (futureShare x) ≤ p
      rw [hscore,sample_aug_identity (by omega : 0<k+3) hx.1 hx.2.1]
      push_cast
      change _ ↔ G (k+3) d (ell k) (futureShare x) ≤ p
      unfold upperPrediction predictionShare
      push_cast
      rw [multiplier_formula hn]
      unfold futureShare
      rw [← extendedG_eq (ell k) (share_mem hx.1 hx.2.1)]
      exact (quantile_upper_event hmono hx.1 hx.2.1 hspec.1 hspec.2).symm
    _ = _ := iid_gamma_score_pit (k+1) hα hθ ⟨hp.1.le,hp.2⟩
#print axioms exact_upper_from_inversion
end GammaPrediction.Denominator
