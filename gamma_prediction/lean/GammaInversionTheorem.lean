import GammaInversionContinuity
import GammaInversionCoverage
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace GammaPrediction.Denominator

/-- A unique interior share quantile exists for every positive observed
dispersion and every interior probability, for all n ≥ 3. No distributional
assumption or base-density identity is needed for this analytic statement. -/
theorem inversion_unique (k : ℕ) {d p : ℝ} (hd : 0<d) (hp : p ∈ Ioo (0:ℝ) 1) :
    ∃! q : ℝ, q ∈ Ioo 0 1 ∧ extendedG (k+3) d (ell k) q = p := by
  apply exists_unique_quantile _ (extendedG_continuousOn k hd) (by simp [extendedG]) (by simp [extendedG]) hp
  intro a ha b hb hab
  rw [extendedG_eq _ ha,extendedG_eq _ hb]
  exact G_strictMono k hd ha hb hab

/-- With the one remaining reference base identity, the exact one-sided
prediction-interval theorem for every n ≥ 3 has no analytic bridge hypotheses. -/
theorem gamma_exact_upper_n_ge_three
    (hbase : productLaw 2 = volume.withDensity (productPDF (f 0))) (k : ℕ)
    {α θ : ℝ} (hα : 0<α) (hθ : 0<θ) {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) :
    gammaExperiment (k+3) α θ {x | future x ≤ upperPrediction (ell k) p x} = ENNReal.ofReal p :=
  exact_upper_from_inversion hbase k hα hθ hp (fun _ hd => G_strictMono k hd)
    (fun _ hd => extendedG_continuousOn k hd)

theorem predictionShare_unique (k : ℕ) {d p : ℝ} (hd : 0<d) (hp : p ∈ Ioo (0:ℝ) 1) :
    predictionShare (k+3) d (ell k) p ∈ Ioo 0 1 ∧
      G (k+3) d (ell k) (predictionShare (k+3) d (ell k) p) = p := by
  have hs := qQuantile_spec (inversion_unique k hd hp).exists
  exact ⟨hs.1,(extendedG_eq _ hs.1).symm.trans hs.2⟩

#print axioms inversion_unique
#print axioms gamma_exact_upper_n_ge_three
#print axioms predictionShare_unique
end GammaPrediction.Denominator
