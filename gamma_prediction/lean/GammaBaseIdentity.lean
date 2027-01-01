import GammaBaseEuler
import GammaCompactMoment
import GammaInversionTheorem
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace GammaPrediction.Denominator

/-- Compact moment determinacy gives the exact beta-product representation
of the actual three-observation reference law. -/
theorem base_law_eq_beta_product :
    productLaw 2 = mulLaw (betaLaw (1/3)) (betaLaw (2/3)) := by
  haveI := betaLaw_prob (show 0<(1/3:ℝ) by norm_num)
  haveI := betaLaw_prob (show 0<(2/3:ℝ) by norm_num)
  haveI : IsProbabilityMeasure (mulLaw (betaLaw (1/3)) (betaLaw (2/3))) :=
    isProbabilityMeasure_map (measurable_fst.mul measurable_snd).aemeasurable
  haveI : IsProbabilityMeasure (productLaw 2) := isProbabilityMeasure_map measurable_id.neg.exp.aemeasurable
  apply compact_moment_ext
  · rw [productLaw_two]
    apply mulLaw_support
    · exact (stickLaw_support 1).mono (fun x hx => ⟨hx.1.le,hx.2⟩)
    · exact (stickLaw_support 0).mono (fun x hx => ⟨hx.1.le,hx.2⟩)
  · apply mulLaw_support
    · exact (betaLaw_support (1/3)).mono (fun x hx => ⟨hx.1.le,hx.2.le⟩)
    · exact (betaLaw_support (2/3)).mono (fun x hx => ⟨hx.1.le,hx.2.le⟩)
  · intro j
    rw [actual_moment_formula,beta_moment_formula,actualMoment_eq_betaMoment]

/-- The last density premise of the n≥3 exact coverage theorem is discharged. -/
theorem three_observation_base :
    productLaw 2 = volume.withDensity (productPDF (f 0)) := by
  rw [base_law_eq_beta_product,beta_product_density (by norm_num : 0<(1/3:ℝ))
    (by norm_num : 0<(2/3:ℝ)) (by norm_num : (1/3:ℝ)+2/3=1)]
  rfl

/-- Exact Gamma prediction interval, with both shape and scale unknown,
for every sample of size n ≥ 3. No statistical or analytic bridge assumptions. -/
theorem gamma_exact_upper_three (k : ℕ) {α θ : ℝ} (hα : 0<α) (hθ : 0<θ)
    {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) :
    gammaExperiment (k+3) α θ {x | future x ≤ upperPrediction (ell k) p x} = ENNReal.ofReal p :=
  gamma_exact_upper_n_ge_three three_observation_base k hα hθ hp

#print axioms base_law_eq_beta_product
#print axioms three_observation_base
#print axioms gamma_exact_upper_three
end GammaPrediction.Denominator
