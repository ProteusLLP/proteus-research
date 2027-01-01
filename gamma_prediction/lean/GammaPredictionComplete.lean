import GammaTwoInversion
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace GammaPrediction.Denominator

/-- The pointwise past-dispersion density, for all sample sizes at least two. -/
def pastDensity (n : ℕ) : ℝ → ℝ :=
  if n = 2 then ellTwo else ell (n-3)

theorem gamma_exact_upper_all {n : ℕ} (hn : 2≤n) {α θ : ℝ}
    (hα : 0<α) (hθ : 0<θ) {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) :
    gammaExperiment n α θ {x | future x ≤ upperPrediction (pastDensity n) p x} = ENNReal.ofReal p := by
  by_cases h : n=2
  · subst n
    simpa [pastDensity] using gamma_exact_upper_two hα hθ hp
  · obtain ⟨k,rfl⟩ : ∃ k : ℕ, n=k+3 := ⟨n-3,by omega⟩
    simpa [pastDensity,show k+3 ≠ 2 by omega] using gamma_exact_upper_three k hα hθ hp

theorem inversion_unique_all {n : ℕ} (hn : 2≤n) {d p : ℝ} (hd : 0<d) (hp : p ∈ Ioo (0:ℝ) 1) :
    ∃! q : ℝ, q ∈ Ioo 0 1 ∧ extendedG n d (pastDensity n) q = p := by
  by_cases h : n=2
  · subst n
    simp only [pastDensity,if_pos rfl,Nat.cast_ofNat]
    apply exists_unique_quantile _ (twoInversion hd).2 (by simp [extendedG]) (by simp [extendedG]) hp
    intro a ha b hb hab
    rw [extendedG_eq _ ha,extendedG_eq _ hb]
    exact (twoInversion hd).1 ha hb hab
  · obtain ⟨k,rfl⟩ : ∃ k : ℕ, n=k+3 := ⟨n-3,by omega⟩
    simpa [pastDensity,show k+3 ≠ 2 by omega] using inversion_unique k hd hp

theorem predictionShare_unique_all {n : ℕ} (hn : 2≤n) {d p : ℝ} (hd : 0<d) (hp : p ∈ Ioo (0:ℝ) 1) :
    predictionShare n d (pastDensity n) p ∈ Ioo 0 1 ∧
      G n d (pastDensity n) (predictionShare n d (pastDensity n) p) = p := by
  have hs := qQuantile_spec (inversion_unique_all hn hd hp).exists
  exact ⟨hs.1,(extendedG_eq _ hs.1).symm.trans hs.2⟩

#print axioms gamma_exact_upper_all
#print axioms inversion_unique_all
#print axioms predictionShare_unique_all
end GammaPrediction.Denominator
