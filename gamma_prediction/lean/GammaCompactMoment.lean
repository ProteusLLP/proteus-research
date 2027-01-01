import GammaProductIdentification
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace GammaPrediction.Denominator

/-- Compact moment determinacy, proved by real polynomial density.
The measures are transported to the compact interval subtype so the
uniform norm of continuous functions controls integration. -/
theorem compact_moment_ext {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1) (hν : ∀ᵐ x ∂ν, x ∈ Icc (0:ℝ) 1)
    (hmom : ∀ j : ℕ, (∫ x, x^j ∂μ) = ∫ x, x^j ∂ν) : μ = ν := by
  let S := Icc (0:ℝ) 1
  let μ' : Measure S := μ.comap Subtype.val
  let ν' : Measure S := ν.comap Subtype.val
  letI : CompactSpace S := isCompact_iff_compactSpace.mp isCompact_Icc
  have hμ' : μ'.map Subtype.val = μ := by
    rw [show μ'.map Subtype.val = μ.restrict S from map_comap_subtype_coe measurableSet_Icc μ,
      Measure.restrict_eq_self_of_ae_mem hμ]
  have hν' : ν'.map Subtype.val = ν := by
    rw [show ν'.map Subtype.val = ν.restrict S from map_comap_subtype_coe measurableSet_Icc ν,
      Measure.restrict_eq_self_of_ae_mem hν]
  have h := fun j : ℕ => hmom j
  have hpow (j : ℕ) : (∫ x : S, (x:ℝ)^j ∂μ') = ∫ x : S, (x:ℝ)^j ∂ν' := by
    rw [← hμ',← hν'] at h
    simpa only [(MeasurableEmbedding.subtype_coe (s := S) measurableSet_Icc).integral_map] using h j
  letI : IsFiniteMeasure μ' := MeasureTheory.IsFiniteMeasure_comap _
  letI : IsFiniteMeasure ν' := MeasureTheory.IsFiniteMeasure_comap _
  have hi (ρ : Measure S) [IsFiniteMeasure ρ] (g : C(S,ℝ)) : Integrable g ρ := by
    apply (integrable_const ‖g‖).mono' g.continuous.measurable.aestronglyMeasurable
    exact Eventually.of_forall g.norm_coe_le_norm
  let M := fun (ρ : Measure S) (g : C(S,ℝ)) => ∫ x, g x ∂ρ
  have hc (ρ : Measure S) [IsFiniteMeasure ρ] : Continuous (M ρ) := by
    apply (show LipschitzWith ⟨ρ.real univ,ENNReal.toReal_nonneg⟩ (M ρ) from ?_).continuous
    rw [lipschitzWith_iff_dist_le_mul]
    intro g h
    rw [Real.dist_eq,dist_eq_norm]
    change ‖M ρ g-M ρ h‖ ≤ ρ.real univ * ‖g-h‖
    unfold M
    rw [← integral_sub (hi ρ g) (hi ρ h),mul_comm]
    exact norm_integral_le_of_norm_le_const (Eventually.of_forall (g-h).norm_coe_le_norm)
  have hp (p : Polynomial ℝ) : M μ' (Polynomial.toContinuousMapOnAlgHom S p) =
      M ν' (Polynomial.toContinuousMapOnAlgHom S p) := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add]
      unfold M at *
      simp only [ContinuousMap.add_apply]
      rw [integral_add (hi μ' _) (hi μ' _),integral_add (hi ν' _) (hi ν' _),hp,hq]
    | monomial j a =>
      unfold M
      simp only [Polynomial.toContinuousMapOnAlgHom_apply,Polynomial.toContinuousMapOn_apply,
        Polynomial.toContinuousMap_apply,Polynomial.eval_monomial]
      rw [integral_const_mul,integral_const_mul,hpow]
  have hclosed : IsClosed {g : C(S,ℝ) | M μ' g = M ν' g} := isClosed_eq (hc μ') (hc ν')
  have hincl : (polynomialFunctions S : Set C(S,ℝ)) ⊆ {g : C(S,ℝ) | M μ' g = M ν' g} := by
    rw [polynomialFunctions_coe]
    rintro g ⟨p,rfl⟩
    exact hp p
  have hall : ∀ g : C(S,ℝ), M μ' g = M ν' g := by
    intro g
    have hh := closure_minimal hincl hclosed
    have hcl : closure (polynomialFunctions S : Set C(S,ℝ)) = univ := by
      rw [← Subalgebra.topologicalClosure_coe,polynomialFunctions.topologicalClosure]
      rfl
    rw [hcl] at hh
    exact hh (mem_univ g)
  have he : μ' = ν' := by
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro g
    exact hall (g.toContinuousMap)
  rw [← hμ',← hν',he]
#print axioms compact_moment_ext
end GammaPrediction.Denominator
