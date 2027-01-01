import GammaShapeTilt
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace GammaPrediction.Density

def shapeShareLaw (α : ℝ) (k : ℕ) : Measure ℝ :=
  volume.withDensity (shapeSharePDF (k+1) α)

theorem shapeShareLaw_eq (α : ℝ) (hα : 0 < α) (k : ℕ) :
    shapeShareLaw α k = shapeShareConstant (k+1) α • tiltedShareLaw (α-1) k := by
  have hw : Measurable (fun q => tiltWeight (α-1) (J ((k:ℝ)+1) q)) :=
    (measurable_tiltWeight _).comp (measurableJ _)
  have hprod : Measurable (sharePDF k * (fun q => tiltWeight (α-1) (J ((k:ℝ)+1) q))) :=
    (measurable_sharePDF _).mul hw
  rw [shapeShareLaw, tiltedShareLaw, shareLaw, ← withDensity_mul _ (measurable_sharePDF _) hw,
    ← withDensity_smul _ hprod]
  congr 1
  funext q
  rw [shapeShare_factor k α hα]
  simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
  ac_rfl

/-- Products preserve multiplication by constants; no normalisation
assumption is needed. -/
theorem prod_scale_pair (μ ν : Measure ℝ) [SFinite ν] (c d : ℝ≥0∞) :
    (c • μ).prod (d • ν) = (c*d) • μ.prod ν := by
  ext S hS
  rw [Measure.prod_apply hS, Measure.smul_apply, Measure.prod_apply hS,
    lintegral_smul_measure, smul_eq_mul]
  simp only [Measure.smul_apply, smul_eq_mul]
  rw [lintegral_const_mul _ (measurable_measure_prodMk_left hS), mul_assoc]

def shapeConstantProduct (α : ℝ) : ℕ → ℝ≥0∞
  | 0 => 1
  | k+1 => shapeShareConstant (k+1) α * shapeConstantProduct α k

def shapeDispersion (α : ℝ) : ℕ → Measure ℝ
  | 0 => Measure.dirac 0
  | k+1 => ((shapeShareLaw α k).prod (shapeDispersion α k)).map
      (fun z => z.2 + J (k+1) z.1)

theorem shapeDispersion_eq (α : ℝ) (hα : 0 < α) (k : ℕ) :
    shapeDispersion α k =
      shapeConstantProduct α k • tiltedDispersion (α-1) k := by
  induction k with
  | zero => simp [shapeDispersion, shapeConstantProduct, tiltedDispersion]
  | succ k ih =>
    haveI : SFinite (tiltedDispersion (α-1) k) := by
      rw [tiltedDispersion_eq]
      infer_instance
    rw [shapeDispersion, shapeShareLaw_eq α hα, ih, prod_scale_pair,
      Measure.map_smul, shapeConstantProduct, tiltedDispersion]

def shapeJoint (α : ℝ) (k : ℕ) : Measure (ℝ × ℝ) :=
  ((shapeShareLaw α (k+1)).prod (shapeDispersion α (k+1))).map
    (fun z => (z.2 + J (k+2) z.1,z.1))

theorem shapeJoint_eq (α : ℝ) (hα : 0 < α) (k : ℕ) :
    shapeJoint α k = shapeConstantProduct α (k+2) • tiltedJoint (α-1) k := by
  haveI : SFinite (tiltedDispersion (α-1) (k+1)) := by
    rw [tiltedDispersion_eq]
    infer_instance
  rw [shapeJoint, shapeShareLaw_eq α hα, shapeDispersion_eq α hα, prod_scale_pair,
    Measure.map_smul, show k+2 = (k+1)+1 by omega, shapeConstantProduct]
  rfl

theorem shape_recursive_pit (α : ℝ) (hα : 0 < α) (k : ℕ) {p : ℝ}
    (hp : p ∈ Ico (0:ℝ) 1) :
    shapeJoint α k {z | score k z.1 z.2 ≤ p} =
      ENNReal.ofReal p * shapeJoint α k univ := by
  rw [shapeJoint_eq α hα]
  simp only [Measure.smul_apply, smul_eq_mul]
  rw [recursively_tilted_pit _ _ hp]
  ac_rfl

#print axioms shapeShareLaw_eq
#print axioms shapeDispersion_eq
#print axioms shape_recursive_pit
end GammaPrediction.Density
