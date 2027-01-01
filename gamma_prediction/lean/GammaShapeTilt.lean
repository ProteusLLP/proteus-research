import GammaCalibration
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace GammaPrediction.Density

/-- Exponential tilting is preserved by a measurable pushforward if the
weight depends only on the image. -/
theorem map_tilt_comp {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (T : A → B) (hT : Measurable T)
    {w : B → ℝ≥0∞} (hw : Measurable w) :
    (μ.withDensity (w ∘ T)).map T = (μ.map T).withDensity w := by
  ext S hS
  rw [Measure.map_apply hT hS, withDensity_apply _ (hT hS), withDensity_apply _ hS]
  rw [← lintegral_indicator (hT hS), ← lintegral_indicator hS,
    lintegral_map (hw.indicator hS) hT]
  congr 1

/-- The shape change from the exponential reference model is additive in
the log-product coordinate. -/
def tiltWeight (lam : ℝ) (t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-lam*t))

theorem measurable_tiltWeight (lam : ℝ) : Measurable (tiltWeight lam) := by
  unfold tiltWeight
  fun_prop

theorem tiltWeight_add (lam s t : ℝ) :
    tiltWeight lam (s+t) = tiltWeight lam s * tiltWeight lam t := by
  unfold tiltWeight
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  congr 2
  ring

/-- A beta share density for arbitrary positive common Gamma shape.
Its normalising factor is that of Beta(α,nα). -/
def shapeSharePDF (n α : ℝ) (q : ℝ) : ℝ≥0∞ :=
  (Ioo (0:ℝ) 1).indicator (fun q => ENNReal.ofReal
    (Real.Gamma ((n+1)*α) / (Real.Gamma α * Real.Gamma (n*α)) *
      (q^(α-1) * (1-q)^(n*α-1)))) q

theorem measurable_shapeSharePDF (n α : ℝ) : Measurable (shapeSharePDF n α) := by
  unfold shapeSharePDF
  apply Measurable.indicator _ measurableSet_Ioo
  fun_prop

def shapeShareConstant (n α : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.Gamma ((n+1)*α) / (Real.Gamma α * Real.Gamma (n*α)) /
    n * Real.exp (logTiltConstant n α))

theorem shapeShare_factor (k : ℕ) (α : ℝ) (hα : 0 < α) (q : ℝ) :
    shapeSharePDF (k+1) α q =
      shapeShareConstant (k+1) α * tiltWeight (α-1) (J (k+1) q) * sharePDF k q := by
  let n : ℝ := k+1
  have hn : 0 < n := by dsimp [n]; positivity
  by_cases hq : q ∈ Ioo (0:ℝ) 1
  · have h := shape_cancellation (n := n) (α := α) (t := J n q) hq
    rw [sub_self,mul_zero,Real.exp_zero,mul_one] at h
    have h' : q^(α-1) * (1-q)^(n*α-1) =
        Real.exp (logTiltConstant n α) * Real.exp (-(α-1)*J n q) * (1-q)^(n-1) := by
      rw [← Real.exp_add]
      convert h using 2 <;> ring
    change shapeSharePDF n α q = shapeShareConstant n α * tiltWeight (α-1) (J n q) * sharePDF k q
    rw [shapeSharePDF, indicator_of_mem hq, h', shapeShareConstant, tiltWeight,
      sharePDF, indicator_of_mem hq, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have he : n-1 = (k:ℝ) := by dsimp [n]; ring
    rw [he, Real.rpow_natCast]
    field_simp [hn.ne']
    dsimp [n]
    ring
  · simp [shapeSharePDF, sharePDF, hq]

/-- Recursive laws obtained by tilting every reference share. No invocation
of a beta-gamma independence theorem is made here. -/
def tiltedShareLaw (lam : ℝ) (k : ℕ) : Measure ℝ :=
  (shareLaw k).withDensity (fun q => tiltWeight lam (J (k+1) q))

def tiltedDispersion (lam : ℝ) : ℕ → Measure ℝ
  | 0 => Measure.dirac 0
  | k+1 => ((tiltedShareLaw lam k).prod (tiltedDispersion lam k)).map
      (fun z => z.2 + J (k+1) z.1)

theorem tiltedDispersion_eq (lam : ℝ) (k : ℕ) :
    tiltedDispersion lam k = (referenceDispersion k).withDensity (tiltWeight lam) := by
  induction k with
  | zero =>
    unfold tiltedDispersion referenceDispersion
    ext S hS
    rw [withDensity_apply _ hS, ← lintegral_indicator hS, lintegral_dirac]
    by_cases h : (0:ℝ) ∈ S <;> simp [tiltWeight,hS,h]
  | succ k ih =>
    let T : ℝ × ℝ → ℝ := fun z => z.2 + J (k+1) z.1
    have hT : Measurable T := measurable_snd.add ((measurableJ _).comp measurable_fst)
    rw [tiltedDispersion, ih, tiltedShareLaw]
    have hw : Measurable (fun q => tiltWeight lam (J ((k:ℝ)+1) q)) :=
      (measurable_tiltWeight lam).comp (measurableJ _)
    rw [prod_withDensity hw (measurable_tiltWeight lam)]
    have he : (fun z : ℝ × ℝ => tiltWeight lam (J (k+1) z.1) * tiltWeight lam z.2) =
        tiltWeight lam ∘ T := by
      funext z
      simp only [Function.comp_apply, T, tiltWeight_add, mul_comm]
    rw [he, map_tilt_comp _ T hT (measurable_tiltWeight lam)]
    rfl

def tiltedJoint (lam : ℝ) (k : ℕ) : Measure (ℝ × ℝ) :=
  ((tiltedShareLaw lam (k+1)).prod (tiltedDispersion lam (k+1))).map
      (fun z => (z.2 + J (k+2) z.1, z.1))

theorem tiltedJoint_eq (lam : ℝ) (k : ℕ) :
    tiltedJoint lam k = (referenceJoint k).withDensity (tiltWeight lam ∘ Prod.fst) := by
  let T : ℝ × ℝ → ℝ × ℝ := fun z => (z.2 + J (k+2) z.1, z.1)
  have hT : Measurable T :=
    (measurable_snd.add ((measurableJ _).comp measurable_fst)).prodMk measurable_fst
  rw [tiltedJoint, tiltedDispersion_eq, tiltedShareLaw]
  have hw : Measurable (fun q => tiltWeight lam (J ((↑(k+1):ℝ)+1) q)) :=
    (measurable_tiltWeight lam).comp (measurableJ _)
  rw [prod_withDensity hw (measurable_tiltWeight lam)]
  have he : (fun z : ℝ × ℝ => tiltWeight lam (J ((↑(k+1):ℝ)+1) z.1) * tiltWeight lam z.2) =
      (tiltWeight lam ∘ Prod.fst) ∘ T := by
    funext z
    simp only [Function.comp_apply, T, tiltWeight_add, mul_comm]
    push_cast
    ring_nf
  rw [he, map_tilt_comp _ T hT ((measurable_tiltWeight lam).comp measurable_fst)]
  rfl

/-- Exact calibration for the recursively tilted law, without any use of
the conjectured decreasing-density identity. -/
theorem recursively_tilted_pit (lam : ℝ) (k : ℕ) {p : ℝ} (hp : p ∈ Ico (0:ℝ) 1) :
    tiltedJoint lam k {z | score k z.1 z.2 ≤ p} =
      ENNReal.ofReal p * tiltedJoint lam k univ := by
  rw [tiltedJoint_eq]
  exact tilted_reference_pit k hp (tiltWeight lam) (measurable_tiltWeight lam)

#print axioms shapeShare_factor
#print axioms tiltedDispersion_eq
#print axioms recursively_tilted_pit
end GammaPrediction.Density
