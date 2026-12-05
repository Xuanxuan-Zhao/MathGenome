import MathGenome.Internal.HarmonicAnalysis01.AN06.Geometry.Cubes
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open MeasureTheory Set WithLp
open scoped ENNReal

namespace AN06.Geometry

variable {d : ℕ}

/-- The strict coordinate box with the same center and side length as the cube. -/
def openCubeSet (Q : Cube d) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, |x i - Q.1 i| < (Q.2 : ℝ) / 2}

private noncomputable def lowerEndpoint (Q : Cube d) (i : Fin d) : ℝ := Q.1 i - (Q.2 : ℝ) / 2

private noncomputable def upperEndpoint (Q : Cube d) (i : Fin d) : ℝ := Q.1 i + (Q.2 : ℝ) / 2

/-- The coordinate flag selects the included endpoint, with true for the lower endpoint. -/
def halfOpenCubeSet (Q : Cube d) (lower : Fin d → Bool) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i,
    x i ∈ if lower i then Ico (lowerEndpoint Q i) (upperEndpoint Q i)
      else Ioc (lowerEndpoint Q i) (upperEndpoint Q i)}

/-- Concentric dilation by a positive real factor. -/
def cubeDilate (t : ℝ) (ht : 0 < t) (Q : Cube d) : Cube d :=
  (Q.1, ⟨t * (Q.2 : ℝ), mul_pos ht Q.2.property⟩)

private theorem cubeSet_eq_preimage (Q : Cube d) :
    cubeSet Q = ofLp ⁻¹' (univ.pi fun i => Icc (lowerEndpoint Q i) (upperEndpoint Q i)) := by
  ext x
  simp only [cubeSet, mem_ofPred_eq, mem_preimage, mem_univ_pi]
  refine forall_congr' fun i => ?_
  rw [abs_sub_comm]
  exact mem_Icc_iff_abs_le

private theorem openCubeSet_eq_preimage (Q : Cube d) :
    openCubeSet Q = ofLp ⁻¹' (univ.pi fun i => Ioo (lowerEndpoint Q i) (upperEndpoint Q i)) := by
  ext x
  simp only [openCubeSet, mem_ofPred_eq, mem_preimage, mem_univ_pi]
  refine forall_congr' fun i => ?_
  change |x i - Q.1 i| < (Q.2 : ℝ) / 2 ↔
    x i ∈ Ioo (lowerEndpoint Q i) (upperEndpoint Q i)
  rw [lowerEndpoint, upperEndpoint, ← Real.ball_eq_Ioo, Metric.mem_ball, Real.dist_eq]

theorem isCompact_cubeSet (Q : Cube d) : IsCompact (cubeSet Q) := by
  rw [cubeSet_eq_preimage]
  exact (PiLp.homeomorph 2 (fun _ : Fin d => ℝ)).isCompact_preimage.mpr
    (isCompact_univ_pi fun _ => isCompact_Icc)

theorem measurableSet_cubeSet (Q : Cube d) : MeasurableSet (cubeSet Q) :=
  (isCompact_cubeSet Q).isClosed.measurableSet

theorem interior_cubeSet (Q : Cube d) : interior (cubeSet Q) = openCubeSet Q := by
  rw [cubeSet_eq_preimage, openCubeSet_eq_preimage]
  change interior ((PiLp.homeomorph 2 (fun _ : Fin d => ℝ)) ⁻¹' _) =
    (PiLp.homeomorph 2 (fun _ : Fin d => ℝ)) ⁻¹' _
  rw [← Homeomorph.preimage_interior, interior_pi_set finite_univ]
  simp only [interior_Icc]

theorem volume_frontier_cubeSet (Q : Cube d) : volume (frontier (cubeSet Q)) = 0 := by
  have hopen : openCubeSet Q =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin d)))] cubeSet Q := by
    rw [openCubeSet_eq_preimage, cubeSet_eq_preimage, pi_univ_Icc]
    exact (PiLp.volume_preserving_ofLp (Fin d)).quasiMeasurePreserving.preimage_ae_eq
      Measure.univ_pi_Ioo_ae_eq_Icc
  rw [frontier, (isCompact_cubeSet Q).isClosed.closure_eq, interior_cubeSet]
  exact ae_le_set.mp hopen.symm.le

theorem volume_cubeSet (Q : Cube d) : volume (cubeSet Q) = (ENNReal.ofReal Q.2) ^ d := by
  rw [cubeSet_eq_preimage]
  change volume ((MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹' _) = _
  rw [(EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).measure_preimage_equiv,
    pi_univ_Icc, Real.volume_Icc_pi]
  have hlength (i : Fin d) : upperEndpoint Q i - lowerEndpoint Q i = (Q.2 : ℝ) := by
    unfold upperEndpoint lowerEndpoint
    ring
  simp [hlength]

theorem volume_cubeDilate (t : ℝ) (ht : 0 < t) (Q : Cube d) :
    volume (cubeSet (cubeDilate t ht Q)) = (ENNReal.ofReal t) ^ d * volume (cubeSet Q) := by
  rw [volume_cubeSet, volume_cubeSet]
  change (ENNReal.ofReal (t * (Q.2 : ℝ))) ^ d = _
  rw [ENNReal.ofReal_mul ht.le, mul_pow]

theorem halfOpenCubeSet_ae_eq (Q : Cube d) (lower : Fin d → Bool) :
    halfOpenCubeSet Q lower =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin d)))] cubeSet Q := by
  have hbox : halfOpenCubeSet Q lower = ofLp ⁻¹' (univ.pi fun i =>
      if lower i then Ico (lowerEndpoint Q i) (upperEndpoint Q i)
      else Ioc (lowerEndpoint Q i) (upperEndpoint Q i)) := by
    ext x
    simp only [halfOpenCubeSet, mem_ofPred_eq, mem_preimage, mem_univ_pi]
  rw [hbox, cubeSet_eq_preimage]
  apply (PiLp.volume_preserving_ofLp (Fin d)).quasiMeasurePreserving.preimage_ae_eq
  apply Measure.ae_eq_set_pi
  intro i _
  cases h : lower i
  · simpa only [h, Bool.false_eq_true, ite_false] using
      (Ioc_ae_eq_Icc (μ := volume) (a := lowerEndpoint Q i) (b := upperEndpoint Q i))
  · simpa only [h, ite_true] using
      (Ico_ae_eq_Icc (μ := volume) (a := lowerEndpoint Q i) (b := upperEndpoint Q i))

theorem volume_halfOpenCubeSet (Q : Cube d) (lower : Fin d → Bool) :
    volume (halfOpenCubeSet Q lower) = volume (cubeSet Q) :=
  measure_congr (halfOpenCubeSet_ae_eq Q lower)

theorem integral_halfOpenCubeSet (Q : Cube d) (lower : Fin d → Bool)
    (f : EuclideanSpace ℝ (Fin d) → ℂ) :
    (∫ x in halfOpenCubeSet Q lower, f x) = ∫ x in cubeSet Q, f x :=
  setIntegral_congr_set (halfOpenCubeSet_ae_eq Q lower)

theorem lintegral_halfOpenCubeSet (Q : Cube d) (lower : Fin d → Bool)
    (f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) :
    (∫⁻ x in halfOpenCubeSet Q lower, f x) = ∫⁻ x in cubeSet Q, f x :=
  setLIntegral_congr (halfOpenCubeSet_ae_eq Q lower)

end AN06.Geometry
