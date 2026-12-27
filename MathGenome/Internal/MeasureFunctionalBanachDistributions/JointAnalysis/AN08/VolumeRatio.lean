import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.Bodies
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

open MeasureTheory
namespace JointAnalysis.AN08.John

theorem volume_ball_bounds (n : ℕ) [NeZero n] :
    0 < volume (ball n) ∧ volume (ball n) < ⊤ :=
  ⟨Metric.measure_closedBall_pos volume (0 : Space n) zero_lt_one,
    measure_closedBall_lt_top⟩

variable {n : ℕ}

theorem volume_affine_image [NeZero n] (a : Space n) (A : Space n ≃ₗ[ℝ] Space n) (S : Set (Space n)) :
    volume ((fun x => a + A x) '' S) =
      ENNReal.ofReal |LinearMap.det A.toLinearMap| * volume S := by
  have h : (fun y => a + y) ⁻¹' ((fun x => a + A x) '' S) = A '' S := by
    ext y
    simp only [Set.mem_preimage, Set.mem_image, add_right_inj]
  rw [← measure_preimage_add volume a, h]
  exact volume.addHaar_image_linearMap A.toLinearMap S

theorem affine_image_subset_iff [NeZero n] (a : Space n) (A : Space n ≃ₗ[ℝ] Space n)
    (S T : Set (Space n)) :
    (fun x => a + A x) '' S ⊆ (fun x => a + A x) '' T ↔ S ⊆ T :=
  Set.image_subset_image_iff (fun _ _ h => A.injective (add_left_cancel h))

theorem volume_ellipsoid [NeZero n] (a : Space n) (A : Space n ≃ₗ[ℝ] Space n) :
    volume (ellipsoid a A) = ENNReal.ofReal |LinearMap.det A.toLinearMap| * volume (ball n) :=
  volume_affine_image a A (ball n)

end JointAnalysis.AN08.John
