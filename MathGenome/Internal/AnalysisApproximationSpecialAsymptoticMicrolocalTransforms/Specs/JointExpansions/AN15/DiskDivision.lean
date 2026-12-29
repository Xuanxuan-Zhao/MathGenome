import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.CStarAlgebra.ContinuousMap

noncomputable section
open Metric Set
namespace JointExpansions.AN15
abbrev Disk (r : ℝ) := ↥(closedBall (0 : ℂ) r)

variable {r : ℝ}

open Classical in
def extendDisk (f : C(Disk r, ℂ)) (z : ℂ) : ℂ :=
  if hz : z ∈ closedBall (0 : ℂ) r then f ⟨z,hz⟩ else 0

theorem extendDisk_eq (f : C(Disk r, ℂ)) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) r) :
    extendDisk f z = f ⟨z,hz⟩ := dite_eq_left hz

def diskAlgebra (r : ℝ) : Subalgebra ℂ C(Disk r, ℂ) where
  carrier := {f | DifferentiableOn ℂ (extendDisk f) (ball 0 r)}
  algebraMap_mem' c := by
    apply (differentiableOn_const c).congr
    intro z hz
    rw [extendDisk_eq _ (ball_subset_closedBall hz)]
    rfl
  add_mem' := by
    intro f g hf hg
    apply (DifferentiableOn.add hf hg).congr
    intro z hz
    simp only [extendDisk_eq _ (ball_subset_closedBall hz), Pi.add_apply, ContinuousMap.add_apply]
  mul_mem' := by
    intro f g hf hg
    apply (DifferentiableOn.mul hf hg).congr
    intro z hz
    simp only [extendDisk_eq _ (ball_subset_closedBall hz), Pi.mul_apply, ContinuousMap.mul_apply]

abbrev DiskAlg (r : ℝ) := ↥(diskAlgebra r)

def DiskDivisionSpec : Prop :=
  ∀ {r : ℝ}, 0 < r → CompleteSpace (DiskAlg r) ∧
    ∃ L : (ℂ × ℂ × DiskAlg r) ≃L[ℂ] DiskAlg r,
      (∀ a q h (z : Disk r), (L (a,q,h)).val z = a - q*z.val + z.val^2 * h.val z) ∧
      ∀ G : DiskAlg r, let x := L.symm G
        x.1 = extendDisk G.val 0 ∧ x.2.1 = -deriv (extendDisk G.val) 0 ∧
        ‖x.2.1‖ ≤ ‖G‖ / r ∧ ‖x.2.2‖ ≤ 3 * ‖G‖ / r^2 ∧
        ‖x.1‖ + ‖x.2.1‖ + ‖x.2.2‖ ≤ (1 + 1/r + 3/r^2) * ‖G‖
end JointExpansions.AN15
