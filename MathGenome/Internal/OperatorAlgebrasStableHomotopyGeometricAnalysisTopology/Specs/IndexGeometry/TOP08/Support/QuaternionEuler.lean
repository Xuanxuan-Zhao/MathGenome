import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.Normed.Field.UnitBall
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Topology.VectorBundle.Basic
import Mathlib.LinearAlgebra.Determinant

noncomputable section
open scoped Quaternion ContDiff
namespace IndexGeometry.TOP08.QuaternionClutch

abbrev S3 := ↥(Metric.sphere (0 : ℍ) 1)
abbrev S4 := {p : ℍ × ℝ // ‖p.1‖ ^ 2 + p.2 ^ 2 = 1}
abbrev Core := VectorBundleCore ℝ S4 ℍ Bool

def rim (u : S3) : S4 :=
  ⟨(u.val, 0), by simp [mem_sphere_zero_iff_norm.mp u.property]⟩

/-- The south chart is the second one. Its oriented disk has the standard
quaternion coordinates, so its outward boundary is parametrized by rim. -/
def patch (i : Bool) : Set S4 :=
  {x | x.val.1 ≠ 0 ∨ if i then x.val.2 < 0 else 0 < x.val.2}

def action (h j : ℤ) (u v : ℍ) := u ^ h * v * u ^ j

/-- Ambient smoothness on the punctured horizontal space gives smooth
changes of frame on the open overlap of the two charts. -/
def Presents (E : Core) (h j : ℤ) : Prop :=
  E.baseSet = patch ∧ Module.finrank ℝ ℍ = 4 ∧
  (∀ u : S3, ∀ v, E.coordChange false true (rim u) v = action h j u.val v) ∧
  ∀ i k, (∃ F : ℍ × ℍ → ℍ, (∀ p, p.1 ≠ 0 → ContDiffAt ℝ ∞ F p) ∧
    ∀ x ∈ patch i ∩ patch k, ∀ v, E.coordChange i k x v = F (x.val.1, v)) ∧
    ∀ x ∈ patch i ∩ patch k,
      (∀ v, ‖E.coordChange i k x v‖ = ‖v‖) ∧
      0 < LinearMap.det (E.coordChange i k x).toLinearMap

abbrev Cube3 := ↥(GenLoop (Fin 3) S3 1)
def cls (a : Cube3) : HomotopyGroup (Fin 3) S3 1 := Quotient.mk _ a

/-- Degree via the induced endomorphism of π₃(S³), written multiplicatively. -/
def HasDegree (f : S3 → S3) (d : ℤ) : Prop :=
  Continuous f ∧ f 1 = 1 ∧ ∀ a : Cube3, ∃ b : Cube3,
    (∀ t, b t = f (a t)) ∧ cls b = cls a ^ d

/-- Primary Euler obstruction on the single relative four-cell. In the first
chart a based unit section is a disk map. Read its restriction in the second
frame, with the same outward sphere coordinates as in the fiber. -/
abbrev Disk := ↥(Metric.closedBall (0 : ℍ) 1)
def edge (u : S3) : Disk :=
  ⟨u.val, Metric.sphere_subset_closedBall u.property⟩

def EulerNumber (E : Core) (d : ℤ) : Prop :=
  ∀ s : C(Disk, S3), s (edge 1) = 1 →
    ∃ f : S3 → S3, (∀ u, (f u).val = E.coordChange false true (rim u) (s (edge u)).val) ∧
      HasDegree f d

def quaternionEulerSpec : Prop :=
  ∀ h j : ℤ, ∃ E : Core, Presents E h j ∧ EulerNumber E (h+j) ∧
    (∀ u : S3, E.coordChange false true (rim u) 1 = (u ^ (h+j)).val) ∧
    HasDegree (fun u => u ^ (h+j)) (h+j)

end IndexGeometry.TOP08.QuaternionClutch
