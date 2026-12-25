import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_Affine
import Mathlib.Geometry.Euclidean.Inversion.Basic

/-! The extension of the Euclidean plane by one point, with its generalized circles. -/

namespace JointGeometry.GEO03

/-- Finite points are `some p` and the point at infinity is `none`. -/
abbrev extendedPlane (P : Type*) := Option P

section Circles

variable {P : Type*} [MetricSpace P]

/-- A positive-radius Euclidean circle embedded in the extended plane. -/
def finiteCircle (c : P) (r : ℝ) (_hr : 0 < r) : Set (extendedPlane P) :=
  Option.some '' Metric.sphere c r

@[simp]
theorem some_mem_finiteCircle {c p : P} {r : ℝ} (hr : 0 < r) :
    some p ∈ finiteCircle c r hr ↔ dist p c = r := by
  simp [finiteCircle]

@[simp]
theorem none_notMem_finiteCircle (c : P) {r : ℝ} (hr : 0 < r) :
    none ∉ finiteCircle c r hr := by
  simp [finiteCircle]

end Circles

section Lines

variable {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P]

/-- The entire affine line with base point `a` and direction `u`, with infinity adjoined. -/
def completedLine (a : P) (u : V) (hu : u ≠ 0) : Set (extendedPlane P) :=
  insert none (Option.some '' (line ℝ a u hu : Set P))

@[simp]
theorem some_mem_completedLine {a p : P} {u : V} (hu : u ≠ 0) :
    some p ∈ completedLine a u hu ↔ p ∈ line ℝ a u hu := by
  simp [completedLine]

@[simp]
theorem none_mem_completedLine (a : P) {u : V} (hu : u ≠ 0) :
    none ∈ completedLine a u hu := by
  simp [completedLine]

end Lines

section Inversion

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable [MetricSpace P] [NormedAddTorsor V P]

/-- A generalized circle is either a finite circle or a completed line. -/
def IsGeneralizedCircle (C : Set (extendedPlane P)) : Prop :=
  (∃ (c : P) (r : ℝ) (hr : 0 < r), C = finiteCircle c r hr) ∨
    (∃ (a : P) (u : V) (hu : u ≠ 0), C = completedLine a u hu)

/-- Inversion of radius `ρ` about `O`, extended by interchanging `O` and infinity. -/
noncomputable def extendedInversion (O : P) (ρ : ℝ) (_hρ : 0 < ρ) :
    extendedPlane P → extendedPlane P := by
  classical
  exact fun x => match x with
    | none => some O
    | some p => if p = O then none else some (EuclideanGeometry.inversion O ρ p)

@[simp]
theorem extendedInversion_none (O : P) {ρ : ℝ} (hρ : 0 < ρ) :
    extendedInversion O ρ hρ none = some O :=
  rfl

@[simp]
theorem extendedInversion_center (O : P) {ρ : ℝ} (hρ : 0 < ρ) :
    extendedInversion O ρ hρ (some O) = none := by
  simp [extendedInversion]

theorem extendedInversion_some_of_ne {O p : P} {ρ : ℝ} (hρ : 0 < ρ) (hp : p ≠ O) :
    extendedInversion O ρ hρ (some p) = some (EuclideanGeometry.inversion O ρ p) := by
  simp [extendedInversion, hp]

end Inversion

end JointGeometry.GEO03
