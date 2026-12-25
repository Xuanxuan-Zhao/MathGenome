import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_Affine
import Mathlib.Geometry.Euclidean.Inversion.Basic

/-! The points, generalized circles and inversion of the extended Euclidean plane. -/

set_option linter.checkUnivs false

namespace JointGeometry.Specs.GEO03

def ExtendedPlaneType.{u} := Type u → Type u

def extendedPlane : ExtendedPlaneType := Option

def FiniteCircleType :=
  ∀ {P : Type*} [MetricSpace P], P → ∀ r : ℝ, 0 < r → Set (extendedPlane P)

def finiteCircle : FiniteCircleType := by
  intro P _ c r _
  exact Option.some '' Metric.sphere c r

def CompletedLineType :=
  ∀ {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P],
    P → ∀ u : V, u ≠ 0 → Set (extendedPlane P)

def completedLine : CompletedLineType := by
  intro V P _ _ _ a u hu
  exact insert none (Option.some '' (line ℝ a u hu : Set P))

def IsGeneralizedCircleType :=
  ∀ {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P], Set (extendedPlane P) → Prop

def IsGeneralizedCircle : IsGeneralizedCircleType := by
  intro V P _ _ _ _ C
  exact (∃ (c : P) (r : ℝ) (hr : 0 < r), C = finiteCircle c r hr) ∨
    (∃ (a : P) (u : V) (hu : u ≠ 0), C = completedLine a u hu)

def ExtendedInversionType :=
  ∀ {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P],
    P → ∀ ρ : ℝ, 0 < ρ → extendedPlane P → extendedPlane P

noncomputable def extendedInversion : ExtendedInversionType := by
  classical
  intro V P _ _ _ _ O ρ _ x
  exact match x with
  | none => some O
  | some p => if p = O then none else some (((ρ / dist p O) ^ 2) • (p -ᵥ O) +ᵥ O)

end JointGeometry.Specs.GEO03
