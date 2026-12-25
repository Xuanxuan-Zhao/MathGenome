import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_GeneralizedCircles
import Mathlib.Geometry.Euclidean.Inversion.Calculus

/-! Circle inversion, distance and tangent angles (GEO03-C06-04). -/

namespace JointGeometry.Specs.GEO03

open EuclideanGeometry Submodule

set_option linter.checkUnivs false

/-- Inversion on the extended plane and its action on generalized circles. -/
def CircleInversionOnExtendedPlane : Prop :=
  ∀ {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] [Fact (Module.finrank ℝ V = 2)]
    (O : P) (ρ : ℝ) (hρ : 0 < ρ),
    let I := extendedInversion O ρ hρ
    Function.Involutive I ∧
    I none = some O ∧ I (some O) = none ∧
    (∀ x : P, x ≠ O → I (some x) = some (inversion O ρ x)) ∧
    (∀ C : Set (extendedPlane P), IsGeneralizedCircle (I '' C) ↔ IsGeneralizedCircle C) ∧
    (∀ (m : P) (r : ℝ) (hr : 0 < r), some O ∈ finiteCircle m r hr →
      ∃ (p : P) (u : V) (hu : u ≠ 0),
        I '' finiteCircle m r hr = completedLine p u hu ∧ some O ∉ completedLine p u hu) ∧
    (∀ (p : P) (u : V) (hu : u ≠ 0), some O ∉ completedLine p u hu →
      ∃ (m : P) (r : ℝ) (hr : 0 < r),
        I '' completedLine p u hu = finiteCircle m r hr ∧ some O ∈ finiteCircle m r hr) ∧
    (∀ (p : P) (u : V) (hu : u ≠ 0), some O ∈ completedLine p u hu →
      I '' completedLine p u hu = completedLine p u hu)

/-- The distance formula for two finite points off the center. -/
def CircleInversionDistance : Prop :=
  ∀ {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] [Fact (Module.finrank ℝ V = 2)]
    (O : P) (ρ : ℝ), 0 < ρ → ∀ x y : P, x ≠ O → y ≠ O →
    dist (inversion O ρ x) (inversion O ρ y) =
      ρ ^ 2 * dist x y / (dist x O * dist y O)

/-- In coordinates centered at `O`, the derivative is a positive multiple of reflection
in the line perpendicular to the radius. It preserves ordinary angles and negates
oriented angles between tangent rays, with oriented angles valued in `Real.Angle`. -/
def CircleInversionDifferential : Prop :=
  ∀ {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] [Fact (Module.finrank ℝ V = 2)]
    (o : Orientation ℝ V (Fin 2)) (O : P) (ρ : ℝ), 0 < ρ → ∀ x : P, x ≠ O →
    let z : V := x -ᵥ O
    let s := ρ ^ 2 / ‖z‖ ^ 2
    let D : V →L[ℝ] V := s • ((ℝ ∙ z)ᗮ.reflection : V →L[ℝ] V)
    0 < s ∧ HasFDerivAt (fun v : V => inversion O ρ (v +ᵥ O) -ᵥ O) D z ∧
    ∀ u v : V, u ≠ 0 → v ≠ 0 →
      D u ≠ 0 ∧ D v ≠ 0 ∧
      InnerProductGeometry.angle (D u) (D v) = InnerProductGeometry.angle u v ∧
      o.oangle (D u) (D v) = -o.oangle u v

end JointGeometry.Specs.GEO03
