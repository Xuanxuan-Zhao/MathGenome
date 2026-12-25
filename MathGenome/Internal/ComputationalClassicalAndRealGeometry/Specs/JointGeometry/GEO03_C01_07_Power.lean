import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_Affine
import Mathlib.Geometry.Euclidean.Sphere.Power

open EuclideanGeometry
open scoped RealInnerProductSpace

namespace JointGeometry.Specs.GEO03

set_option linter.checkUnivs false

/-- The two signed intersection parameters give the circle power. A repeated
parameter is allowed when the line has just one point on the circle. -/
def SignedIntersectionProduct : Prop :=
  ∀ {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P]
    (s : Sphere P) (_hr : 0 < s.radius) (p : P) (u : V) (_hu : ‖u‖ = 1)
    (t₁ t₂ : ℝ),
    t₁ • u +ᵥ p ∈ s → t₂ • u +ᵥ p ∈ s →
    (t₁ ≠ t₂ ∨ ∀ t : ℝ, t • u +ᵥ p ∈ s → t = t₁) →
    t₁ * t₂ = s.power p ∧
      (t₁ = t₂ → dist p (t₁ • u +ᵥ p) ^ 2 = s.power p)

/-- In a Euclidean plane the equal-power locus is a line perpendicular to
the line of centers. It contains the common points and the entire line
through any two distinct common points, hence also their chord. -/
def EqualPowerLine : Prop :=
  ∀ {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P]
    (_hdim : Module.finrank ℝ V = 2) (s s' : Sphere P)
    (_hr : 0 < s.radius) (_hr' : 0 < s'.radius) (_hc : s.center ≠ s'.center),
    ∃ (a : P) (u : V) (hu : u ≠ 0),
      ⟪u, s'.center -ᵥ s.center⟫ = 0 ∧
      {x : P | s.power x = s'.power x} = (line ℝ a u hu : Set P) ∧
      (∀ x : P, x ∈ s → x ∈ s' → x ∈ line ℝ a u hu) ∧
      (∀ A B : P, A ≠ B → A ∈ s → A ∈ s' → B ∈ s → B ∈ s' →
        affineSpan ℝ ({A, B} : Set P) ≤ line ℝ a u hu)

end JointGeometry.Specs.GEO03
