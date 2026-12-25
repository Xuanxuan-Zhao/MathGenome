import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Affine.Isometry

/-! Standard real conics in orthonormal affine coordinates (GEO-03, C03 and D02). -/

set_option linter.checkUnivs false

namespace JointGeometry.Specs.GEO03

local notation "E₂" => EuclideanSpace ℝ (Fin 2)

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

def TwoAxisLocusType :=
  ∀ {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P], (P ≃ᵃⁱ[ℝ] E₂) → ℝ → ℝ → Set P

def OneAxisLocusType :=
  ∀ {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P], (P ≃ᵃⁱ[ℝ] E₂) → ℝ → Set P

def ConicPredicateType :=
  ∀ {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P], Set P → Prop

def ellipseBoundary (e : P ≃ᵃⁱ[ℝ] E₂) (a b : ℝ) : Set P :=
  {x | (e x 0)^2 / a^2 + (e x 1)^2 / b^2 = 1}

def filledEllipse (e : P ≃ᵃⁱ[ℝ] E₂) (a b : ℝ) : Set P :=
  {x | (e x 0)^2 / a^2 + (e x 1)^2 / b^2 ≤ 1}

def ellipseInterior (e : P ≃ᵃⁱ[ℝ] E₂) (a b : ℝ) : Set P :=
  {x | (e x 0)^2 / a^2 + (e x 1)^2 / b^2 < 1}

def hyperbolaLocus (e : P ≃ᵃⁱ[ℝ] E₂) (a b : ℝ) : Set P :=
  {x | (e x 0)^2 / a^2 - (e x 1)^2 / b^2 = 1}

def parabolaLocus (e : P ≃ᵃⁱ[ℝ] E₂) (p : ℝ) : Set P :=
  {x | (e x 1)^2 = 4 * p * e x 0}

def IsEllipse (s : Set P) : Prop :=
  ∃ (e : P ≃ᵃⁱ[ℝ] E₂) (a b : ℝ), 0 < b ∧ b ≤ a ∧ s = ellipseBoundary e a b

def IsHyperbola (s : Set P) : Prop :=
  ∃ (e : P ≃ᵃⁱ[ℝ] E₂) (a b : ℝ), 0 < a ∧ 0 < b ∧ s = hyperbolaLocus e a b

def IsParabola (s : Set P) : Prop :=
  ∃ (e : P ≃ᵃⁱ[ℝ] E₂) (p : ℝ), 0 < p ∧ s = parabolaLocus e p

def EllipseRegions : Prop :=
  ∀ {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] (e : P ≃ᵃⁱ[ℝ] E₂)
    (a b : ℝ), 0 < b → b ≤ a →
    interior (filledEllipse e a b) = ellipseInterior e a b ∧
    frontier (filledEllipse e a b) = ellipseBoundary e a b ∧
    closure (ellipseInterior e a b) = filledEllipse e a b

def EllipseEqualAxes : Prop :=
  ∀ {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] (e : P ≃ᵃⁱ[ℝ] E₂)
    (r : ℝ), 0 < r →
    ellipseBoundary e r r = Metric.sphere (e.symm 0) r ∧
    filledEllipse e r r = Metric.closedBall (e.symm 0) r ∧
    ellipseInterior e r r = Metric.ball (e.symm 0) r

def CircleIsEllipse : Prop :=
  ∀ {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P], Module.finrank ℝ V = 2 →
    ∀ (c : P) (r : ℝ), 0 < r → IsEllipse (Metric.sphere c r)

end JointGeometry.Specs.GEO03
