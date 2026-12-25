import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_RealConics
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Ellipse charts and oriented tangent chords for GEO03-D02-05. -/

set_option linter.checkUnivs false

namespace JointGeometry.Specs.GEO03.Poncelet

local notation "E₂" => EuclideanSpace ℝ (Fin 2)

variable {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P]

/-- The affine image of the unit circle under an ellipse chart. -/
def boundary (f : E₂ ≃ᵃ[ℝ] P) : Set P :=
  f.symm ⁻¹' Metric.sphere 0 1

/-- The image of the closed unit disk. -/
def filled (f : E₂ ≃ᵃ[ℝ] P) : Set P :=
  f.symm ⁻¹' Metric.closedBall 0 1

/-- The image of the open unit disk. -/
def inside (f : E₂ ≃ᵃ[ℝ] P) : Set P :=
  f.symm ⁻¹' Metric.ball 0 1

/-- The chart `o` specifies the positive affine coordinates of the plane. -/
def Positive (o : P ≃ᵃ[ℝ] E₂) (f : E₂ ≃ᵃ[ℝ] P) : Prop :=
  0 < LinearMap.det (f.trans o).linear.toLinearMap

/-- The directed chord determinant with test point `c`. -/
def sideDet (o : P ≃ᵃ[ℝ] E₂) (p q c : P) : ℝ :=
  (o q 0 - o p 0) * (o c 1 - o p 1) - (o q 1 - o p 1) * (o c 0 - o p 0)

/-- The tangent at the image of a unit contact vector `u`. -/
def tangentLine (f : E₂ ≃ᵃ[ℝ] P) (u : E₂) : Set P :=
  {x | @inner ℝ E₂ _ u (f.symm x) = 1}

def TangentChord (C : E₂ ≃ᵃ[ℝ] P) (p q : P) : Prop :=
  p ≠ q ∧ ∃ u ∈ Metric.sphere (0 : E₂) 1, p ∈ tangentLine C u ∧ q ∈ tangentLine C u

def StrictlyNested (K C : E₂ ≃ᵃ[ℝ] P) : Prop :=
  filled C ⊆ inside K

def LeftStep (o : P ≃ᵃ[ℝ] E₂) (K C : E₂ ≃ᵃ[ℝ] P) (p q : P) : Prop :=
  p ∈ boundary K ∧ q ∈ boundary K ∧ TangentChord C p q ∧
    ∀ c ∈ inside C, 0 < sideDet o p q c

def RightStep (o : P ≃ᵃ[ℝ] E₂) (K C : E₂ ≃ᵃ[ℝ] P) (p q : P) : Prop :=
  p ∈ boundary K ∧ q ∈ boundary K ∧ TangentChord C p q ∧
    ∀ c ∈ inside C, sideDet o p q c < 0

def TangentLineSupport : Prop :=
  ∀ {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P]
    (f : E₂ ≃ᵃ[ℝ] P) (u : E₂), u ∈ Metric.sphere (0 : E₂) 1 →
    (∀ x ∈ filled f, @inner ℝ E₂ _ u (f.symm x) ≤ 1) ∧
    (∀ x ∈ inside f, @inner ℝ E₂ _ u (f.symm x) < 1) ∧
    tangentLine f u ∩ filled f = {f u}

def EllipseToPositiveChart : Prop :=
  ∀ {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P]
    (o : P ≃ᵃ[ℝ] E₂) (e : P ≃ᵃⁱ[ℝ] E₂) (a b : ℝ), 0 < b → b ≤ a →
    ∃ f : E₂ ≃ᵃ[ℝ] P, Positive o f ∧
      boundary f = ellipseBoundary e a b ∧ filled f = filledEllipse e a b ∧
      inside f = ellipseInterior e a b

def ChartToEllipse : Prop :=
  ∀ {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] (f : E₂ ≃ᵃ[ℝ] P),
    ∃ (e : P ≃ᵃⁱ[ℝ] E₂) (a b : ℝ), 0 < b ∧ b ≤ a ∧
      boundary f = ellipseBoundary e a b ∧ filled f = filledEllipse e a b ∧
      inside f = ellipseInterior e a b

def boundaryType := ∀ {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P],
  (E₂ ≃ᵃ[ℝ] P) → Set P
def filledType := boundaryType
def insideType := boundaryType

def PositiveType := ∀ {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P],
  (P ≃ᵃ[ℝ] E₂) → (E₂ ≃ᵃ[ℝ] P) → Prop

def sideDetType := ∀ {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P],
  (P ≃ᵃ[ℝ] E₂) → P → P → P → ℝ

def tangentLineType := ∀ {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P],
  (E₂ ≃ᵃ[ℝ] P) → E₂ → Set P

def TangentChordType := ∀ {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P],
  (E₂ ≃ᵃ[ℝ] P) → P → P → Prop

def StrictlyNestedType := ∀ {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P],
  (E₂ ≃ᵃ[ℝ] P) → (E₂ ≃ᵃ[ℝ] P) → Prop

def LeftStepType := ∀ {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P],
  (P ≃ᵃ[ℝ] E₂) → (E₂ ≃ᵃ[ℝ] P) → (E₂ ≃ᵃ[ℝ] P) → P → P → Prop
def RightStepType := LeftStepType

end JointGeometry.Specs.GEO03.Poncelet
