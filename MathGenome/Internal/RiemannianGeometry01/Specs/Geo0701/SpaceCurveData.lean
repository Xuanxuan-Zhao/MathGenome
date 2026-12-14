import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.LinearAlgebra.CrossProduct

/-!
# Data for oriented space curves

The coordinates are taken in a positively oriented orthonormal basis.
Curve functions are total for use with the within-set calculus. On an interval
with nonempty interior, derivatives at included endpoints are within the interval.
-/

open Set
open scoped ContDiff Matrix

namespace Specs.Geo0701.SpaceCurveData

noncomputable section

abbrev Vec3 := Fin 3 → ℝ
abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℝ

/-- An interval with enough points for intrinsic derivatives at every point. -/
def IsDifferentiationInterval (I : Set ℝ) : Prop :=
  I.OrdConnected ∧ (interior I).Nonempty

def SmoothOn (I : Set ℝ) (γ : ℝ → Vec3) : Prop :=
  ContDiffOn ℝ ∞ γ I

/-- A representative of the smooth curve germ underlying a point restriction
at `t`. The point restriction takes its value and differential data from
the representative on `domain`, which may have `t` as an endpoint. -/
structure CurveGermAt (t : ℝ) where
  domain : Set ℝ
  curve : ℝ → Vec3
  isInterval : IsDifferentiationInterval domain
  mem_domain : t ∈ domain
  smooth : SmoothOn domain curve

/-- Euclidean length in the given coordinates. -/
def euclideanLength (v : Vec3) : ℝ :=
  Real.sqrt (dotProduct v v)

/-- The tangent of the unit-speed curve, or the velocity of an arbitrary curve. -/
def tangent (I : Set ℝ) (γ : ℝ → Vec3) : ℝ → Vec3 :=
  derivWithin γ I

def speed (I : Set ℝ) (γ : ℝ → Vec3) (t : ℝ) : ℝ :=
  euclideanLength (tangent I γ t)

def IsRegularOn (I : Set ℝ) (γ : ℝ → Vec3) : Prop :=
  ∀ t ∈ I, 0 < speed I γ t

def IsUnitSpeedOn (I : Set ℝ) (γ : ℝ → Vec3) : Prop :=
  ∀ t ∈ I, speed I γ t = 1

/-- Length from `a` to `b` for `a ≤ b` in the curve interval. The interval
integral gives its signed extension when the endpoints are reversed. -/
def arcLength (I : Set ℝ) (γ : ℝ → Vec3) (a b : ℝ) : ℝ :=
  ∫ t in a..b, speed I γ t

def arcCoordinate (I : Set ℝ) (γ : ℝ → Vec3) (t₀ : ℝ) : ℝ → ℝ :=
  arcLength I γ t₀

def arcLengthInterval (I : Set ℝ) (γ : ℝ → Vec3) (t₀ : ℝ) : Set ℝ :=
  arcCoordinate I γ t₀ '' I

/-- Frenet curvature in unit-speed parameters. -/
def curvature (I : Set ℝ) (γ : ℝ → Vec3) (t : ℝ) : ℝ :=
  euclideanLength (derivWithin (tangent I γ) I t)

/-- Principal normal wherever curvature is positive. -/
def normal (I : Set ℝ) (γ : ℝ → Vec3) (t : ℝ) : Vec3 :=
  (curvature I γ t)⁻¹ • derivWithin (tangent I γ) I t

def binormal (I : Set ℝ) (γ : ℝ → Vec3) (t : ℝ) : Vec3 :=
  crossProduct (tangent I γ t) (normal I γ t)

def torsion (I : Set ℝ) (γ : ℝ → Vec3) (t : ℝ) : ℝ :=
  dotProduct (derivWithin (normal I γ) I t) (binormal I γ t)

def frameOfColumns (T N B : Vec3) : Mat3 :=
  (Matrix.of ![T, N, B])ᵀ

def frenetFrame (I : Set ℝ) (γ : ℝ → Vec3) (t : ℝ) : Mat3 :=
  frameOfColumns (tangent I γ t) (normal I γ t) (binormal I γ t)

/-- The coefficient matrix acting on the right in the Frenet system. -/
def frenetMatrix (κ τ : ℝ) : Mat3 :=
  Matrix.of ![![0, -κ, 0], ![κ, 0, -τ], ![0, τ, 0]]

def IsPositiveOrthonormalFrame (F : Mat3) : Prop :=
  Fᵀ * F = 1 ∧ F.det = 1

def directMotion (U : Mat3) (a x : Vec3) : Vec3 :=
  U *ᵥ x + a

def IsDirectMotion (f : Vec3 → Vec3) : Prop :=
  ∃ U : Mat3, ∃ a : Vec3, IsPositiveOrthonormalFrame U ∧ f = directMotion U a

def DifferentiationIntervalUniqueDiffOn : Prop :=
  ∀ {I : Set ℝ}, IsDifferentiationInterval I → UniqueDiffOn ℝ I


section ExpectedTypes

def Vec3Type := Type
def Mat3Type := Type
def IsDifferentiationIntervalType := Set ℝ → Prop
def SmoothOnType := Set ℝ → (ℝ → Vec3) → Prop
def CurveGermAtType := ℝ → Type
def CurveGermAtValue : ℝ → Type := CurveGermAt
def euclideanLengthType := Vec3 → ℝ
def tangentType := Set ℝ → (ℝ → Vec3) → ℝ → Vec3
def speedType := Set ℝ → (ℝ → Vec3) → ℝ → ℝ
def IsRegularOnType := Set ℝ → (ℝ → Vec3) → Prop
def IsUnitSpeedOnType := Set ℝ → (ℝ → Vec3) → Prop
def arcLengthType := Set ℝ → (ℝ → Vec3) → ℝ → ℝ → ℝ
def arcCoordinateType := Set ℝ → (ℝ → Vec3) → ℝ → ℝ → ℝ
def arcLengthIntervalType := Set ℝ → (ℝ → Vec3) → ℝ → Set ℝ
def curvatureType := Set ℝ → (ℝ → Vec3) → ℝ → ℝ
def normalType := Set ℝ → (ℝ → Vec3) → ℝ → Vec3
def binormalType := Set ℝ → (ℝ → Vec3) → ℝ → Vec3
def torsionType := Set ℝ → (ℝ → Vec3) → ℝ → ℝ
def frameOfColumnsType := Vec3 → Vec3 → Vec3 → Mat3
def frenetFrameType := Set ℝ → (ℝ → Vec3) → ℝ → Mat3
def frenetMatrixType := ℝ → ℝ → Mat3
def IsPositiveOrthonormalFrameType := Mat3 → Prop
def directMotionType := Mat3 → Vec3 → Vec3 → Vec3
def IsDirectMotionType := (Vec3 → Vec3) → Prop

end ExpectedTypes

end

end Specs.Geo0701.SpaceCurveData
