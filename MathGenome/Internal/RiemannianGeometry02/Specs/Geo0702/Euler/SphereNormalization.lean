import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Integration.ClassicalFormulas
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.OrientedIntegration

noncomputable section

namespace Specs.Geo0702.Euler.SphereNormalization

open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.RegularDomainData _root_.SmoothManifolds.BoundaryData
  _root_.SmoothManifolds.ClassicalData _root_.SmoothManifolds.ClassicalIntegralData
  _root_.SmoothManifolds.ExteriorData _root_.SmoothManifolds.FormPullbackData
  _root_.SmoothManifolds.LocalIntegrationData _root_.SmoothManifolds.ClassicalBoundaryData
open scoped Matrix Nat

/-- The Euclidean unit ball in ordinary coordinates, with the dot-product norm. -/
def closedUnitBall (d : ℕ) : Set (Euclidean d) := {x | x ⬝ᵥ x ≤ 1}

/-- The boundary of the Euclidean unit ball. -/
def unitSphere (d : ℕ) : Set (Euclidean d) := {x | x ⬝ᵥ x = 1}

def angularIntegral (m : ℕ) : ℝ :=
  ∫ t in (0 : ℝ)..1, (2 * t - t ^ 2) ^ (m - 1)

def angularCoefficient (m : ℕ) : ℝ :=
  ((2 * Real.pi) ^ m)⁻¹ * ((2 * m - 1)‼ : ℝ) * angularIntegral m

def AngularIntegral : Prop :=
  ∀ m : ℕ, 1 ≤ m →
    ((2 * m - 1)‼ : ℝ) * angularIntegral m = 2 ^ (m - 1) * ((m - 1)! : ℝ)

/-- Integrate the restriction of the first-slot contraction by the radial
field. DomainGeometry fixes the standard ambient and induced outward-first
orientations, and the image equality identifies the boundary with the sphere. -/
def SphereArea : Prop :=
  ∀ m : ℕ, 1 ≤ m →
    let n := 2 * m - 1
    let D := closedUnitBall (n + 1)
    ∃ (T : SmoothManifold (n + 1) .euclidean (Euclidean (n + 1)))
      (S : SmoothManifold (n + 1) .halfSpace D) (G : DomainGeometry T D S)
      (β : CompactTopForm G.boundary),
      _root_.SmoothManifolds.EmbeddedData.euclideanChart (n + 1) ∈ T.smoothStructure.val ∧
      IsRegularDomain T D S ∧
      Subtype.val '' intrinsicBoundary S = unitSphere (n + 1) ∧
      β.field = pullbackField G.boundary S Subtype.val G.inclusion
        (euclideanFluxForm S (fun p => (G.ambient p).toLinearMap) Subtype.val) ∧
      Specs.Geo06.OrientedIntegration.integralValue G.boundaryOrientation β =
        2 * Real.pi ^ m / ((m - 1)! : ℝ) ∧
      angularCoefficient m *
        Specs.Geo06.OrientedIntegration.integralValue G.boundaryOrientation β = 1

end Specs.Geo0702.Euler.SphereNormalization
