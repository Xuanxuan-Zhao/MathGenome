import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Oscillatory.GraphExtension
import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.PartIV.HausdorffGraphArea
import Mathlib.LinearAlgebra.Determinant

/-! Tomas–Stein restriction for hypersurfaces of nonzero Gaussian curvature.
The ambient dimension is written as `d + 1`, with `0 < d`. -/

open MeasureTheory Set
open scoped ENNReal ContDiff

namespace Specs.FourierAN06.Oscillatory

open Specs.AN06.Fourier Specs.AN06.Oscillation Specs.AN06.Restriction.GraphDispersion
open ExpandedFA.HausdorffGraphArea (graphMap graphJacobian)

noncomputable section

/-- A graph in orthonormal affine coordinates, agreeing with the hypersurface
on an open ambient neighborhood. -/
structure HypersurfaceChart (d : ℕ) (S : Set (Euclidean (d + 1))) where
  frame : Euclidean (d + 1) ≃ₗᵢ[ℝ] Euclidean (d + 1)
  origin : Euclidean (d + 1)
  domain : Set (Euclidean d)
  height : Euclidean d → ℝ
  isOpen_domain : IsOpen domain
  smooth_height : ContDiffOn ℝ ∞ height domain
  neighborhood : Set (Euclidean (d + 1))
  isOpen_neighborhood : IsOpen neighborhood
  graph_eq : (fun u => frame (graphMap height u) + origin) '' domain = S ∩ neighborhood

def HypersurfaceChart.point {d : ℕ} {S : Set (Euclidean (d + 1))}
    (G : HypersurfaceChart d S) (u : Euclidean d) : Euclidean (d + 1) :=
  G.frame (graphMap G.height u) + G.origin

def IsSmoothHypersurface {d : ℕ} (S : Set (Euclidean (d + 1))) : Prop :=
  ∀ y ∈ S, ∃ (G : HypersurfaceChart d S) (u : Euclidean d), u ∈ G.domain ∧ G.point u = y

/-- The graph shape operator for the normal pointing toward increasing height.
In horizontal coordinates it is the inverse of the first fundamental form
applied to the Hessian divided by the length of the unnormalized normal. -/
def HypersurfaceChart.shapeOperator {d : ℕ} {S : Set (Euclidean (d + 1))}
    (G : HypersurfaceChart d S) (u : Euclidean d) : Euclidean d →L[ℝ] Euclidean d :=
  let v := gradientWithin G.height G.domain u
  let invMetric := ContinuousLinearMap.id ℝ (Euclidean d) -
    (1 + ‖v‖ ^ 2)⁻¹ • InnerProductSpace.rankOne ℝ v v
  (Real.sqrt (1 + ‖v‖ ^ 2))⁻¹ •
    invMetric.comp (fderivWithin ℝ (gradientWithin G.height G.domain) G.domain u)

/-- Nonvanishing of the determinant of the shape operator at a graph point. -/
def HasNonzeroGaussianCurvature {d : ℕ} (S : Set (Euclidean (d + 1)))
    (y : Euclidean (d + 1)) : Prop :=
  ∃ (G : HypersurfaceChart d S) (u : Euclidean d), u ∈ G.domain ∧ G.point u = y ∧
    (G.shapeOperator u).toLinearMap.det ≠ 0

/-- Extend an intrinsic real-valued function by zero off the hypersurface. -/
def extendWeight {d : ℕ} {S : Set (Euclidean (d + 1))} (b : S → ℝ)
    (y : Euclidean (d + 1)) : ℝ := by
  classical exact if hy : y ∈ S then b ⟨y, hy⟩ else 0

/-- Smoothness of an intrinsic function tested on local graph parametrizations. -/
def SmoothHypersurfaceWeight {d : ℕ} {S : Set (Euclidean (d + 1))} (b : S → ℝ) : Prop :=
  ∀ G : HypersurfaceChart d S, ContDiffOn ℝ ∞ (extendWeight b ∘ G.point) G.domain

/-- Hausdorff area in dimension `d`, with the normalization agreeing with
Lebesgue measure on a Euclidean `d`-plane. -/
def hypersurfaceArea {d : ℕ} (S : Set (Euclidean (d + 1))) :
    Measure (Euclidean (d + 1)) :=
  (volume (Metric.ball (0 : Euclidean d) (1 / 2 : ℝ)) •
    (Measure.hausdorffMeasure (d : ℝ) : Measure (Euclidean (d + 1)))).restrict S

/-- The weighted area, regarded as a measure on ambient frequency space. -/
def weightedHypersurfaceArea {d : ℕ} {S : Set (Euclidean (d + 1))} (b : S → ℝ) :
    Measure (Euclidean (d + 1)) :=
  (hypersurfaceArea S).withDensity (fun y => ENNReal.ofReal (extendWeight b y))

/-- Restriction of the Fourier transform measured in the given surface measure. -/
def HasTomasSteinBound {d : ℕ} (μ : Measure (Euclidean (d + 1))) : Prop :=
  ∀ p : ℝ≥0∞, 1 ≤ p → p ≤ graphInputExponent d →
    ∃ C : ℝ, 0 < C ∧ ∀ F : Schwartz (d + 1),
      MemLp (integralFourier F) 2 μ ∧
      (eLpNorm (integralFourier F) 2 μ).toReal ≤ C * (eLpNorm F p volume).toReal

def weightedCurvedRestrictionType : Prop :=
  ∀ {d : ℕ} {S : Set (Euclidean (d + 1))}, 0 < d → IsSmoothHypersurface S →
    ∀ b : S → ℝ, (∀ y, 0 ≤ b y) → SmoothHypersurfaceWeight b → HasCompactSupport b →
    (∀ y ∈ tsupport b, HasNonzeroGaussianCurvature S y.val) →
      HasTomasSteinBound (weightedHypersurfaceArea b)

def compactCurvedRestrictionType : Prop :=
  ∀ {d : ℕ} {S : Set (Euclidean (d + 1))}, 0 < d → IsSmoothHypersurface S →
    IsCompact S → (∀ y ∈ S, HasNonzeroGaussianCurvature S y) →
      HasTomasSteinBound (hypersurfaceArea S)

end
end Specs.FourierAN06.Oscillatory
