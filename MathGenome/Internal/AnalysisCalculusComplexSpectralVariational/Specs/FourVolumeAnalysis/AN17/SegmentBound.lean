import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

open Metric
open scoped RealInnerProductSpace NNReal

/-- Endpoints suffice for containment since the open ball is convex. -/
def Specs.FourVolumeAnalysis.AN17.segmentBound : Prop :=
  ∀ {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x y d : EuclideanSpace ℝ (Fin n)} {r t B : ℝ} {K : ℝ≥0},
    LipschitzOnWith K f (ball x r) →
    y ∈ ball x r → y + t • d ∈ ball x r → 0 < t →
    (∀ z ∈ ball x r, DifferentiableAt ℝ f z → ⟪gradient f z, d⟫ ≤ B) →
    (f (y + t • d) - f y) / t ≤ B
