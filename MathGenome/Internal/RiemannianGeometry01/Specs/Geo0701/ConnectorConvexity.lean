import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.HadamardConnectors
import Mathlib.Analysis.Convex.Deriv

set_option autoImplicit false

namespace Specs.Geo0701.ConnectorConvexity

open SmoothManifolds.AtlasData SmoothManifolds.TangentData SmoothManifolds.MaximalFlowData
open P202.MetricData P202.ConnectionData P202.GeodesicData P202.LeviCivitaData
  P202.CurvatureData P202.CompletenessData P202.CompleteExponentialData
  P202.FirstVariationData P202.SecondVariationData P202.CurveConnectionData
open Specs.Geo0701.HadamardConnectors Specs.Geo0701.GeodesicLines
open Set

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}

def StrictlyNegativeSectionalCurvature (g : RiemannianMetric S) (R : CurvatureTensor S) : Prop :=
  ∀ (p : M) (x y : TangentSpace S p) (h : LinearIndependent ℝ ![x, y]),
    sectionalCurvature g R p x y h < 0

noncomputable def halfSquaredDistance (g : RiemannianMetric S) (q r : ℝ → Phase S)
    (t : ℝ) : ℝ :=
  lengthDistance g (q t).1 (r t).1 ^ 2 / 2

def connectorVariation (F : CurveFamily (Phase S)) (L : M × M → Phase S)
    (q r : ℝ → Phase S) (t : ℝ) (z : ℝ × ℝ) : M :=
  connector F L (q (t + z.1)).1 (r (t + z.1)).1 z.2

/-- Smoothness and convexity also hold when the two lines meet.
At positive separation, a vanishing second derivative makes the actual
variation field parallel and tangent to the connector up to both endpoints. -/
def convexityType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M] [SimplyConnectedSpace M]
    (S : SmoothManifold n .euclidean M) (g : RiemannianMetric S)
    (C : Connection (tangentBundle S)) (hC : IsLeviCivita g C)
    (R : CurvatureTensor S), RepresentsCurvature C R →
    StrictlyNegativeSectionalCurvature g R → LengthMetricComplete g →
    ∀ (F : CurveFamily (Phase S)), IsMaximalFamily S C F →
    ∃ L : M × M → Phase S, HasConnectors g C F L ∧
      ∀ q r : ℝ → Phase S, isUnitLineValue g C hC q → isUnitLineValue g C hC r →
      let f := halfSquaredDistance g q r
      ContDiff ℝ (⊤ : ℕ∞) f ∧ ConvexOn ℝ univ f ∧
      ∀ t : ℝ,
        let A := connectorVariation F L q r t
        let σ := fun s => A (0, s)
        let V := variationField S A
        let T := segmentTangent S σ 0 1
        HasDerivAt (deriv f) (indexForm g C R σ 0 1 V V) t ∧
        (deriv (deriv f) t = 0 → 0 < f t →
          (∀ s ∈ Icc (0 : ℝ) 1,
            HasCovariantDerivativeWithinAt C σ V (Icc 0 1) s 0 ∧
            ∃ c : ℝ, V s = c • T s) ∧
          (∃ c : ℝ, q t = (⟨σ 0, c • T 0⟩ : Phase S)) ∧
          (∃ c : ℝ, r t = (⟨σ 1, c • T 1⟩ : Phase S)))

end Specs.Geo0701.ConnectorConvexity
