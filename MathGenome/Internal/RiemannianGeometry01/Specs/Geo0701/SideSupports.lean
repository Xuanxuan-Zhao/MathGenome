import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.C0403
import Mathlib.Analysis.Calculus.ContDiff.Deriv

set_option autoImplicit false

namespace Specs.Geo0701.SideSupports

open Set Filter
open scoped ENNReal Topology ContDiff
open SmoothManifolds.AtlasData SmoothManifolds.TangentData SmoothManifolds.MaximalFlowData
open P202.MetricData P202.CurveData P202.ConnectionData P202.LeviCivitaData
  P202.GeodesicData P202.CurvatureData P202.CompletenessData P202.CompleteExponentialData
  P202.SecondVariationData P202.MinimizingIndexData
open Specs.Geo0701.ModelFunctions

universe u

/-- The transformed distance has arbitrarily accurate smooth upper supports
at all interior parameters of the specified unit minimizing side. -/
def side_supportsType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M],
    2 ≤ n →
    ∀ (S : SmoothManifold n .euclidean M) (g : RiemannianMetric S),
      LengthMetricComplete g →
      ∀ (C : Connection (tangentBundle S)), IsLeviCivita g C →
      ∀ (R : CurvatureTensor S), RepresentsCurvature C R →
      ∀ (F : CurveFamily (Phase S)), IsMaximalFamily S C F →
      ∀ k : ℝ,
        (∀ (x : M) (X Y : TangentSpace S x) (h : LinearIndependent ℝ ![X, Y]),
          k ≤ sectionalCurvature g R x X Y h) →
        ∀ (p : M) {L : ℝ}, L ∈ comparisonIntervalValue k →
          ∀ σ : PiecewiseC1Curve S 0 L,
            IsAffineGeodesicSegment C σ 0 L → IsLengthMinimizing g σ →
            (∀ t ∈ Icc 0 L, tangentNorm g (σ t) (segmentTangent S σ 0 L t) = 1) →
            (∀ t ∈ Icc 0 L, ENNReal.ofReal (lengthDistance g p (σ t)) < bValue k) →
            let u := fun t => mValue k (lengthDistance g p (σ t))
            ContinuousOn u (Icc 0 L) ∧
              ∀ t ∈ Ioo 0 L, ∀ η > (0 : ℝ),
                ∃ h : ℝ → ℝ,
                  (∃ V : Set ℝ, IsOpen V ∧ t ∈ V ∧ ContDiffOn ℝ ∞ h V) ∧
                  h t = u t ∧ (∀ᶠ s in 𝓝 t, u s ≤ h s) ∧ deriv (deriv h) t + k * h t ≤ 1 + η

end Specs.Geo0701.SideSupports
