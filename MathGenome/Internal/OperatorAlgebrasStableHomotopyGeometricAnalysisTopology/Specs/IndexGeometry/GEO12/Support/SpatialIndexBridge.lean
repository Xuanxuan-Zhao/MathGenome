import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.DistanceCutoff

noncomputable section
open Set
open scoped ContDiff
namespace Specs.IndexGeometry.GEO12.Support.SpatialIndexBridge
open _root_.IndexGeometry.GEO12 _root_.IndexGeometry.GEO12.SupportDistribution
open _root_.IndexGeometry.GEO12.DistanceCutoff

def statement : Prop :=
  ∀ {M : Manifold} [ConnectedSpace M], M.model.boundary M = ∅ →
  ∀ (g : ℝ → RiemannianMetric M) (d : ℝ → M → M → ℝ)
    (q p : M) (z : Space M.dim), z.2 ∈ (Sobolev.chart p).target →
    CompleteDistance (g (time z)) (d (time z)) →
    let r := fun w : Space M.dim => d (time w) q ((Sobolev.chart p).symm w.2)
    let l := r z
    ∀ a : ℝ, 0 < a → a ≤ l →
    ∃ γ : P202.CurveData.PiecewiseC1Curve M.presentation 0 l,
      γ 0 = q ∧ γ l = (Sobolev.chart p).symm z.2 ∧
      (∀ s ∈ Icc 0 l,
        let v := (Atlas.tangentEquiv M (γ s)).symm (P202.CurveData.velocity M.presentation γ s)
        Real.sqrt ((g (time z)).g (γ s) v v) = 1) ∧
      let R := fun s =>
        let v := (Atlas.tangentEquiv M (γ s)).symm (P202.CurveData.velocity M.presentation γ s)
        Geometry.ricci (g (time z)) (γ s) v v
      ∃ f, touches r z f ∧ ContDiffAt ℝ ∞ f z.2 ∧
        traceHess (matrix g p) f z ≤
          (∫ s in (0:ℝ)..a, (M.dim:ℝ)/a^2 - (s/a)^2 * R s) + (∫ s in a..l, -R s)

end Specs.IndexGeometry.GEO12.Support.SpatialIndexBridge
