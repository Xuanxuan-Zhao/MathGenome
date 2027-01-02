import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ShortGeodesic
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.TubeVolume

noncomputable section
open SmoothManifolds.AtlasData SmoothManifolds.MaximalFlowData
open P202.MetricData P202.ConnectionData P202.LeviCivitaData P202.CurvatureData
open P202.GeodesicData P202.CompleteExponentialData Geo0701Specs.InjectivityRadius
open IndexGeometry.GEO12.Tube

namespace Specs.IndexGeometry.GEO12

/-- D04.A03. As in ShortGeodesic.realization the closed manifold is given
by its finite family of compact connected components. Balls of finite
radius lie entirely in their center's component. -/
def minimumInjectivityFromVolumes : Prop :=
  ∀ n : ℕ, ∃ r₀ K : ℝ, 0 < r₀ ∧ 0 < K ∧
  ∀ {ι : Type} [Finite ι] (M : ι → Type) [∀ a, TopologicalSpace (M a)]
    [∀ a, ConnectedSpace (M a)] [∀ a, CompactSpace (M a)]
    (S : ∀ a, SmoothManifold n .euclidean (M a)) (g : ∀ a, RiemannianMetric (S a))
    (C : ∀ a, Connection (tangentBundle (S a))) (R : ∀ a, CurvatureTensor (S a))
    (F : ∀ a, CurveFamily (Phase (S a))),
    (∀ a, IsLeviCivita (g a) (C a)) → (∀ a, RepresentsCurvature (C a) (R a)) →
    (∀ a, IsMaximalFamily (S a) (C a) (F a)) → (∀ a, curvatureBound (g a) (R a)) →
    let i := ⨅ a, injValue (g a) (F a)
    let V := fun a (q : M a) (r : ℝ) =>
      P202.CutNullData.volume (g a) {x | lengthDistance (g a) q x < r}
    (i < ENNReal.ofReal Real.pi → ∃ (a : ι) (q : M a), ∀ r : ℝ, 0 < r → r ≤ r₀ →
      V a q r ≤ ENNReal.ofReal (K * i.toReal * r ^ (n - 1))) ∧
    (∀ r v : ℝ, 0 < r → r ≤ r₀ → 0 < v →
      (∀ a (q : M a), ENNReal.ofReal v ≤ V a q r) →
      let b := min Real.pi (v / (K * r ^ (n - 1)))
      0 < b ∧ ENNReal.ofReal b ≤ i)

end Specs.IndexGeometry.GEO12
