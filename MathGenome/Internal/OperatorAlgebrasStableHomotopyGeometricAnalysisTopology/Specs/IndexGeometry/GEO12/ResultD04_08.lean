import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.YamabeIdentities

namespace Specs.IndexGeometry.GEO12.D04_08
open Set _root_.IndexGeometry.GEO12 _root_.IndexGeometry.GEO12.Geometry
open _root_.IndexGeometry.GEO12.Yamabe

def existence : Prop :=
  ∀ (M : Manifold), Closed M → 3 ≤ M.dim →
    ∀ (P : ChartPartition M) (g₀ : RiemannianMetric M),
      ∃ T : ℝ, 0 < T ∧ ∃ g, flow P (Icc 0 T) g₀ g

def uniqueness : Prop :=
  ∀ (M : Manifold) (P : ChartPartition M) (g₀ : RiemannianMetric M)
    (I J : Set ℝ) (g h : ℝ → RiemannianMetric M),
    flow P I g₀ g → flow P J g₀ h → EqOn g h (I ∩ J)

/-- The conformal factor, both equations and the volume and curvature
laws hold for every solution on its whole interval of definition. -/
def result : Prop :=
  existence ∧ uniqueness ∧ Yamabe.reduction ∧ Yamabe.conservation ∧ Yamabe.evolution

end Specs.IndexGeometry.GEO12.D04_08
