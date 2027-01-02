import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.SliceRegularity

open Set IndexGeometry.GEO12 IndexGeometry.GEO12.Parabolic
open IndexGeometry.GEO12.Parabolic.Systems IndexGeometry.GEO12.Sobolev

namespace Specs.IndexGeometry.GEO12.Parabolic.EndpointTower

def expected : Prop :=
  ∀ {M : Manifold} {K : Type} [RCLike K] {E : SmoothBundle M K}
    {G : Background E} {Q : QuasilinearData E} {J : Tower E}
    {α s a T : ℝ} {v : Path E}, s < T → a ∈ Ico s T →
    QuasilinearSystem G Q → 0 < α → α < 1 →
    Multilinear G J Q → ScaleSmooth G Q J α → TimeCompatible G Q J →
    SmoothPath (Ico s T) v → (∀ t ∈ Ico s T, admissible G Q t (v t)) →
    C06_05.CompactJets G Q (Ico a T) v → C06_05.SpatialBounds (Ico a T) v →
    ∀ (m : ℕ) (h : List (Path E)),
    (∀ w ∈ h, SmoothPath (Ico s T) w ∧ C06_05.SpatialBounds (Ico a T) w) →
    C06_05.SpatialBounds (Ico a T) (liftTower J m v h)

end Specs.IndexGeometry.GEO12.Parabolic.EndpointTower
