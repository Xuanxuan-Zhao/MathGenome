import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.SliceRegularity

open Set
namespace Specs.IndexGeometry.GEO12.Parabolic.EndpointExtension
open _root_.IndexGeometry.GEO12 _root_.IndexGeometry.GEO12.Parabolic
open Systems Sobolev C06_05

def extendMixedBounds : Prop :=
  ∀ {M : Manifold} {K : Type} [RCLike K] {E : SmoothBundle M K}
    (_G : Background E) {s a T : ℝ}, s < T → a ∈ Ico s T →
    ∀ v : Path E, SmoothPath (Ico s T) v →
    (∀ j : ℕ, SpatialBounds (Ico a T) ((timeDerivative (Ico s T))^[j] v)) →
    ∃ u : Path E, EqOn u v (Ico s T) ∧ SmoothPath (Icc s T) u ∧ SpatialLimit T v (u T)

end Specs.IndexGeometry.GEO12.Parabolic.EndpointExtension
