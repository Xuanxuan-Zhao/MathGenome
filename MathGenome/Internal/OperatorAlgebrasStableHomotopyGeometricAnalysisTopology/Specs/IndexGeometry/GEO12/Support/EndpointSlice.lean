import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.SliceRegularity

open Set IndexGeometry.GEO12 IndexGeometry.GEO12.Parabolic
open IndexGeometry.GEO12.Parabolic.Systems IndexGeometry.GEO12.Sobolev

namespace Specs.IndexGeometry.GEO12.Parabolic.EndpointSlice
open C06_05

def expected : Prop :=
  ∀ {M : Manifold} {K : Type} [RCLike K] {E : SmoothBundle M K}
    {G : Background E} {Q : QuasilinearData E} {α s a T : ℝ} {F : Slice E} {v : Path E},
    s < T → a ∈ Ico s T → QuasilinearSystem G Q → SliceHypotheses G Q α F →
    SmoothPath (Ico s T) v → (∀ t ∈ Ico s T, admissible G Q t (v t)) →
    CompactJets G Q (Ico a T) v →
    ∀ n : ℕ,
      (∀ j ≤ n, SpatialBounds (Ico a T) ((timeDerivative (Ico s T))^[j] v)) →
      SmoothPath (Ico s T) (fun t => F t (v t)) ∧
      ∀ j ≤ n, SpatialBounds (Ico a T)
        ((timeDerivative (Ico s T))^[j] (fun t => F t (v t)))

end Specs.IndexGeometry.GEO12.Parabolic.EndpointSlice
