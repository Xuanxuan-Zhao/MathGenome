import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.SliceRegularity

open Set
namespace IndexGeometry.GEO12.Parabolic.C06_05
open Systems

def endpointResult : Prop :=
  ∀ {M : Manifold} {K : Type} [RCLike K] {E : SmoothBundle M K}
    (G : Background E) (Q : QuasilinearData E) (α : ℝ) (F : Slice E),
    QuasilinearSystem G Q → SliceHypotheses G Q α F →
    ∀ (s T : ℝ), s < T → ∀ v : Path E, SmoothSolution G Q F (Ico s T) v →
    (∃ a ∈ Ico s T, CompactJets G Q (Ico a T) v ∧ SpatialBounds (Ico a T) v) →
    ∃ w : Path E, EqOn w v (Ico s T) ∧ SmoothSolution G Q F (Icc s T) w ∧
      SpatialLimit T v (w T)

end IndexGeometry.GEO12.Parabolic.C06_05
