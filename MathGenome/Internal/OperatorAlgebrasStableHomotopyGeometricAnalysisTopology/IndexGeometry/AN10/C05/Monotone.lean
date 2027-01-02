import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.C05.Monotone
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.MonotoneNets
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C05.Bicommutant

namespace IndexGeometry.AN10.C05
open IndexGeometry.AN10.Star ExpandedFA.SpectralMeasure
universe u v

theorem orderLimitsAndSpectralProjections :
    Spec.orderLimitsAndSpectralProjections.{u,v} := by
  refine ⟨MonotoneNets.vonNeumannSupremum, ?_, MonotoneNets.orthogonalSum⟩
  intro H _ _ _ M hM a ha hsa
  constructor
  · obtain ⟨E, hE, _⟩ := NormalPVM.normal_spectral_theorem H a hsa.isStarNormal
    exact ⟨E, hE⟩
  · intro E hE B hB
    change E B ∈ (M : Set (Operator H))
    rw [(isVonNeumann_iff_bicommutant H M).mp hM, Set.mem_centralizer_iff]
    intro T hT
    have ht : Commute T a := (Set.mem_centralizer_iff.mp hT a ha).symm
    have ht' : Commute T (star a) := by rw [hsa.star_eq]; exact ht
    exact (NormalSpectral.spectral_commutation hsa.isStarNormal E hE T ht ht' B hB).eq

end IndexGeometry.AN10.C05
