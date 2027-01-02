import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.C01.Boundary
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.Banach
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.BanachAlgebra.SpectralPermanence

namespace IndexGeometry.AN10.C01
universe u

theorem permanenceAtBoundary (A : Type u) [NormedRing A] [NormedAlgebra ℂ A]
    (hA : Banach.IsUnitalBanach A) (B : Subalgebra ℂ A) (hB : IsClosed (B : Set A))
    (b : B) :
    frontier (Banach.spectrum B b) ⊆ Banach.spectrum A (b : A) ∧
    Banach.spectrum A (b : A) ⊆ Banach.spectrum B b := by
  letI : CompleteSpace A := hA.1
  have hc : IsClosed (Banach.spectrum A (b : A)) := spectrum.isClosed (b : A)
  exact ⟨(ExpandedFA.BanachAlgebra.subalgebra_spectrum_boundary_inclusion A hA B hB b).trans
    hc.frontier_subset, ExpandedFA.BanachAlgebra.subalgebra_spectrum_inclusion A hA B hB b⟩

end IndexGeometry.AN10.C01
