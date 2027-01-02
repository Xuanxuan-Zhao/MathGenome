import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.LocalizationLayerTorsion
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.LayerEvaluation
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.LayerFibers
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.LayerTopology

open CategoryTheory MonoidalCategory JointGeometry.Spectra.Specs

namespace IndexGeometry.TOP05.StrictBordismLocalization.Extension
open OrthogonalSpec ConvolutionSpec StructuredBordismSpec

/-- Every stable class in a successive mapping cofiber of the free attachment
filtration is killed by an integer prime to p. -/
theorem filteredTorsion [MonoidalCategory Sp.{0}] [SymmetricCategory Sp.{0}]
    (d : ∀ A B : Sp.{0}, Day A B (A ⊗ B))
    (s : ∀ n, homSpace.{0} 0 n ≃ₜ (𝟙_ Sp.{0}).val.level n)
    (h : Coherent d s) (A : Sp.{0}) [MonObj A] [IsCommMonObj A]
    (p : ℕ) (hp : p.Prime)
    (G : FilteredFree d s A (LocalizationSpec.away p hp)) (r : ℕ) :
    Torsion (LocalizationSpec.away p hp)
      (convenientMappingCofiber (restriction.map (G.step r))).obj :=
  filteredTorsion_of_presentation d s h A p hp G r
    (layerFinal d s h A p hp G r) (layerFibers d s h A p hp G r)

end IndexGeometry.TOP05.StrictBordismLocalization.Extension
