import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.LayerEvaluation

open CategoryTheory MonoidalCategory JointGeometry.Spectra.Specs
namespace IndexGeometry.TOP05.StrictBordismLocalization.Extension
open OrthogonalSpec ConvolutionSpec StructuredBordismSpec

def layerFibersType : Prop :=
  ∀ [MonoidalCategory Sp.{0}] [SymmetricCategory Sp.{0}]
    (d : ∀ A B : Sp.{0}, Day A B (A ⊗ B))
    (s : ∀ n, homSpace.{0} 0 n ≃ₜ (𝟙_ Sp.{0}).val.level n),
    Coherent d s → ∀ (A : Sp.{0}) [MonObj A] [IsCommMonObj A]
    (p : ℕ) (hp : p.Prime)
    (G : FilteredFree d s A (LocalizationSpec.away p hp)) (r : ℕ),
    ∀ n : ℕ, r < n → Layer.Fibers G r n

end IndexGeometry.TOP05.StrictBordismLocalization.Extension
