import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomComplementAction

open CategoryTheory JointGeometry.Spectra.Specs
open MonoidalCategory
namespace IndexGeometry.TOP05.ThomLoopComparisonSpec
open OrthogonalSpec ConvolutionSpec Sequential StructuredBordismSpec

def result : Prop :=
  ∀ [MonoidalCategory Sp.{0}] [SymmetricCategory Sp.{0}]
    (d : ∀ A B : Sp.{0}, Day A B (A ⊗ B))
    (s : ∀ n, homSpace.{0} 0 n ≃ₜ (𝟙_ Sp.{0}).val.level n),
    Coherent d s → ∀ (T : Thom) (_ : IntegralBordism.LoopThom.Extension T),
    ∃ (A : Sp.{0}) (_ : MonObj A) (_ : IsCommMonObj A)
      (B : Middle) (f : B.E ⟶ T.E) (g : B.E ⟶ restrict A),
      first B T f ∧ second d s A B g ∧ stableEquivalences g

end IndexGeometry.TOP05.ThomLoopComparisonSpec
