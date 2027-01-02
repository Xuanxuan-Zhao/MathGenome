import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.IntegralBordism
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomComplementAction
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomLoopComparison

open CategoryTheory JointGeometry.Spectra.Specs
open MonoidalCategory

namespace IndexGeometry.TOP05.IntegralBordism
open OrthogonalSpec ConvolutionSpec Sequential StructuredBordismSpec

/-- The commutative orthogonal model of integral complex bordism and its
multiplicative comparison with the infinite Grassmannian Thom tower. -/
theorem model [MonoidalCategory Sp.{0}] [SymmetricCategory Sp.{0}]
    (d : ∀ A B : Sp.{0}, Day A B (A ⊗ B))
    (s : ∀ n, homSpace.{0} 0 n ≃ₜ (𝟙_ Sp.{0}).val.level n)
    (h : Coherent d s) :
    ∃ (A : Sp.{0}) (_ : MonObj A) (_ : IsCommMonObj A)
      (T : Thom) (B : Middle) (f : B.E ⟶ T.E) (g : B.E ⟶ restrict A),
      first B T f ∧ second d s A B g ∧ stableEquivalences g := by
  obtain ⟨T, ⟨R⟩⟩ := Rows.existsExtension
  obtain ⟨A, m, c, B, f, g, laws⟩ := LoopThom.comparison d s h T R
  exact ⟨A, m, c, T, B, f, g, laws⟩

end IndexGeometry.TOP05.IntegralBordism
