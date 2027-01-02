import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.StrictBordismLocalization
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.LocalizationFiltration
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.LocalizationLayerTorsion

open CategoryTheory MonoidalCategory
namespace IndexGeometry.TOP05.StrictBordismLocalization
open OrthogonalSpec ConvolutionSpec Sequential StructuredBordismSpec

/-- The strict map into the free extension localizes every stable homotopy group
of a commutative orthogonal ring at the prime `p`. -/
theorem localizeRing [MonoidalCategory Sp.{0}] [SymmetricCategory Sp.{0}]
    (d : ∀ A B : Sp.{0}, Day A B (A ⊗ B))
    (s : ∀ n, homSpace.{0} 0 n ≃ₜ (𝟙_ Sp.{0}).val.level n)
    (h : Coherent d s) (A : Sp.{0}) [MonObj A] [IsCommMonObj A]
    (p : ℕ) (hp : p.Prime) :
    ∃ (R : Sp.{0}) (_ : MonObj R) (_ : IsCommMonObj R) (k : A ⟶ R),
      IsMonHom k ∧ ∀ j : ℤ, IsLocalizedModule (LocalizationSpec.away p hp)
        (((stableGroupFunctor j).map (restriction.map k)).hom.toIntLinearMap) := by
  obtain ⟨G, hG⟩ := Extension.filteredFree d s h A p hp
  exact ⟨G.model.X, G.model.mon, G.model.comm, G.model.k, G.model.hom,
    hG (Extension.filteredTorsion d s h A p hp G)⟩

/-- Apply strict localization to the given integral bordism model.
The construction works independently of the choice of Thom comparison. -/
theorem localize : StrictBordismLocalizationSpec.result := by
  intro _ _ d s h A _ _ p hp _
  exact localizeRing d s h A p hp

end IndexGeometry.TOP05.StrictBordismLocalization
