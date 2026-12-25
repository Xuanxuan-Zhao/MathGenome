import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_PathSerre_ExternalProduct
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_PathSerre_TensorPage

/-! The multiplicative comparison on the actual endpoint cochain pages. -/

noncomputable section

open AdvancedHomologicalAlgebra

universe u

namespace JointGeometry.PathSerre.MultiplicativeSpecs

open JointGeometry.Spectra.Specs (BasedCW)
open JointGeometry.EMSpaces.Specs (F₂ HasHomotopyGroups)
open JointGeometry.Homology.Specs (HC)
open JointGeometry.PathLayers.Specs (endpoint fiber)
open JointGeometry.PathSerre.Specs
open JointGeometry.PathSerre.SkeletalSpecs (skeletalFiltration skeletalLayerComparison)
open JointGeometry.FilteredPages.Specs (FilteredPairing PagePairing)

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

namespace Expected

/-- The pairing on the endpoint cochains induces the ordinary total cup product.
Its quotient page products satisfy Leibniz, pass to successive page cohomology,
and are associative and commutative from page two. The second-page product
uses the geometrically normalized base and fiber tensor coordinates. -/
def multiplicativePages : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (B : BasedCW.{u}), HasHomotopyGroups (n + 1) B →
    (∀ q : ℕ, FiniteDimensional F₂ (HC F₂ (fiber B) q)) →
    ∀ (D : F03Specs.PageData (skeletalFiltration (endpoint B)))
      (C : PageCohomology.Data (skeletalFiltration (endpoint B)) D),
      ∃ (P : FilteredPairing (skeletalFiltration (endpoint B))
          (skeletalFiltration (endpoint B)) (skeletalFiltration (endpoint B)))
        (M : PagePairing P D D D),
        (∃ E : SecondPage D P M,
          SecondPageNormalized D C (skeletalLayerComparison (endpoint B)) P M E) ∧
        SuccessiveProducts D C P M ∧ InducesCup P ∧ PageAlgebra D P M

end Expected
end JointGeometry.PathSerre.MultiplicativeSpecs
