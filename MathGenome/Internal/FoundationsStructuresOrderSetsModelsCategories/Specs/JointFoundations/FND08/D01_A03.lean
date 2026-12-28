import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.EquivalenceSpan
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.IsoFactor

open CategoryTheory MonoidalCategory SSet
open scoped Simplicial

namespace Specs.JointFoundations.FND08
open Specs.JointFoundations.FND08.Span
universe u

/-- The map to the middle of the span is induced by the transpose of H.
The endpoint identities identify the codomains in the two triangles. -/
def rightMappingSpan : Prop :=
  ∀ {X Y : SSet.{u}} [Quasicategory X] [Quasicategory Y]
    (F G : X ⟶ Y) (H : X ⊗ Δ[1] ⟶ Y), IsNaturalEquivalence F G H →
    let T := transpose H
    T ≫ ev Y false = F ∧ T ≫ ev Y true = G ∧
    (∀ x : X _⦋0⦌, InvertibleSegment (segment (T.app _ x))) ∧
    ∀ x y : X _⦋0⦌,
      (∀ b : Bool, WeakHomotopyEquivalence
        (MapRPost (T.app _ x) (T.app _ y) (ev Y b))) ∧
      HEq (MapRPost x y T ≫ MapRPost _ _ (ev Y false)) (MapRPost x y F) ∧
      HEq (MapRPost x y T ≫ MapRPost _ _ (ev Y true)) (MapRPost x y G)

/-- Include transport at arbitrary equivalence edges, compatibility with
postcomposition, and the factorization with its projection and contraction. -/
def D01_A03 : Prop :=
  rightMappingSpan.{u} ∧ Span.Evaluations.{u} ∧ Span.Naturality.{u} ∧ IsoFactor.result.{u}

end Specs.JointFoundations.FND08
