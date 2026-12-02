import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Tame.CloneSections
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Tame.PolynomialTypes

/-! The polynomial group structure in the at-least-three-element case of TC09. -/

universe s u

namespace TopicsUA.Tame.MinimalAbelianGroupSpec

open UniversalAlgebra

/-- A finite minimal algebra on at least three elements with a polynomial that
depends on two distinct inputs admits a polynomial abelian group structure
on its own carrier. -/
def ExistsAddCommGroupPolynomialsType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} (M : Algebra S A),
    PolynomialTypesSpec.minimalPolynomialAlgebraValue M →
    3 ≤ Nat.card A →
    (∃ (n : Nat) (f : (Fin n → A) → A),
      LocalPolynomialsSpec.isPolynomialValue M f ∧
        ∃ i j : Fin n, i ≠ j ∧ CloneSectionsSpec.essentialCoordinateValue f i ∧
          CloneSectionsSpec.essentialCoordinateValue f j) →
    ∃ G : AddCommGroup A, letI : AddCommGroup A := G
      LocalPolynomialsSpec.isPolynomialValue M (fun x : Fin 2 → A => x 0 + x 1) ∧
        LocalPolynomialsSpec.isPolynomialValue M (fun x : Fin 1 → A => -(x 0))

end TopicsUA.Tame.MinimalAbelianGroupSpec
