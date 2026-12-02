import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Absorption

/-! Independent statements for restriction of linking and the diagonal witness (SA11). -/

namespace TopicsUA.CSP.LinkingRestrictionSpec

open UniversalAlgebra AbsorptionSpec

universe s u v

/-- The induced relation, with the restricted sets as vertex carriers. -/
def linkedRestrictionWithCommonTerm : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {B : Type v}
    {M : Algebra S A} {N : Algebra S B} {R : Set (A × B)} {C : Set A} {D : Set B}
    {n : ℕ} {t : Term S (Fin n)},
    idempotentAlgebra M → idempotentAlgebra N →
    compatible M N R → linked R → subdirect R →
    IsSubuniverse M C → C.Nonempty → IsSubuniverse N D → D.Nonempty →
    absorbsWith M C t → absorbsWith N D t →
    subdirect {p : C × D | ((p.1 : A), (p.2 : B)) ∈ R} →
    linked {p : C × D | ((p.1 : A), (p.2 : B)) ∈ R}

/-- Individual absorbers also suffice because their two terms can be combined. -/
def linkedRestriction : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {B : Type v}
    {M : Algebra S A} {N : Algebra S B} {R : Set (A × B)} {C : Set A} {D : Set B},
    idempotentAlgebra M → idempotentAlgebra N →
    compatible M N R → linked R → subdirect R →
    absorbs M C → absorbs N D →
    subdirect {p : C × D | ((p.1 : A), (p.2 : B)) ∈ R} →
    linked {p : C × D | ((p.1 : A), (p.2 : B)) ∈ R}

/-- The absorbing term acts on the induced algebra with carrier the compatible relation. -/
def diagonalMemBinaryAbsorber : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} [Finite A]
    {M : Algebra S A} {R : Set (A × A)},
    idempotentAlgebra M →
    ∀ (hR : compatible M M R) (hrefl : ∀ a : A, (a, a) ∈ R) {K : Set R},
      IsSubuniverse hR.algebra K → K.Nonempty →
      (∃ t : Term S (Fin 2), absorbsWith hR.algebra K t) →
      ∃ a : A, (⟨(a, a), hrefl a⟩ : R) ∈ K

end TopicsUA.CSP.LinkingRestrictionSpec
