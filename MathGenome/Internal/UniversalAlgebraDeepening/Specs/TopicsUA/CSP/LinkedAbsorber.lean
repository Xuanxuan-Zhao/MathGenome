import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Absorption

/-! The linkedness of an absorbing subalgebra on the two projections of its relation. -/

namespace TopicsUA.CSP.LinkedAbsorberSpec

open UniversalAlgebra AbsorptionSpec

universe s u v

def relationOnProjectionsType :=
  ∀ {A : Type u} {B : Type v} (R : Set (A × B)),
    Set ((Prod.fst '' R : Set A) × (Prod.snd '' R : Set B))

def relationOnProjections : relationOnProjectionsType :=
  fun R => {p | (p.1.val, p.2.val) ∈ R}

def linkedOnProjectionsIff : Prop :=
  ∀ {A : Type u} {B : Type v} (R : Set (A × B)), subdirect R →
    (linked (relationOnProjections R) ↔ linked R)

def linkedAbsorber : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {B : Type v}
    {M : Algebra S A} {N : Algebra S B} {R : Set (A × B)}
    (hR : compatible M N R) {L : Set R},
    idempotentAlgebra M → idempotentAlgebra N →
    linked (relationOnProjections R) → absorbs hR.algebra L →
    linked (relationOnProjections (Subtype.val '' L : Set (A × B)))

end TopicsUA.CSP.LinkedAbsorberSpec
