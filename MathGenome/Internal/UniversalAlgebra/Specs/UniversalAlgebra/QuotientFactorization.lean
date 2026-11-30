import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.QuotientAlgebra

universe s u v

namespace UniversalAlgebra.QuotientFactorizationSpec

open QuotientAlgebraSpec

set_option linter.checkUnivs false in
def QuotientLiftType :=
  ∀ {S : Signature.{s}} {A : Type u} {B : Type v} {M : Algebra S A} {N : Algebra S B}
    (θ : Congruence M) (h : Hom M N),
    (∀ a b : A, θ a b → h a = h b) → Hom (quotientAlgebraValue θ) N

def quotientLiftValue : QuotientLiftType.{s, u, v} := fun θ h hh =>
  { toFun := Quotient.lift h hh
    map_op' := fun σ q => by
      refine Quotient.induction_on_fintype_pi (S := fun _ => θ.toSetoid) q (fun a => ?_)
      simp only [quotientAlgebraValue, Quotient.finChoice_eq, Quotient.map_mk,
        Quotient.lift_mk]
      exact h.map_op' σ a }

def QuotientLiftOnRepresentatives : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {B : Type v} {M : Algebra S A} {N : Algebra S B}
    (θ : Congruence M) (h : Hom M N) (hh : ∀ a b : A, θ a b → h a = h b) (a : A),
    quotientLiftValue θ h hh (Quotient.mk θ.toSetoid a) = h a

def QuotientFactorIff : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {B : Type v} {M : Algebra S A} {N : Algebra S B}
    (θ : Congruence M) (h : Hom M N),
    (∃ g : Hom (quotientAlgebraValue θ) N,
      HomomorphismSpec.compValue g (quotientMapValue θ) = h) ↔
      ∀ a b : A, θ a b → h a = h b

def ExistsUniqueQuotientFactorIff : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {B : Type v} {M : Algebra S A} {N : Algebra S B}
    (θ : Congruence M) (h : Hom M N),
    (∃! g : Hom (quotientAlgebraValue θ) N,
      HomomorphismSpec.compValue g (quotientMapValue θ) = h) ↔
      ∀ a b : A, θ a b → h a = h b

end UniversalAlgebra.QuotientFactorizationSpec
