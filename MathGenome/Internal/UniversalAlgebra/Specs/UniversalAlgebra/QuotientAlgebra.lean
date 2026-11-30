import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Congruence
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Homomorphisms
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Quotient

universe s u

namespace UniversalAlgebra.QuotientAlgebraSpec

set_option linter.checkUnivs false in
def QuotientAlgebraType :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A} (θ : Congruence M),
    Algebra S (Quotient θ.toSetoid)

def quotientAlgebraValue : QuotientAlgebraType.{s, u} :=
  fun {S} {A} {M} θ =>
    { op := fun σ q =>
        Quotient.map (sa := @piSetoid (Fin (S.arity σ)) (fun _ => A) (fun _ => θ.toSetoid))
          (sb := θ.toSetoid) (M.op σ) (fun {a b} h => θ.compatible σ a b h)
          (Quotient.finChoice q) }

def RepresentativeRule : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A} (θ : Congruence M)
    (σ : S.Symbol) (a : Fin (S.arity σ) → A),
    (quotientAlgebraValue θ).op σ (fun i => Quotient.mk θ.toSetoid (a i)) =
      Quotient.mk θ.toSetoid (M.op σ a)

set_option linter.checkUnivs false in
def QuotientMapType :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A} (θ : Congruence M),
    Hom M (quotientAlgebraValue θ)

def quotientMapValue : QuotientMapType.{s, u} :=
  fun θ =>
    ⟨Quotient.mk θ.toSetoid, fun σ a => by
      simp only [quotientAlgebraValue, Quotient.finChoice_eq, Quotient.map_mk]⟩

def MapOnElements : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A} (θ : Congruence M) (a : A),
    quotientMapValue θ a = Quotient.mk θ.toSetoid a

def MapSurjective : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A} (θ : Congruence M),
    Function.Surjective (quotientMapValue θ)

def MapEqIff : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A} (θ : Congruence M) (a b : A),
    quotientMapValue θ a = quotientMapValue θ b ↔ θ a b

def UniqueAlgebra : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A} (θ : Congruence M)
    {N : Algebra S (Quotient θ.toSetoid)} (f : Hom M N),
    (∀ a, f a = Quotient.mk θ.toSetoid a) → N = quotientAlgebraValue θ

def NonemptyQuotient : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A} (θ : Congruence M),
    Nonempty A → Nonempty (Quotient θ.toSetoid)

def TotalQuotient : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A} (θ : Congruence M),
    Nonempty A → (∀ a b : A, θ a b) →
      Nonempty (Quotient θ.toSetoid) ∧ Subsingleton (Quotient θ.toSetoid)

end UniversalAlgebra.QuotientAlgebraSpec
