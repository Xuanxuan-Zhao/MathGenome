import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.ContextualTermQuotient
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.LawvereTheory
import Mathlib.Data.Quot

universe s

namespace UniversalAlgebra.PresentedLawvereTheorySpec

open ContextualTermQuotientSpec (Equation congruenceValue termsValue)

def Arrow (S : Signature.{s}) (E : Set (Equation S)) (n m : Nat) : Type s :=
  Fin m → termsValue S E (Fin n)

def ofTerms {S : Signature.{s}} {E : Set (Equation S)} {n m : Nat}
    (p : Fin m → Term S (Fin n)) : Arrow S E n m :=
  fun i => Quotient.mk (congruenceValue S E (Fin n)).toSetoid (p i)

def pure {S : Signature.{s}} {E : Set (Equation S)} {n m : Nat}
    (f : Fin m → Fin n) : Arrow S E n m :=
  ofTerms (Term.var ∘ f)

/-- Coordinatewise substitution using chosen quotient representatives. -/
noncomputable def comp {S : Signature.{s}} {E : Set (Equation S)} {n m k : Nat}
    (p : Arrow S E n m) (q : Arrow S E m k) : Arrow S E n k :=
  ofTerms (fun j => SubstitutionSpec.substValue (fun i => Quotient.out (p i)) (Quotient.out (q j)))

def CompOnTerms : Prop :=
  ∀ {S : Signature.{s}} {E : Set (Equation S)} {n m k : Nat}
    (p : Fin m → Term S (Fin n)) (q : Fin k → Term S (Fin m)),
    comp (ofTerms (E := E) p) (ofTerms q) =
      ofTerms (fun j => SubstitutionSpec.substValue p (q j))

/-- The underlying hom-types, identities, composition and pure arrows of the presentation. -/
def IsPresentation (S : Signature.{s}) (E : Set (Equation S)) (L : LawvereTheory.{s}) : Prop :=
  L.Hom = Arrow S E ∧
    HEq L.id (fun n => pure (S := S) (E := E) (id : Fin n → Fin n)) ∧
    HEq (@L.comp) (@comp S E) ∧
    HEq (@L.pure) (@pure S E)

def ExistsPresentation : Prop :=
  ∀ (S : Signature.{s}) (E : Set (Equation S)), ∃ L : LawvereTheory.{s}, IsPresentation S E L

def BasicOperationType :=
  ∀ (S : Signature.{s}) (E : Set (Equation S)) (σ : S.Symbol), Arrow S E (S.arity σ) 1

def basicOperation : BasicOperationType.{s} :=
  fun _ _ σ => ofTerms (fun _ => Term.app σ Term.var)

def CompProjection : Prop :=
  ∀ {S : Signature.{s}} {E : Set (Equation S)} {n m : Nat} (p : Arrow S E n m)
    (i : Fin m), comp p (pure (fun _ : Fin 1 => i)) = fun _ => p i

def ZeroToOneNonempty : Prop :=
  ∀ (S : Signature.{s}) (E : Set (Equation S)),
    Nonempty (Arrow S E 0 1) ↔ ∃ σ : S.Symbol, S.arity σ = 0

def ZeroToOneEmpty : Prop :=
  ∀ (S : Signature.{s}) (E : Set (Equation S)),
    (∀ σ : S.Symbol, S.arity σ ≠ 0) → IsEmpty (Arrow S E 0 1)

def ToZeroUnique : Prop :=
  ∀ (S : Signature.{s}) (E : Set (Equation S)) (n : Nat), ∃! _ : Arrow S E n 0, True

end UniversalAlgebra.PresentedLawvereTheorySpec
