import Mathlib.Logic.Relation
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.GeneratedCongruences

universe s u

namespace UniversalAlgebra.PrincipalChainsSpec

def IsUnaryPolynomialType :=
  ∀ {S : Signature.{s}} {A : Type u}, Algebra S A → (A → A) → Prop

def isUnaryPolynomialValue : IsUnaryPolynomialType.{s, u} :=
  fun M p =>
    ∃ (n : Nat) (t : Term _ (Option (Fin n))) (params : Fin n → _),
      ∀ w, p w = TermSyntaxSpec.evalValue M (fun x => x.elim w params) t

def PrincipalChainType :=
  ∀ {S : Signature.{s}} {A : Type u}, Algebra S A → A → A → A → A → Prop

def principalChainValue : PrincipalChainType.{s, u} :=
  fun M c d =>
    Relation.ReflTransGen (Relation.SymmGen (fun a b =>
      ∃ p, isUnaryPolynomialValue M p ∧ a = p c ∧ b = p d))

def GeneratedPairIffPrincipalChainType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} (M : Algebra S A) (c d a b : A),
    GeneratedCongruencesSpec.generatedValue M (fun x y => x = c ∧ y = d) a b ↔
      principalChainValue M c d a b

end UniversalAlgebra.PrincipalChainsSpec
