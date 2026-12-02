import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Tame.LocalPolynomials
import Mathlib.Logic.Relation

/-! Independent specifications for TC01, unary polynomial chains. -/

universe s u

namespace TopicsUA.Tame.UnaryChainsSpec

open UniversalAlgebra

def UnaryPolynomialChainType :=
  ∀ {S : Signature.{s}} {A : Type u} (M : Algebra S A),
    (A → A → Prop) → Congruence M → A → A → Prop

/-- A finite chain of edges from the starting congruence or unary polynomial images
of pairs from the generating relation. Edges can be traversed in either direction. -/
def unaryPolynomialChainValue : UnaryPolynomialChainType.{s, u} :=
  fun M R α =>
    Relation.ReflTransGen (Relation.SymmGen (fun a b =>
      α a b ∨ ∃ x y, R x y ∧ ∃ p : _ → _, IsUnaryPolynomial M p ∧ a = p x ∧ b = p y))

def CompatibleIffUnaryPolynomialType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} [Finite A] [Nonempty A]
    (M : Algebra S A) (E : Setoid A),
    Compatible M E.r ↔
      ∀ p : A → A, IsUnaryPolynomial M p → ∀ ⦃a b⦄, E.r a b → E.r (p a) (p b)

def GeneratedUnionIffUnaryPolynomialChainType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} [Finite A] [Nonempty A]
    (M : Algebra S A) (R : A → A → Prop) (α : Congruence M) (a b : A),
    Congruence.generated M (fun x y => α x y ∨ R x y) a b ↔
      unaryPolynomialChainValue M R α a b

end TopicsUA.Tame.UnaryChainsSpec
