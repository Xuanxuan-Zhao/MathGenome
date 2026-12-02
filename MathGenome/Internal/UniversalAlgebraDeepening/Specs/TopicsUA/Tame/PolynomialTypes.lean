import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Tame.LocalPolynomials
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Group.End

/-! Independent specifications for the polynomial types in TC09. -/

set_option linter.checkUnivs false

universe s t u k v

namespace TopicsUA.Tame

/-- The operation symbols of the two-element Boolean reference algebra. -/
inductive TwoElementBooleanOp
  | meet
  | join
  | complement

/-- The operation symbols of the two-element lattice reference algebra. -/
inductive TwoElementLatticeOp
  | meet
  | join

namespace PolynomialTypesSpec

open UniversalAlgebra
open scoped BigOperators

variable {S : Signature.{s}} {A : Type u}

def MinimalPolynomialAlgebraType :=
  ∀ {S : Signature.{s}} {A : Type u}, Algebra S A → Prop

def minimalPolynomialAlgebraValue (M : Algebra S A) : Prop :=
  Finite A ∧ Nontrivial A ∧
    ∀ p : A → A, IsUnaryPolynomial M p → (∃ x y, p x ≠ p y) → Function.Bijective p

def PermutationOperationType :=
  ∀ {A : Type u}, Subgroup (Equiv.Perm A) → {n : Nat} → ((Fin n → A) → A) → Prop

def permutationOperationValue (G : Subgroup (Equiv.Perm A)) {n : Nat}
    (f : (Fin n → A) → A) : Prop :=
  (∃ a : A, ∀ x, f x = a) ∨
    ∃ (i : Fin n) (g : Equiv.Perm A), g ∈ G ∧ ∀ x, f x = g (x i)

def AffineOperationType :=
  ∀ (K : Type k) {V : Type v} [Field K] [AddCommGroup V] [Module K V]
    {n : Nat}, ((Fin n → V) → V) → Prop

def affineOperationValue (K : Type k) {V : Type v} [Field K] [AddCommGroup V] [Module K V]
    {n : Nat} (f : (Fin n → V) → V) : Prop :=
  ∃ (c : V) (a : Fin n → K), ∀ x, f x = c + ∑ i, a i • x i

def PermutationSignatureType := ∀ {A : Type u}, Subgroup (Equiv.Perm A) → Signature.{u}

abbrev permutationSignatureValue (G : Subgroup (Equiv.Perm A)) : Signature.{u} where
  Symbol := G
  arity := fun _ => 1

def PermutationAlgebraType :=
  ∀ {A : Type u} (G : Subgroup (Equiv.Perm A)), Algebra (permutationSignatureValue G) A

def permutationAlgebraValue (G : Subgroup (Equiv.Perm A)) :
    Algebra (permutationSignatureValue G) A where
  op g x := g.val (x 0)

def VectorSpaceSignatureType := Type k → Signature.{k}

abbrev vectorSpaceSignatureValue (K : Type k) : Signature.{k} where
  Symbol := Option K
  arity
    | none => 2
    | some _ => 1

def VectorSpaceAlgebraType :=
  ∀ (K : Type k) (V : Type v) [Field K] [AddCommGroup V] [Module K V],
    Algebra (vectorSpaceSignatureValue K) V

def vectorSpaceAlgebraValue (K : Type k) (V : Type v) [Field K] [AddCommGroup V] [Module K V] :
    Algebra (vectorSpaceSignatureValue K) V where
  op
    | none => fun x => x 0 + x 1
    | some a => fun x => a • x 0

def TwoElementSignatureType := Signature.{0}

abbrev twoElementBooleanSignatureValue : Signature where
  Symbol := TwoElementBooleanOp
  arity
    | .meet => 2
    | .join => 2
    | .complement => 1

def TwoElementBooleanAlgebraType := Algebra twoElementBooleanSignatureValue Bool

def twoElementBooleanAlgebraValue : Algebra twoElementBooleanSignatureValue Bool where
  op
    | .meet => fun x => x 0 && x 1
    | .join => fun x => x 0 || x 1
    | .complement => fun x => !(x 0)

abbrev twoElementLatticeSignatureValue : Signature where
  Symbol := TwoElementLatticeOp
  arity := fun _ => 2

def TwoElementLatticeType := Algebra twoElementLatticeSignatureValue Bool

def twoElementLatticeValue : Algebra twoElementLatticeSignatureValue Bool where
  op
    | .meet => fun x => x 0 && x 1
    | .join => fun x => x 0 || x 1

abbrev twoElementSemilatticeSignatureValue : Signature where
  Symbol := Unit
  arity := fun _ => 2

def TwoElementSemilatticeType := Algebra twoElementSemilatticeSignatureValue Bool

def twoElementSemilatticeValue : Algebra twoElementSemilatticeSignatureValue Bool where
  op := fun _ x => x 0 && x 1

def PolynomialTypePredicateType :=
  ∀ {S : Signature.{s}} {A : Type u}, Algebra S A → Prop

/-- The permutation group is expressed on the given carrier by conjugating
  the permutations of the model along the carrier bijection. -/
def polynomialType1Value (M : Algebra S A) : Prop :=
  Finite A ∧ Nontrivial A ∧ ∃ G : Subgroup (Equiv.Perm A),
    LocalPolynomialsSpec.polynomiallyEquivalentValue M (permutationAlgebraValue G) (Equiv.refl A)

def polynomialType2Value (M : Algebra S A) : Prop :=
  Finite A ∧ Nontrivial A ∧
    ∃ (K : Type u) (_ : Field K) (_ : Finite K) (V : Type u) (_ : AddCommGroup V)
      (_ : Module K V) (e : A ≃ V),
      LocalPolynomialsSpec.polynomiallyEquivalentValue M (vectorSpaceAlgebraValue K V) e

def polynomialType3Value (M : Algebra S A) : Prop :=
  ∃ e : A ≃ Bool, LocalPolynomialsSpec.polynomiallyEquivalentValue M twoElementBooleanAlgebraValue e

def polynomialType4Value (M : Algebra S A) : Prop :=
  ∃ e : A ≃ Bool, LocalPolynomialsSpec.polynomiallyEquivalentValue M twoElementLatticeValue e

/-- The choice of bijection also permits the dual semilattice orientation. -/
def polynomialType5Value (M : Algebra S A) : Prop :=
  ∃ e : A ≃ Bool, LocalPolynomialsSpec.polynomiallyEquivalentValue M twoElementSemilatticeValue e

def PermutationPolynomialIffType : Prop :=
  ∀ {A : Type u} (G : Subgroup (Equiv.Perm A)) {n : Nat} (f : (Fin n → A) → A),
    LocalPolynomialsSpec.isPolynomialValue (permutationAlgebraValue G) f ↔
      permutationOperationValue G f

def VectorSpacePolynomialIffType : Prop :=
  ∀ (K : Type k) {V : Type v} [Field K] [AddCommGroup V] [Module K V]
    {n : Nat} (f : (Fin n → V) → V),
    LocalPolynomialsSpec.isPolynomialValue (vectorSpaceAlgebraValue K V) f ↔
      affineOperationValue K f

def PolynomiallyEquivalentIffType : Prop :=
  ∀ {S : Signature.{s}} {T : Signature.{t}} {A : Type u} {B : Type v}
    (M : Algebra S A) (N : Algebra T B) (e : A ≃ B),
    LocalPolynomialsSpec.polynomiallyEquivalentValue M N e ↔
      ∀ (n : Nat) (f : (Fin n → A) → A),
        LocalPolynomialsSpec.isPolynomialValue M f ↔
          LocalPolynomialsSpec.isPolynomialValue N (LocalPolynomialsSpec.transportOperationValue e f)

def PolynomialType1IffType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} (M : Algebra S A),
    polynomialType1Value M ↔
      Finite A ∧ Nontrivial A ∧ ∃ G : Subgroup (Equiv.Perm A),
        ∀ (n : Nat) (f : (Fin n → A) → A),
          LocalPolynomialsSpec.isPolynomialValue M f ↔ permutationOperationValue G f

def PolynomialType2IffType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} (M : Algebra S A),
    polynomialType2Value M ↔
      Finite A ∧ Nontrivial A ∧
        ∃ (K : Type u) (_ : Field K) (_ : Finite K) (V : Type u) (_ : AddCommGroup V)
          (_ : Module K V) (e : A ≃ V),
          ∀ (n : Nat) (f : (Fin n → A) → A),
            LocalPolynomialsSpec.isPolynomialValue M f ↔
              affineOperationValue K (LocalPolynomialsSpec.transportOperationValue e f)

end PolynomialTypesSpec
end TopicsUA.Tame
