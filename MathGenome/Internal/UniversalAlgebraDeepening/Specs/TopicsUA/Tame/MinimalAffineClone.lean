import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Tame.PolynomialTypes
import Mathlib.Logic.Function.Iterate
import Mathlib.SetTheory.Cardinal.NatCard

/-! Independent specifications for the affine case of TC09 on at least three elements. -/

set_option linter.checkUnivs false

universe s u

namespace TopicsUA.Tame.MinimalAffineCloneSpec

open UniversalAlgebra
open scoped BigOperators

/-- The scalar carrier consists of the additive endomorphisms that are unary polynomials. -/
abbrev PolynomialEndomorphism {S : Signature.{s}} {A : Type u}
    (M : Algebra S A) [AddCommGroup A] :=
  {p : AddMonoid.End A // IsUnaryPolynomial M (p : A → A)}

def PolynomialCoordinateSumType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} [AddCommGroup A] (M : Algebra S A),
    PolynomialTypesSpec.minimalPolynomialAlgebraValue M →
    3 ≤ Nat.card A →
    LocalPolynomialsSpec.isPolynomialValue M (fun x : Fin 2 → A => x 0 + x 1) →
    IsUnaryPolynomial M (fun x : A => -x) →
    ∀ {n : Nat} {g : (Fin n → A) → A}, LocalPolynomialsSpec.isPolynomialValue M g →
      ∀ x, g x = g 0 + ∑ i, (g (Function.update 0 i (x i)) - g 0)

def ZeroFixingPolynomialAdditiveType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} [AddCommGroup A] (M : Algebra S A),
    PolynomialTypesSpec.minimalPolynomialAlgebraValue M →
    3 ≤ Nat.card A →
    LocalPolynomialsSpec.isPolynomialValue M (fun x : Fin 2 → A => x 0 + x 1) →
    IsUnaryPolynomial M (fun x : A => -x) →
    ∀ p : A → A, IsUnaryPolynomial M p → p 0 = 0 →
      ∀ x y, p (x + y) = p x + p y

/-- The field uses the pointwise additive operations and composition. Its module action is
evaluation, and its affine operations coincide with the polynomials in every arity. -/
def PolynomialEndomorphismFieldType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} [AddCommGroup A] (M : Algebra S A),
    PolynomialTypesSpec.minimalPolynomialAlgebraValue M →
    3 ≤ Nat.card A →
    LocalPolynomialsSpec.isPolynomialValue M (fun x : Fin 2 → A => x 0 + x 1) →
    IsUnaryPolynomial M (fun x : A => -x) →
    let K := PolynomialEndomorphism M
    ∃ (field : Field K) (_ : Finite K),
      letI := field
      ∃ moduleStructure : Module K A,
        letI := moduleStructure
        (∀ x : A, (0 : K).1 x = 0) ∧
        (∀ x : A, (1 : K).1 x = x) ∧
        (∀ r t : K, ∀ x : A, (r + t).1 x = r.1 x + t.1 x) ∧
        (∀ r : K, ∀ x : A, (-r).1 x = -r.1 x) ∧
        (∀ r t : K, ∀ x : A, (r * t).1 x = r.1 (t.1 x)) ∧
        (∀ r : K, r ≠ 0 →
          ∃ k : Nat, ∀ x : A, (r⁻¹).1 x = (r.1 : A → A)^[k] x) ∧
        (∀ r : K, ∀ x : A, r • x = r.1 x) ∧
        ∀ (n : Nat) (g : (Fin n → A) → A),
          LocalPolynomialsSpec.isPolynomialValue M g ↔
            PolynomialTypesSpec.affineOperationValue K g

def PolynomialGroupType2Type : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} [AddCommGroup A] (M : Algebra S A),
    PolynomialTypesSpec.minimalPolynomialAlgebraValue M →
    3 ≤ Nat.card A →
    LocalPolynomialsSpec.isPolynomialValue M (fun x : Fin 2 → A => x 0 + x 1) →
    IsUnaryPolynomial M (fun x : A => -x) →
    PolynomialTypesSpec.polynomialType2Value M

end TopicsUA.Tame.MinimalAffineCloneSpec
