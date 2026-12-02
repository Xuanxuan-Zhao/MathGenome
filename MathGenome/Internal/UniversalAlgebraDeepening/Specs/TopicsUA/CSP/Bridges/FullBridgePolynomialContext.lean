import Mathlib.Data.Fin.VecNotation
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Bridges.Basic
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.OperationIdentities
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Tame.LocalPolynomials

/-! Specifications for polynomial context independence and translations in V201. -/

namespace TopicsUA.CSP.Bridges.FullBridgePolynomialContextSpec

open UniversalAlgebra

universe u

def fullBridgeRelationType :=
  ∀ {A : Type u} {m : Nat}, ((Fin m → A) → A) → Set ((A × A) × (A × A)) → Prop

def fullBridgeRelation : fullBridgeRelationType.{u} :=
  fun w R =>
    let M := OperationIdentitiesSpec.algebra w
    AbsorptionSpec.compatible (M.prod M) (M.prod M) R ∧
      (∀ a b, ((a, b), (a, b)) ∈ R) ∧
      Spec.HasFullDiagonal R ∧
      ∀ a b c d, ((a, b), (c, d)) ∈ R → (a = b ↔ c = d)

def polynomialMem : Prop :=
  ∀ {A : Type u} {m n : Nat} {w : (Fin m → A) → A}
    {R : Set ((A × A) × (A × A))} (_hR : fullBridgeRelation w R)
    {p : (Fin n → A) → A}
    (_hp : Tame.LocalPolynomialsSpec.isPolynomialValue (OperationIdentitiesSpec.algebra w) p)
    (a b c d : Fin n → A),
    (∀ i, ((a i, b i), (c i, d i)) ∈ R) → ((p a, p b), (p c, p d)) ∈ R

def polynomialContextIff : Prop :=
  ∀ {A : Type u} {m k n : Nat} {w : (Fin m → A) → A}
    {R : Set ((A × A) × (A × A))} (_hR : fullBridgeRelation w R)
    {p : (Fin (k + n) → A) → A}
    (_hp : Tame.LocalPolynomialsSpec.isPolynomialValue (OperationIdentitiesSpec.algebra w) p)
    (u v : Fin k → A) (x y : Fin n → A),
    p (Fin.append u x) = p (Fin.append u y) ↔ p (Fin.append v x) = p (Fin.append v y)

def sectionBijective : Prop :=
  ∀ {A : Type u} [Finite A] [Nonempty A] {m : Nat} {w : (Fin m → A) → A}
    {R : Set ((A × A) × (A × A))},
    3 ≤ m → OperationIdentitiesSpec.specialWNU w → fullBridgeRelation w R →
    ∀ (i : Fin m) (c : Fin m → A), Function.Bijective (fun a => w (Function.update c i a))

def freezeTwo : Prop :=
  ∀ {A : Type u} [Finite A] [Nonempty A] {m : Nat} {w : (Fin m → A) → A}
    {R : Set ((A × A) × (A × A))},
    3 ≤ m → OperationIdentitiesSpec.specialWNU w → fullBridgeRelation w R →
    ∀ (i j : Fin m) (_ : i ≠ j) (c : Fin m → A),
    let f := fun x : Fin 2 → A => w (Function.update (Function.update c i (x 0)) j (x 1))
    Tame.LocalPolynomialsSpec.isPolynomialValue (OperationIdentitiesSpec.algebra w) f ∧
      ∀ a : A, Function.Bijective (fun b => f ![a, b]) ∧
        Function.Bijective (fun b => f ![b, a])

def existsBinaryPolynomial : Prop :=
  ∀ {A : Type u} [Finite A] [Nonempty A] {m : Nat} {w : (Fin m → A) → A}
    {R : Set ((A × A) × (A × A))},
    3 ≤ m → OperationIdentitiesSpec.specialWNU w → fullBridgeRelation w R →
    ∃ f : (Fin 2 → A) → A,
      Tame.LocalPolynomialsSpec.isPolynomialValue (OperationIdentitiesSpec.algebra w) f ∧
      ∀ a : A, Function.Bijective (fun b => f ![a, b]) ∧
        Function.Bijective (fun b => f ![b, a])

end TopicsUA.CSP.Bridges.FullBridgePolynomialContextSpec
