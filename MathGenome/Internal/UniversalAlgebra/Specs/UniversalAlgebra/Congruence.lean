import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Signatures
import Mathlib.Order.Setoid.Basic

universe s u

namespace UniversalAlgebra

/-- Each basic operation sends coordinatewise related tuples to related outputs.
For a nullary operation this requires the constant value to be related to itself. -/
def Compatible {S : Signature.{s}} {A : Type u} (M : Algebra S A)
    (R : A → A → Prop) : Prop :=
  ∀ (σ : S.Symbol) (a b : Fin (S.arity σ) → A),
    (∀ i, R (a i) (b i)) → R (M.op σ a) (M.op σ b)

/-- A congruence is a compatible equivalence relation on the carrier of an algebra. -/
structure Congruence {S : Signature.{s}} {A : Type u} (M : Algebra S A)
    extends Setoid A where
  compatible : Compatible M r

namespace Congruence

variable {S : Signature.{s}} {A : Type u} {M : Algebra S A}

instance : CoeFun (Congruence M) (fun _ => A → A → Prop) where
  coe θ := θ.r

theorem toSetoid_injective : Function.Injective (toSetoid (M := M)) := by
  intro θ φ h
  cases θ
  cases φ
  cases h
  rfl

/-- Inclusion is inherited from the partial order on equivalence relations. -/
instance : PartialOrder (Congruence M) :=
  PartialOrder.lift toSetoid toSetoid_injective

end Congruence

namespace CongruenceSpec

def CompatibilityType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} (M : Algebra S A) (R : A → A → Prop),
    Compatible M R ↔
      ∀ (σ : S.Symbol) (a b : Fin (S.arity σ) → A),
        (∀ i : Fin (S.arity σ), R (a i) (b i)) → R (M.op σ a) (M.op σ b)

def OfSetoidType :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A} (t : Setoid A),
    (∀ (σ : S.Symbol) (a b : Fin (S.arity σ) → A),
      (∀ i, t.r (a i) (b i)) → t.r (M.op σ a) (M.op σ b)) → Congruence M

def ofSetoidValue : OfSetoidType.{s, u} :=
  fun t h => { toSetoid := t, compatible := h }

def ExtType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A} {θ φ : Congruence M},
    (∀ x y : A, θ.toSetoid.r x y ↔ φ.toSetoid.r x y) → θ = φ

def LeType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A} {θ φ : Congruence M},
    θ ≤ φ ↔ ∀ ⦃x y : A⦄, θ.toSetoid.r x y → φ.toSetoid.r x y

end CongruenceSpec
end UniversalAlgebra
