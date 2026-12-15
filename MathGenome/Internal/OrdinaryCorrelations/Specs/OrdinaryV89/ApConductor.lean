import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.DirichletCharacter.Basic

open scoped BigOperators
open DirichletCharacter

namespace OrdinaryV89.ApConductorSpec

universe u v

/-- Factoring a unit-group character through a surjection is equivalent to being
trivial on the kernel, and the descended character is unique. -/
def CharacterDescent : Prop :=
  ∀ {G : Type u} {H : Type v} [Group G] [Group H]
    (f : G →* H), Function.Surjective f → ∀ χ : G →* ℂˣ,
      (∀ x, f x = 1 → χ x = 1) ↔ ∃! ψ : H →* ℂˣ, ψ.comp f = χ

def UnitsReduction : Prop :=
  ∀ {d q : ℕ} [NeZero q] (h : d ∣ q), Function.Surjective (ZMod.unitsMap h)

def FactorsThroughIffKernel : Prop :=
  ∀ {d q : ℕ} [NeZero q] (h : d ∣ q) (χ : DirichletCharacter ℂ q),
    χ.FactorsThrough d ↔ ∀ x, ZMod.unitsMap h x = 1 → χ (x : ZMod q) = 1

/-- The prime-power factors are uniquely determined by the product on units. -/
def PrimePowerFactors : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
    ∃! ψ : (p : q.primeFactors) → DirichletCharacter ℂ ((p : ℕ) ^ q.factorization p),
      ∀ x : (ZMod q)ˣ, χ (x : ZMod q) =
        ∏ p : q.primeFactors, ψ p (ZMod.unitsMap (Nat.ordProj_dvd q p) x)

/-- Each local conductor is the power with the least inducing exponent.
Their product induces the global character and divides every inducing level. -/
def ConductorFromLocalExponents : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (ψ : (p : q.primeFactors) → DirichletCharacter ℂ ((p : ℕ) ^ q.factorization p)),
    (∀ x : (ZMod q)ˣ, χ (x : ZMod q) =
      ∏ p : q.primeFactors, ψ p (ZMod.unitsMap (Nat.ordProj_dvd q p) x)) →
    ∃ b : q.primeFactors → ℕ,
      (∀ p : q.primeFactors, IsLeast {a : ℕ | a ≤ q.factorization p ∧
        (ψ p).FactorsThrough ((p : ℕ) ^ a)} (b p) ∧
        (ψ p).conductor = (p : ℕ) ^ b p) ∧
      χ.conductor = (∏ p : q.primeFactors, (p : ℕ) ^ b p) ∧
      χ.FactorsThrough (∏ p : q.primeFactors, (p : ℕ) ^ b p) ∧
      (∀ d, d ∣ q → (χ.FactorsThrough d ↔ (∏ p : q.primeFactors, (p : ℕ) ^ b p) ∣ d))

/-- Inducing pairs are compared in the dependent sum of the level and character. -/
def PrimitiveInducing : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
    χ.conductor ≠ 0 ∧ χ.primitiveCharacter.IsPrimitive ∧
    changeLevel χ.conductor_dvd_level χ.primitiveCharacter = χ ∧
    ∃! pair : Σ d : ℕ, DirichletCharacter ℂ d,
      ∃ h : pair.1 ∣ q, pair.2.IsPrimitive ∧ changeLevel h pair.2 = χ

def Induction : Prop :=
  ∀ {d q : ℕ} [NeZero q] (h : d ∣ q) (χ : DirichletCharacter ℂ d) (a : ℤ),
    (changeLevel h χ).conductor = χ.conductor ∧
    (IsCoprime a (q : ℤ) → changeLevel h χ (a : ZMod q) = χ (a : ZMod d)) ∧
    (¬ IsCoprime a (q : ℤ) → changeLevel h χ (a : ZMod q) = 0)

def InductionTrans : Prop :=
  ∀ {c d q : ℕ} (h : c ∣ d) (k : d ∣ q) (χ : DirichletCharacter ℂ c),
    changeLevel (h.trans k) χ = changeLevel k (changeLevel h χ)

def PrimitivePairsOfAgreement : Prop :=
  ∀ {d e q : ℕ} [NeZero q] (hd : d ∣ q) (he : e ∣ q)
    (χ : DirichletCharacter ℂ d) (ψ : DirichletCharacter ℂ e),
    (∀ x : (ZMod q)ˣ, χ (ZMod.unitsMap hd x) = ψ (ZMod.unitsMap he x)) →
    (⟨χ.conductor, χ.primitiveCharacter⟩ : Σ n : ℕ, DirichletCharacter ℂ n) =
      ⟨ψ.conductor, ψ.primitiveCharacter⟩

def LevelOne : Prop :=
  (∀ u : (ZMod 1)ˣ, u = 1) ∧
    (∀ χ : DirichletCharacter ℂ 1, χ.IsPrimitive ∧ ∀ a : ZMod 1, χ a = 1) ∧
    (∀ f : (1 : ℕ).primeFactors → ℕ, (∏ p, f p) = 1)

def Totient : Prop :=
  ∀ (q : ℕ) [NeZero q], Fintype.card (ZMod q)ˣ = q.totient

end OrdinaryV89.ApConductorSpec
