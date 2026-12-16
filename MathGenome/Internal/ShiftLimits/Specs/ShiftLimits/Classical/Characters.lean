import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.NumberTheory.DirichletCharacter.Bounds

open scoped BigOperators
open DirichletCharacter

namespace ShiftLimits.Classical.CharactersSpec

universe u v

/-- On a positive level a complex character takes unit-circle values on units
and is extended by zero on the other residues. -/
def CharacterValues : Prop :=
  ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
    (∀ x : (ZMod q)ˣ, ‖χ (x : ZMod q)‖ = 1) ∧
    (∀ x : ZMod q, ¬ IsUnit x → χ x = 0)

def UnitsReduction : Prop :=
  ∀ {d q : ℕ} [NeZero q] (hd : d ∣ q), Function.Surjective (ZMod.unitsMap hd)

def CharacterDescent : Prop :=
  ∀ {G : Type u} {H : Type v} [Group G] [Group H]
    (f : G →* H), Function.Surjective f → ∀ χ : G →* ℂˣ,
      (∀ x, f x = 1 → χ x = 1) ↔ ∃! ψ : H →* ℂˣ, ψ.comp f = χ

def FactorsThroughIffKernel : Prop :=
  ∀ {d q : ℕ} [NeZero q] (hd : d ∣ q) (χ : DirichletCharacter ℂ q),
    χ.FactorsThrough d ↔ ∀ x, ZMod.unitsMap hd x = 1 → χ (x : ZMod q) = 1

def PrimePowerFactors : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
    ∃! ψ : (p : q.primeFactors) → DirichletCharacter ℂ ((p : ℕ) ^ q.factorization p),
      ∀ x : (ZMod q)ˣ, χ (x : ZMod q) =
        ∏ p : q.primeFactors, ψ p (ZMod.unitsMap (Nat.ordProj_dvd q p) x)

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

def PrimitiveLocalFactors : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
    ∀ (ψ : (p : q.primeFactors) → DirichletCharacter ℂ ((p : ℕ) ^ q.factorization p)),
    (∀ x : (ZMod q)ˣ, χ (x : ZMod q) =
      ∏ p : q.primeFactors, ψ p (ZMod.unitsMap (Nat.ordProj_dvd q p) x)) →
    ∀ p, (ψ p).IsPrimitive

def PrimitiveInducing : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
    χ.conductor ≠ 0 ∧ χ.primitiveCharacter.IsPrimitive ∧
    changeLevel χ.conductor_dvd_level χ.primitiveCharacter = χ ∧
    ∃! pair : Σ d : ℕ, DirichletCharacter ℂ d,
      ∃ h : pair.1 ∣ q, pair.2.IsPrimitive ∧ changeLevel h pair.2 = χ

def PrimitivePairsOfAgreement : Prop :=
  ∀ {d e q : ℕ} [NeZero q] (hd : d ∣ q) (he : e ∣ q)
    (χ : DirichletCharacter ℂ d) (ψ : DirichletCharacter ℂ e),
    (∀ x : (ZMod q)ˣ, χ (ZMod.unitsMap hd x) = ψ (ZMod.unitsMap he x)) →
    (⟨χ.conductor, χ.primitiveCharacter⟩ : Σ n : ℕ, DirichletCharacter ℂ n) =
      ⟨ψ.conductor, ψ.primitiveCharacter⟩

def DistinctZeroExtensions : Prop :=
  ∃ (d e q : ℕ) (hd : d ∣ q) (he : e ∣ q),
    0 < q ∧ ∃ (χ : DirichletCharacter ℂ d) (ψ : DirichletCharacter ℂ e),
      (∀ x : (ZMod q)ˣ, χ (ZMod.unitsMap hd x) = ψ (ZMod.unitsMap he x)) ∧
      ∃ a : ℤ, χ (a : ZMod d) ≠ ψ (a : ZMod e)

def LevelOne : Prop :=
  (∀ u : (ZMod 1)ˣ, u = 1) ∧
    (∀ χ : DirichletCharacter ℂ 1, χ.IsPrimitive ∧ ∀ a : ZMod 1, χ a = 1) ∧
    (∀ f : (1 : ℕ).primeFactors → ℕ, (∏ p, f p) = 1)

def Totient : Prop :=
  ∀ (q : ℕ) [NeZero q], Fintype.card (ZMod q)ˣ = q.totient

def PrimitiveIffLastLayer : Prop :=
  ∀ {p e : ℕ}, p.Prime → 2 ≤ e → ∀ χ : DirichletCharacter ℂ (p ^ e),
    χ.IsPrimitive ↔
      ∃ z : ℤ, χ (1 + ((p ^ (e - 1) : ℕ) : ZMod (p ^ e)) * (z : ZMod (p ^ e))) ≠ 1

def PrincipalUnitAddition : Prop :=
  ∀ {p e a : ℕ}, a < e → e ≤ 2 * a → ∀ x y : ℤ,
    ((p ^ a : ℕ) : ℤ) ∣ x → ((p ^ a : ℕ) : ℤ) ∣ y →
    IsUnit (1 + (x : ZMod (p ^ e))) ∧
      (1 + (x : ZMod (p ^ e))) * (1 + (y : ZMod (p ^ e))) = 1 + ((x + y : ℤ) : ZMod (p ^ e))

def PrimitivePrincipalUnitPhase : Prop :=
  ∀ {p e a : ℕ}, p.Prime → a < e → e ≤ 2 * a →
    ∀ χ : DirichletCharacter ℂ (p ^ e), χ.IsPrimitive →
      ∃ c : ℤ, ¬ (p : ℤ) ∣ c ∧
        ∀ x : ℤ, ((p ^ a : ℕ) : ℤ) ∣ x →
          χ (1 + (x : ZMod (p ^ e))) =
            Complex.exp ((↑(2 * Real.pi * ((c : ℝ) * (x : ℝ) / (p ^ e : ℝ))) : ℂ) * Complex.I)

end ShiftLimits.Classical.CharactersSpec
