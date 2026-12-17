import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.PrimitiveParts
import Mathlib.NumberTheory.Padics.RingHoms

namespace ComplexShiftLimits.TranslatedUnitsSpec

local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.prop⟩

/-- Evaluate the finite character through the compatible residue of a p-adic integer. -/
noncomputable def evaluate {p : Nat.Primes} {e : ℕ}
    (χ : DirichletCharacter ℂ (p.val ^ e)) (x : OrdinaryV89.PrimeIntegers p) : ℂ :=
  χ (PadicInt.toZModPow e x)

/-- The divisibility form of the valuation test also covers the zero shift. -/
def admissible {p : Nat.Primes} (e : ℕ) (a : OrdinaryV89.PrimeIntegers p) : Prop :=
  (p.val : OrdinaryV89.PrimeIntegers p) ^ (if p.val = 2 then e - 2 else e) ∣ a

def IsTranslated {p : Nat.Primes} {e f : ℕ}
    (χ : DirichletCharacter ℂ (p.val ^ e)) (ψ : DirichletCharacter ℂ (p.val ^ f))
    (a : OrdinaryV89.PrimeIntegers p) (c : ℂ) : Prop :=
  ∀ y : (OrdinaryV89.PrimeIntegers p)ˣ,
    evaluate ψ ((y : OrdinaryV89.PrimeIntegers p) + a) = c * evaluate χ y

def Classification : Prop :=
  ∀ (p : Nat.Primes) (e f : ℕ) (χ : DirichletCharacter ℂ (p.val ^ e))
    (ψ : DirichletCharacter ℂ (p.val ^ f)),
    χ.IsPrimitive → ψ.IsPrimitive →
    ∀ (a : OrdinaryV89.PrimeIntegers p), (p.val : OrdinaryV89.PrimeIntegers p) ∣ a →
    ∀ c : ℂ, IsTranslated χ ψ a c →
      f = e ∧ c = (evaluate χ (1 - a))⁻¹ ∧ admissible e a ∧
      ∀ z : (OrdinaryV89.PrimeIntegers p)ˣ,
        evaluate ψ z = evaluate χ ((z : OrdinaryV89.PrimeIntegers p) - a) /
          evaluate χ (1 - a)

def Existence : Prop :=
  ∀ (p : Nat.Primes) (e : ℕ) (χ : DirichletCharacter ℂ (p.val ^ e)),
    χ.IsPrimitive →
    ∀ (a : OrdinaryV89.PrimeIntegers p), (p.val : OrdinaryV89.PrimeIntegers p) ∣ a →
    ((∃ ψ : DirichletCharacter ℂ (p.val ^ e),
      ψ.IsPrimitive ∧ IsTranslated χ ψ a (evaluate χ (1 - a))⁻¹) ↔ admissible e a)

end ComplexShiftLimits.TranslatedUnitsSpec
