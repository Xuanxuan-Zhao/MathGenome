import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.TranslatedUnits
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.FrozenData

namespace ComplexShiftLimits.DyadicImageSpec

open TranslatedUnitsSpec
open scoped BigOperators

local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.prop⟩

abbrev twoPrime : Nat.Primes := ⟨2, Nat.prime_two⟩

/-- The image on principal units at depth `max 1 (e - 2)`. -/
def PrincipalUnitImage : Prop :=
  ∀ (e : ℕ) (χ : DirichletCharacter ℂ (2 ^ e)), χ.IsPrimitive →
    ∀ ζ : Circle,
      (∃ b : OrdinaryV89.PrimeIntegers twoPrime,
        evaluate (p := twoPrime) χ
          (1 + (2 : OrdinaryV89.PrimeIntegers twoPrime) ^ max 1 (e - 2) * b) = (ζ : ℂ)) ↔
      ζ ^ (if 4 ≤ e then 4 else if e = 2 ∨ e = 3 then 2 else 1) = 1

open Classical in
/-- Bad-prime translations in CRT coordinates of a fixed conductor. Primes
outside the conductor have trivial local characters and contribute one. -/
def BadPrimeProducts : Prop :=
  ∀ (q : ShiftSpec.Positive) (B : Set Nat.Primes)
    (χ : (p : (q : ℕ).primeFactors) → DirichletCharacter ℂ ((p : ℕ) ^ (q : ℕ).factorization p)),
    (∀ p, (χ p).IsPrimitive) → ∀ ζ : Circle,
    (∃ (ψ : (p : (q : ℕ).primeFactors) → DirichletCharacter ℂ ((p : ℕ) ^ (q : ℕ).factorization p))
      (c : (q : ℕ).primeFactors → Circle),
      (∀ p, (ψ p).IsPrimitive) ∧
      (∀ p : (q : ℕ).primeFactors, let P : Nat.Primes := ⟨p, Nat.prime_of_mem_primeFactors p.2⟩
        if P ∈ B then
          ∃ a : OrdinaryV89.PrimeIntegers P, (P.val : OrdinaryV89.PrimeIntegers P) ∣ a ∧
            IsTranslated (p := P) (χ p) (ψ p) a (c p : ℂ)
        else ψ p = χ p ∧ c p = 1) ∧
      (∏ p, c p) = ζ) ↔ ζ ∈ FrozenDataSpec.dyadicRotationGroup q B

/-- The primitive local characters can be chosen independently, with their
product giving the unit values of a primitive character of level `q`. -/
def AssemblePrimitive : Prop :=
  ∀ (q : ℕ) [NeZero q]
    (χ : (p : q.primeFactors) → DirichletCharacter ℂ ((p : ℕ) ^ q.factorization p)),
    (∀ p, (χ p).IsPrimitive) →
    ∃ ψ : DirichletCharacter ℂ q, ψ.IsPrimitive ∧
      ∀ x : (ZMod q)ˣ, ψ.toUnitHom x =
        ∏ p : q.primeFactors, (χ p).toUnitHom (ZMod.unitsMap (Nat.ordProj_dvd q p) x)

/-- With the dyadic character fixed, the shift test is stricter. -/
def FixedDyadicCharacter : Prop :=
  ∀ (e : ℕ) (χ : DirichletCharacter ℂ (2 ^ e)), χ.IsPrimitive →
    ∀ a : OrdinaryV89.PrimeIntegers twoPrime, (2 : OrdinaryV89.PrimeIntegers twoPrime) ∣ a →
      ((∃ c : ℂ, IsTranslated (p := twoPrime) χ χ a c) ↔
        (2 : OrdinaryV89.PrimeIntegers twoPrime) ^ (e - 1) ∣ a)

end ComplexShiftLimits.DyadicImageSpec
