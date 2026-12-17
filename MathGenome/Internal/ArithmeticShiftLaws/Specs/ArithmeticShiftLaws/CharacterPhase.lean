import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.Core
import Mathlib.Algebra.Order.Floor.Semiring

open scoped BigOperators

namespace ArithmeticShiftLaws.CharacterPhaseSpec

noncomputable section

/-- The least level through which the character on units factors. -/
def characterConductor {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) : ℕ :=
  χ.conductor

/-- A character is primitive at its own modulus. -/
def IsPrimitiveCharacter {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) : Prop :=
  characterConductor χ = q

/-- The completion preserves the prime values at primes coprime to the modulus. -/
def characterStar {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    CoreSpec.CompletePhase :=
  ShiftLimits.Phase.ofPrimeValues fun p =>
    if h : p.Prime ∧ ¬ p ∣ q then
      ⟨χ (p : ZMod q), mem_sphere_zero_iff_norm.mpr (by
        have hu := ZMod.isUnit_prime_of_not_dvd h.1 h.2
        rw [← hu.unit_spec]
        exact χ.unit_norm_eq_one hu.unit)⟩
    else 1

/-- The Archimedean phase with frequency `t`. -/
def twist (t : ℝ) : CoreSpec.CompletePhase :=
  ShiftLimits.Phase.twist t

/-- Squared prime distance for circle-valued functions, including multiplicative phases. -/
def primeDistance (N : ℕ) (f g : CoreSpec.Phase) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, ‖(f p : ℂ) - (g p : ℂ)‖ ^ 2 / (p : ℝ)

/-- Squared prime distance through a real cutoff. -/
def primeDistanceAt (Y : ℝ) (f g : CoreSpec.Phase) : ℝ :=
  primeDistance ⌊Y⌋₊ f g

abbrev characterConductorType := type_of% @characterConductor
abbrev IsPrimitiveCharacterType := type_of% @IsPrimitiveCharacter
abbrev characterStarType := type_of% @characterStar
abbrev twistType := type_of% @twist
abbrev primeDistanceType := type_of% @primeDistance
abbrev primeDistanceAtType := type_of% @primeDistanceAt

def characterConductor_isLeastStatement : Prop :=
  ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
    IsLeast {d : ℕ | χ.FactorsThrough d} (characterConductor χ)

def characterStar_apply_primeStatement : Prop :=
  ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (p : ℕ), p.Prime →
    (characterStar χ p : ℂ) = if p ∣ q then 1 else χ (p : ZMod q)

def characterStar_modulus_oneStatement : Prop :=
  ∀ χ : DirichletCharacter ℂ 1, characterStar χ = 1

def twist_applyStatement : Prop :=
  ∀ (t : ℝ) (n : ℕ), 0 < n →
    (twist t n : ℂ) = Complex.exp (Complex.I * (t : ℂ) * (Real.log (n : ℝ) : ℂ))

def primeDistance_eq_deltaStatement : Prop :=
  ∀ (N : ℕ) (f g : CoreSpec.CompletePhase),
    primeDistance N (fun n => f n) (fun n => g n) = ShiftLimits.Phase.delta N f g

def primeDistanceAt_eq_deltaStatement : Prop :=
  ∀ (Y : ℝ) (f g : CoreSpec.CompletePhase),
    primeDistanceAt Y (fun n => f n) (fun n => g n) = ShiftLimits.Phase.delta ⌊Y⌋₊ f g

end

end ArithmeticShiftLaws.CharacterPhaseSpec
