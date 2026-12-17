import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.CharacterPhase

open scoped BigOperators

namespace ArithmeticShiftLaws.ACharacterLawsSpec

noncomputable section

/-- The positive integer with all prime-power factors at primes dividing q removed. -/
def stripModulusPrimes (q n : ℕ) : ℕ :=
  n / CoreSpec.primePart q.primeFactors n

/-- The inducing primitive character, bundled at its positive conductor. -/
def inducingModelCharacter {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    LocalUniformity.ModelCharacter :=
  ⟨⟨χ.conductor, Nat.pos_of_ne_zero χ.conductor_ne_zero⟩,
    χ.primitiveCharacter, χ.primitiveCharacter_isPrimitive⟩

abbrev stripModulusPrimesType := type_of% @stripModulusPrimes
abbrev inducingModelCharacterType := type_of% @inducingModelCharacter

def characterStar_apply_coprimeStatement : Prop :=
  ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (n : ℕ),
    0 < n → n.Coprime q →
    (CharacterPhaseSpec.characterStar χ n : ℂ) = χ (n : ZMod q)

def characterStar_apply_stripModulusPrimesStatement : Prop :=
  ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (n : ℕ), 0 < n →
    0 < stripModulusPrimes q n ∧ (stripModulusPrimes q n).Coprime q ∧
    (CharacterPhaseSpec.characterStar χ n : ℂ) =
      χ (stripModulusPrimes q n : ZMod q)

def inducingModelCharacter_changeLevelStatement : Prop :=
  ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
    (↑(inducingModelCharacter χ).level : ℕ) = CharacterPhaseSpec.characterConductor χ ∧
    ∃ h : (↑(inducingModelCharacter χ).level : ℕ) ∣ q,
      (inducingModelCharacter χ).character.changeLevel h = χ

def inducingModelCharacter_applyStatement : Prop :=
  ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (a : ℤ), IsCoprime a (q : ℤ) →
    (inducingModelCharacter χ).character (a : ZMod (inducingModelCharacter χ).level) =
      χ (a : ZMod q)

def characterStar_eq_modelStatement : Prop :=
  ∀ (ξ : LocalUniformity.ModelCharacter),
    CharacterPhaseSpec.characterStar ξ.character = ShiftLimits.Phase.characterStar ξ

def characterStar_eq_inducingModel_of_coprimeStatement : Prop :=
  ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (n : ℕ),
    0 < n → n.Coprime q →
    CharacterPhaseSpec.characterStar χ n =
      ShiftLimits.Phase.characterStar (inducingModelCharacter χ) n

def primeDistance_change_modulus_primesStatement : Prop :=
  ∀ {q : ℕ} [NeZero q] (N : ℕ) (f g g' : CoreSpec.Phase),
    (∀ p : ℕ, p.Prime → ¬ p ∣ q → g p = g' p) →
    |CharacterPhaseSpec.primeDistance N f g - CharacterPhaseSpec.primeDistance N f g'| ≤
      4 * ∑ p ∈ q.primeFactors, (1 : ℝ) / (p : ℝ)

def primeDistance_inducingModelStatement : Prop :=
  ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (N : ℕ)
    (f : CoreSpec.Phase) (t : ℝ),
    |CharacterPhaseSpec.primeDistance N f
        (fun n => (CharacterPhaseSpec.characterStar χ * CharacterPhaseSpec.twist t) n) -
      CharacterPhaseSpec.primeDistance N f
        (fun n => (ShiftLimits.Phase.characterStar (inducingModelCharacter χ) *
          CharacterPhaseSpec.twist t) n)| ≤
      4 * ∑ p ∈ q.primeFactors, (1 : ℝ) / (p : ℝ)

end

end ArithmeticShiftLaws.ACharacterLawsSpec
