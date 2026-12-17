import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.EData
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ACharacterLaws

open LocalUniformity
open scoped BigOperators

namespace ArithmeticShiftLaws.ENormalizationsSpec

open ACubeDataSpec (aValue blockGowersValue cubesValue intervalCubesValue intervalGowersValue)
open CharacterPhaseSpec (characterStar primeDistanceAt twist)

def windowCubeCountStatement : Prop :=
  ∀ (s : ℕ) (x H : ℝ),
    (intervalCubesValue s ⟨x, H⟩).card =
      (cubesValue s (⌊x + H⌋ - ⌊x⌋).toNat).card

def translateWindowStatement : Prop :=
  ∀ (s : ℕ) (x H : ℝ) (f : ℤ → ℂ),
    intervalGowersValue s ⟨x, H⟩ f =
      blockGowersValue s (⌊x + H⌋ - ⌊x⌋).toNat (fun i => f (⌊x⌋ + 1 + i))

def unitCellStatement : Prop :=
  ∀ (s H : ℕ) (f : ℕ → ℂ) (u : ℕ) (x : ℝ),
    0 < u → (u : ℝ) - 1 ≤ x → x < (u : ℝ) →
      intervalGowersValue s ⟨x, H⟩ (zeroExtend f) = aValue s H f (u : ℤ)

def meanLocalGowersStatement : Prop :=
  ∀ (s H : ℕ) (f : ℕ → ℂ) (X : ℕ),
    EDataSpec.meanLocalGowers s f X H =
      (∑ u ∈ Finset.Ioc X (2 * X), aValue s H f (u : ℤ)) / (X : ℝ)

/-- The NT-LU prime summand uses the original primitive character. -/
def primeSummandStatement : Prop :=
  ∀ (f : CoreSpec.CompletePhase) (ξ : ModelCharacter) (t : ℝ) (p : ℕ),
    p.Prime → ¬ p ∣ ξ.character.conductor →
    ‖(f p : ℂ) - ((characterStar ξ.character * twist t) p : ℂ)‖ ^ 2 / (p : ℝ) =
      2 * ((1 - ((f p : ℂ) * conjugate (characterTwist ξ.character t p)).re) / (p : ℝ))

/-- Comparison of the full squared distances, including the conductor primes. -/
def primeDistanceStatement : Prop :=
  ∀ (f : CoreSpec.CompletePhase) (ξ : ModelCharacter) (t X : ℝ),
    |primeDistanceAt X (fun n => f n) (fun n => (characterStar ξ.character * twist t) n) -
      2 * pretentiousDistanceSq f.toArithmeticSequence (characterTwist ξ.character t) X| ≤
        4 * ∑ p ∈ ξ.character.conductor.primeFactors, (1 : ℝ) / (p : ℝ)

def roughPrimeCoprimeStatement : Prop :=
  ∀ (X : ℝ) (a : EDataSpec.ModelPair), EDataSpec.AdmissiblePair X a →
    ∀ (p : ℕ), p.Prime → EDataSpec.roughCutoff X < (p : ℝ) →
      p.Coprime a.xi.character.conductor

def roughDistanceStatement : Prop :=
  ∀ (f : CoreSpec.CompletePhase) (X : ℝ) (a : EDataSpec.ModelPair),
    EDataSpec.AdmissiblePair X a →
    EDataSpec.roughDistance X f.toArithmeticSequence a =
      2 * roughDistanceSq X (EDataSpec.roughCutoff X) f.toArithmeticSequence a.xi.character a.tau

def roughPairDistanceStatement : Prop :=
  ∀ (X : ℝ) (a b : EDataSpec.ModelPair), EDataSpec.AdmissiblePair X a →
    EDataSpec.AdmissiblePair X b →
    EDataSpec.roughPairDistance X a b =
      2 * roughDistanceSq X (EDataSpec.roughCutoff X)
        (characterTwist a.xi.character a.tau) b.xi.character b.tau

end ArithmeticShiftLaws.ENormalizationsSpec
