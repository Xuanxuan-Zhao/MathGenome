import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Chowla
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ResidueSampling
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Recovery
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ZeroBackground

open Filter MeasureTheory
open scoped Topology ENNReal

namespace ComplexShiftLimits.OpeningPairSpec

open ShiftSpec ResidueSpec
open ChowlaSpec (liouvilleValue SignSample signSampleLaw)

noncomputable section

def twoPrime : Nat.Primes := ⟨2, Nat.prime_two⟩

def amplifiedLiouville (n : Positive) : ℂ :=
  (max 1 (n.val.factorization 2) : ℕ) * liouvilleValue n

abbrev amplifiedLiouvilleType := type_of% @amplifiedLiouville

def arithmeticStatement : Prop :=
  IsCompletelyMultiplicative liouvilleValue ∧
    IsMultiplicative amplifiedLiouville ∧
    (∀ n : Positive, n.val.Prime →
      amplifiedLiouville n = liouvilleValue n ∧ liouvilleValue n = -1) ∧
    amplifiedLiouville 4 = 2 ∧ amplifiedLiouville 4 ≠ amplifiedLiouville 2 ^ 2 ∧
    ∀ R : ℝ, ∃ n : Positive, R < ‖amplifiedLiouville n‖

def amplitude (z : ProfiniteInt) (h : ℤ) : ℕ :=
  max 1 (valuation twoPrime (translate h z))

def observation (x : SignSample) : Path (ℂ × ℂ) :=
  fun h => ((x.2 h : ℂ), (amplitude x.1 h : ℂ) * (x.2 h : ℂ))

def pairLaw : ProcessLaw (ℂ × ℂ) := signSampleLaw.map observation

def jointLimitStatement : Prop :=
  IsFullShiftLimit (extend (fun n => (liouvilleValue n, amplifiedLiouville n))) pairLaw

def cappedArithmetic (k : ℕ) (n : Positive) : ℂ :=
  (max 1 (min k (n.val.factorization 2)) : ℕ) * liouvilleValue n

def errorProbability (k : ℕ) (h : ℤ) (N : Positive) : ℝ≥0∞ :=
  (uniformPrefix N : Measure ℕ) {n |
    extend amplifiedLiouville ((n : ℤ) + h) ≠ extend (cappedArithmetic k) ((n : ℤ) + h)}

def truncationStatement : Prop :=
  ∀ (k : ℕ) (h : ℤ), ∃ a : ℝ≥0∞, a ≤ ((2 : ℝ≥0∞) ^ k)⁻¹ ∧
    Tendsto (errorProbability k h) atTop (𝓝 a) ∧
    residueHaar {z | amplitude z h ≠ max 1 (min k (valuation twoPrime (translate h z)))} ≤
      ((2 : ℝ≥0∞) ^ k)⁻¹

def cappedReadingStatement : Prop :=
  ∀ k : ℕ, ∃ F : ZMod (2 ^ k) → ℕ,
    (∀ n : Positive, F (n.val : ZMod (2 ^ k)) = min k (n.val.factorization 2)) ∧
    (∀ᵐ z ∂residueHaar, ∀ h : ℤ,
      F (residue (2 ^ k) (translate h z)) = min k (valuation twoPrime (translate h z)))

def magnitudeClassesStatement : Prop :=
  ∀ᵐ x ∂(signSampleLaw : Measure SignSample), ∀ (k : ℕ), 2 ≤ k → ∀ h : ℤ,
    (k : ℝ) ≤ ‖(observation x h).2‖ ↔
      (h : ZMod (2 ^ k)) = -residue (2 ^ k) x.1

abbrev Past (j : Positive) := {h : ℤ // h ≤ -((j : ℕ) : ℤ)}

def pastRecoveryStatement : Prop :=
  ∀ (k : ℕ), 2 ≤ k → ∀ j : Positive,
    ∃ D : (Past j → ℂ) → ZMod (2 ^ k), Measurable D ∧
      ∀ᵐ x ∂(signSampleLaw : Measure SignSample),
        D (fun h => (observation x h.val).2) = residue (2 ^ k) x.1

abbrev LiftedPath := Path (ProfiniteInt × ℂ)

def liftObservation (weighted : Bool) (x : SignSample) : LiftedPath :=
  fun h => (translate h x.1, if weighted then (observation x h).2 else (observation x h).1)

def liftedLaw (weighted : Bool) : ProcessLaw (ProfiniteInt × ℂ) :=
  signSampleLaw.map (liftObservation weighted)

def scalarPath (x : LiftedPath) : Path ℂ := fun h => (x h).2

def signOf (z : ℂ) : ℂ := z / (‖z‖ : ℂ)

def decodedPair (x : LiftedPath) : Path (ℂ × ℂ) :=
  fun h => (signOf ((x h).2), (x h).2)

def dyadicCoordinates (x : LiftedPath) (k : ℕ) : ZMod (2 ^ (k + 2)) :=
  residue (2 ^ (k + 2)) (x 0).1

@[instance_reducible]
def dyadicField : MeasurableSpace LiftedPath :=
  EntropySpec.completedField (liftedLaw true : Measure LiftedPath)
    (MeasurableSpace.comap dyadicCoordinates inferInstance)

def entropyStatement : Prop :=
  EntropySpec.processEntropy ((liftedLaw false).map scalarPath) = 1 ∧
    EntropySpec.processEntropy ((liftedLaw true).map scalarPath) = 1 ∧
    EntropySpec.processEntropy pairLaw = 1

def pinskerStatement : Prop :=
  (liftedLaw true).map decodedPair = pairLaw ∧
    EntropySpec.IsPinskerField (liftedLaw true) (MeasurableSpace.comap scalarPath inferInstance)
      dyadicField ∧
    EntropySpec.IsPinskerField (liftedLaw true) (MeasurableSpace.comap decodedPair inferInstance)
      dyadicField ∧
    EntropySpec.IsPinskerField (liftedLaw false) (MeasurableSpace.comap scalarPath inferInstance)
      (EntropySpec.completedField (liftedLaw false : Measure LiftedPath) ⊥)

/-- The same limit expressed using just the Haar dyadic coordinate and the independent signs. -/
def dyadicModelStatement : Prop :=
  let ν : ProbabilityMeasure (OrdinaryV89.PrimeIntegers twoPrime × Path Circle) :=
    ⟨(LocalUniformity.Compatible.haar twoPrime.val).prod
      (ShiftLimits.ProcessSpec.iid ShiftLimits.SignHarmonicsSpec.fairSign :
        Measure (Path Circle)), inferInstance⟩
  pairLaw = ν.map (fun x h =>
    ((x.2 h : ℂ),
      (max 1 (x.1 + (h : OrdinaryV89.PrimeIntegers twoPrime)).valuation : ℕ) * (x.2 h : ℂ)))

end
end ComplexShiftLimits.OpeningPairSpec
