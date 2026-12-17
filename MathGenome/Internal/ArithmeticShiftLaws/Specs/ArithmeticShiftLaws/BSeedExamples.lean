import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.BCodingData
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.DivisorWeightLaws
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.SublinearSeed

open MeasureTheory ProbabilityTheory OrdinaryV89
open scoped BigOperators

namespace ArithmeticShiftLaws.BSeedExamplesSpecs

noncomputable section

universe u

open BCodingDataSpecs (decoderInformationValue divisorLawValue valuationCutoffValue usesPrimesValue weightValue
  quotientValue blockValue blockErrorValue seedValue seedWeightValue seedErrorValue
  seedMessageEntropyValue seedEntropyValue)
open BPrefixModelSpecs (prefixModelValue observableValue wordValue)
open ResidueSpecs (haarValue profiniteIntValue)
open CodingModelSpec (Cutoff)
open CodingZeroEntropy.Specs (unitCutoff)

def singleDivisorStatement : Prop :=
  ComplexShiftLimits.Companion.DivisorWeightLawsSpec.singleDivisor

/-- Applies both to the initial weight `ρ` and to the final weight `U`. -/
def weightMomentsStatement : Prop :=
  ∀ {P : Finset Nat.Primes} (π : divisorLawValue) (w : valuationCutoffValue P),
    (∫ z, weightValue π w z ∂haarValue) = (∫ z, w.toFun z ∂haarValue) ∧
    (∫ z, w.toFun z ∂haarValue) ≤ 1 ∧
    ∀ M : ℝ, (∀ z, weightValue π w z ≤ M) →
      (∫ z, weightValue π w z ^ 2 ∂haarValue) ≤ M

def weightDilationStatement : Prop :=
  ∀ {P : Finset Nat.Primes} (π : divisorLawValue) (w : valuationCutoffValue P),
    usesPrimesValue π P → ∀ s : ℕ+, (∀ p ∈ P, ¬p.val ∣ (s : ℕ)) →
      (∀ z : profiniteIntValue, weightValue π w (((s : ℕ) : profiniteIntValue) * z) =
        weightValue π w z) ∧
      (∀ z : profiniteIntValue, ProfiniteInt.Divides (s : ℕ) z →
        weightValue π w (quotientValue s z) = weightValue π w z)

/-- The factor `a` in each summand implements conditioning on the shifted
divisibility class. The cutoff is evaluated at the quotient. -/
def prefixConditioningStatement : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] (A : prefixModelValue Ω) (t : Cutoff)
    {P : Finset Nat.Primes} (π : divisorLawValue) (w : valuationCutoffValue P)
    (i : ℤ) (f : Ω → ℝ), Integrable f (A.M t) →
    (∫ x, CodingWeightSpec.weight π w (A.z x + (i : profiniteIntValue)) * f x ∂A.M t) =
      ∑ a ∈ π.mass.support, π.mass a *
        (∫ x, w.toFun (quotientValue a (A.z x + (i : profiniteIntValue))) * f x
          ∂cond (A.M t) {x | ProfiniteInt.Divides (a : ℕ) (A.z x + (i : profiniteIntValue))})

/-- The block loss is the average over a uniform position and a sampled
divisor. The decoded word is shared by all divisors. -/
def blockSamplingStatement : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {A : prefixModelValue Ω} {N : ℕ+}
    (D : blockValue A N) (O : observableValue A) (r : ℕ),
    blockErrorValue D O r =
      (∑ i : Fin (N : ℕ), ∑ a ∈ D.law.mass.support, D.law.mass a *
        (∫ x, D.w₀.toFun (quotientValue a (A.z x + (i.val : profiniteIntValue))) *
          |wordValue O (N : ℕ) x i - D.B x i| ^ r
          ∂cond (A.M D.T) {x | ProfiniteInt.Divides (a : ℕ) (A.z x + (i.val : profiniteIntValue))})) /
        ((N : ℕ) : ℝ)

def fullWordSeedsStatement : Prop :=
  ComplexShiftLimits.Companion.SublinearSeedSpec.fullWordSeeds.{u}

def hasSeedsOfSublinearEntropyStatement : Prop :=
  ComplexShiftLimits.Companion.SublinearSeedSpec.hasSeedsOfSublinearEntropy.{u}

/-- The original seed is read at cutoff one in the new units, with the
same weight, code, prior, loss and conditional message entropy. -/
def normalizeSeedPrefixStatement : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {A : prefixModelValue Ω}
    {O : observableValue A} {η : ℝ} (s : seedValue O η),
    ∃ Q : prefixModelValue Ω,
      CodingScaleSpec.Rescales A Q s.T₀.val s.T₀.property ∧ Q.M unitCutoff = A.M s.T₀ ∧
      ∃ O' : observableValue Q, O'.V = O.V ∧ O'.χ = O.χ ∧
        Q.toPrefixData.Readable Q.toPrefixData.completedSpace s.message ∧
        Q.toPrefixData.Readable (decoderInformationValue Q.toPrefixData s.F₀ s.message) s.Y ∧
        seedErrorValue O' unitCutoff (seedWeightValue s) s.Y =
          seedErrorValue O s.T₀ (seedWeightValue s) s.Y ∧
        seedMessageEntropyValue Q.toPrefixData unitCutoff s.F₀ s.message = seedEntropyValue s

end

end ArithmeticShiftLaws.BSeedExamplesSpecs
