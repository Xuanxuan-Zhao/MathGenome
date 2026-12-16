import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingMessage
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingFamilySampling

open Filter MeasureTheory OrdinaryV89

namespace ShiftLimits.Coding.FamiliesSpec

open CodingModelSpec CodingObservableSpec CodingCodeSpec CodingTableSpec
open CodingTestsSpec CodingDescentSpec
open CodingSampleSpec (offset)
open CodingFamilySamplingSpec (RowStep CorrectMarginal rowScale supports samplingWeight deviation rate)

universe u v

/-- The finite product laws for the exponents, subsets, and level draws. -/
def TableLaws : Prop :=
  memExponentRangeStatement ∧
  exponentRangesEventuallyNonemptyStatement ∧
  subsetChoicesNonemptyStatement ∧
  subsetSpecificationStatement ∧
  scaleAtLastStatement ∧
  tableMassNonnegativeStatement ∧
  exponentLawNormalizedStatement ∧
  subsetLawNormalizedStatement ∧
  tableLawEventuallyNormalizedStatement ∧
  levelMassNonnegativeStatement ∧
  (∀ κ : ℝ, 0 < κ → κ < 1 → ∀ᶠ N : ℕ in atTop,
    ∀ (a : Table κ N) (j : Fin (height κ)), ∑ x : LevelDraw a j, levelMass a j x = 1)

/-- Draw the table first and then sample at its long cutoff. -/
def LongSampleLaw : Prop :=
  ∀ κ : ℝ, 0 < κ → κ < 1 → ∀ᶠ N : ℕ in atTop,
    ∀ {Ω : Type u} [MeasurableSpace Ω] (P : PrefixData Ω) (T : Cutoff),
      let μ := jointLaw (κ := κ) (N := N) (fun t =>
        if ht : 0 < t then P.M ⟨t, ht⟩ else 0) T.val
      μ Set.univ = 1 ∧
        ∀ (a : Table κ N) (S : Set Ω), MeasurableSet S →
          μ ({a} ×ˢ S) = ENNReal.ofReal (tableMass a) *
            P.M (CodingBackgroundSpec.longCutoff a T) S

/-- The scale, separation, step bounds and family sizes in Section 20. -/
def FamilyBounds : Prop :=
  CodingFamiliesSpec.nonemptyStatement ∧ CodingFamiliesSpec.scaleStatement ∧
  CodingFamiliesSpec.separationStatement ∧ CodingFamiliesSpec.stepsStatement ∧
  CodingFamiliesSpec.firstStepCountStatement ∧ CodingFamiliesSpec.coefficientsStatement ∧
  (∀ κ : ℝ, 0 < κ → κ < 1 → ∀ B : ℕ, validBase B →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ (a : Table κ N)
      (f : CodingFamiliesSpec.Family κ) (p : Nat.Primes), p ∈ CodingFamiliesSpec.primes B a f →
      (p.val : ℝ) / (CodingFamiliesSpec.primes B a f).card ≤
        C * Real.log N ^ 5 * (N : ℝ) ^ gamma κ)

/-- Test phases are uniform given the information preceding the padded message. -/
def InitialMessage : Prop :=
  CodingMessageSpec.conditionalPhasesStatement.{u} ∧
  CodingMessageSpec.positionsKnownStatement.{u} ∧ CodingMessageSpec.rowsReportedStatement.{u} ∧
  CodingMessageSpec.messageMemAlphabetStatement.{u} ∧ CodingMessageSpec.alphabetLogBoundStatement.{u}

/-- Quantitative sampling for finite-code words and shared-background decoded differences. -/
def SamplingBounds : Prop :=
  CodingFamilySamplingSpec.coprimeStatement.{u} ∧
  CodingFamilySamplingSpec.samplingStatement.{u,v} ∧
  CodingFamilySamplingSpec.pairStatement.{u,v} ∧
  CodingFamilySamplingSpec.rateStatement

/-- The estimate for the actual row decoder, with either one family or two distinct families. -/
def DecodedRowSampling : Prop :=
  ∀ (κ : ℝ), 0 < κ → κ < 1 → ∀ (B : ℕ), validBase B → ∀ (E : Finset ℕ),
    validDilates E → ∃ C : ℝ, 0 < C ∧
    ∀ {Ω : Type u} [MeasurableSpace Ω] {P : PrefixModel Ω}
      {length : ℕ → ℕ+} (O : Observable P) (data : ∀ j, Block P (length j)),
      absoluteCode O data κ → ∀ᶠ j : ℕ in atTop,
      ∀ (a : Table κ (length j).val) (s : ℕ+), RowStep a B E s →
      ∀ (f : CodingFamiliesSpec.Family κ) (g : Option (CodingFamiliesSpec.Family κ)),
      g ≠ some f → (∀ q ∈ supports B a f g, q.val.Coprime s.val) →
      ∀ {X : Type v} [MeasurableSpace X] (ν : Measure X) [IsProbabilityMeasure ν] (y : X → Ω),
      CorrectMarginal (data j) (rowScale a) ν y →
      (∫ x, deviation (data j) (rowScale a) s (samplingWeight B a f g) y
          (fun i x =>
            if hi : offset P s i (y x) < (length j).val * scale a then
              rowWord (data j) O (rowScale a) s (y x) ⟨offset P s i (y x), hi⟩
            else 0) x ∂ν) ≤ C * rate κ (length j).val

end ShiftLimits.Coding.FamiliesSpec
