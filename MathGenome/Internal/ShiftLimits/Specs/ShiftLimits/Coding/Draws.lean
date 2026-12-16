import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingScores

open Filter MeasureTheory OrdinaryV89
open scoped BigOperators ENNReal Topology

namespace ShiftLimits.Coding.DrawsSpec

open CodingDrawsSpec

noncomputable section

abbrev dyadicPrimesHalfOpenStatement : Prop := PrimeCountsSpec.dyadicPrimesHalfOpenStatement
abbrev weightedMertensStatement : Prop := PrimeCountsSpec.weightedMertensStatement
abbrev reciprocalPrimeIntervalStatement : Prop := PrimeCountsSpec.reciprocalPrimeIntervalStatement

abbrev memBinsStatement : Prop := CodingDrawsSpec.memBinsStatement
abbrev memBinPrimesStatement : Prop := CodingDrawsSpec.memBinPrimesStatement
abbrev memAuxiliaryPrimesStatement : Prop := CodingDrawsSpec.memAuxiliaryPrimesStatement
abbrev multiplierLawZeroStatement : Prop := CodingDrawsSpec.multiplierLawZeroStatement
abbrev auxiliaryLawSingletonStatement : Prop := CodingDrawsSpec.auxiliaryLawSingletonStatement
abbrev singleMarkLawZeroStatement : Prop := CodingDrawsSpec.singleMarkLawZeroStatement
abbrev singleMarkLawPositiveStatement : Prop := CodingDrawsSpec.singleMarkLawPositiveStatement
abbrev valuationNatCorrectStatement : Prop := CodingDrawsSpec.valuationNatCorrectStatement
abbrev translatedCoordinatesNonzeroStatement : Prop := CodingDrawsSpec.translatedCoordinatesNonzeroStatement

abbrev validDrawsStatement : Prop := CodingBinsSpec.validDrawsStatement
abbrev separatedPrimesStatement : Prop := CodingBinsSpec.separatedPrimesStatement
abbrev binCountLimitStatement : Prop := CodingBinsSpec.binCountLimitStatement
abbrev binSizeBoundsStatement : Prop := CodingBinsSpec.binSizeBoundsStatement
abbrev binsOutgrowWalkStatement : Prop := CodingBinsSpec.binsOutgrowWalkStatement
abbrev primeDrawBoundStatement : Prop := CodingBinsSpec.primeDrawBoundStatement
abbrev pairComparisonStatement : Prop := CodingBinsSpec.pairComparisonStatement
abbrev poolMassLimitStatement : Prop := CodingBinsSpec.poolMassLimitStatement
abbrev middleMassLimitStatement : Prop := CodingBinsSpec.middleMassLimitStatement
abbrev poolProductLimitStatement : Prop := CodingBinsSpec.poolProductLimitStatement
abbrev multiplierSizesStatement : Prop := CodingBinsSpec.multiplierSizesStatement

abbrev dilationStatement : Prop := CodingScoresSpec.dilationStatement
abbrev markMomentStatement : Prop := CodingScoresSpec.markMomentStatement
abbrev localMomentBoundStatement : Prop := CodingScoresSpec.localMomentBoundStatement
abbrev momentProductStatement : Prop := CodingScoresSpec.momentProductStatement


/-- The mass of a prime selected through its unique dyadic bin. -/
def stepLawSingletonStatement : Prop :=
  ∀ (H : ℕ) (C : ℝ) (i : ℕ), i ∈ bins H C → ∀ p ∈ binPrimes i,
    stepLaw H C {p} = ((binCount H C : ℝ≥0∞)⁻¹) * ((binSize i : ℝ≥0∞)⁻¹)

def auxiliaryFactorStatement : Prop :=
  ∀ H d : ℕ, d ∈ auxiliaryFactors H ↔
    Squarefree d ∧ d.primeFactors.card = auxiliaryCount H ∧
      d.primeFactors ⊆ (auxiliaryPrimes H).map ⟨Subtype.val, Subtype.val_injective⟩

def multiplierSupportStatement : Prop :=
  ∀ C D : ℝ, 1 < D → D + 20 < C →
    ∀ᶠ H : ℕ in atTop, ∀ j ≤ walkLength H C,
      ∀ᵐ b ∂multiplierLaw H C j, AdmissibleMultiplier H C b

def markSupportStatement : Prop :=
  ∀ C D : ℝ, 1 < D → D + 20 < C →
    ∀ᶠ H : ℕ in atTop, ∀ᵐ w ∂marksLaw H C D, ∀ p, w p ∈ Set.Icc 0 1

/-- A common Haar-conull set works for every translated residue and every pool prime. -/
def scoreIncrementStatement : Prop :=
  ∀ (H : ℕ) (C : ℝ), ∀ᵐ z ∂ProfiniteInt.haar,
    ∀ (i : ℤ) (w : Marks H C), (∀ q, w q ∈ Set.Icc 0 1) → ∀ p : pool H C,
      score H C w (z + (i : ProfiniteInt)) + w p ≤
        score H C w ((p.val.val : ProfiniteInt) * (z + (i : ProfiniteInt)))

open scoped Classical in
/-- The score depends on each mark with slope equal to the divisibility indicator. -/

def scoreChangeStatement : Prop :=
  ∀ (H : ℕ) (C : ℝ) (w w' : Marks H C) (p : pool H C),
    (∀ q ≠ p, w q = w' q) → ∀ z : ProfiniteInt,
      score H C w' z - score H C w z =
        if ProfiniteInt.Divides p.val.val z then w' p - w p else 0

/-- The positive moment in the paper, expressed as a nonnegative integral. -/
def scoreMomentBoundStatement : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ C D : ℝ, 1 < D → D + 20 < C →
    ∀ᶠ H : ℕ in atTop,
      (∫⁻ w, (∫⁻ z, ENNReal.ofReal (logHeight H ^ (D * score H C w z))
        ∂ProfiniteInt.haar) ∂marksLaw H C D) ≤ ENNReal.ofReal K

end

end ShiftLimits.Coding.DrawsSpec
