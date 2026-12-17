import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.PrefixModel
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.DivisorWeights
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingSeed
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingScale

open MeasureTheory OrdinaryV89

namespace ComplexShiftLimits.Companion.InitialCodeDataSpec

open CodingModelSpec (PrefixData PrefixModel Cutoff)
open CodingObservableSpec (Observable)
open CodingSeedSpec (decoderInformation)

noncomputable section

universe u

abbrev completedPrefixType := CodingSeedSpec.completedPrefixType.{u}
abbrev decoderInformationType := CodingSeedSpec.decoderInformationType.{u}
abbrev messageEntropyType := CodingSeedSpec.messageEntropyType.{u}
abbrev weightedErrorType := CodingSeedSpec.weightedErrorType.{u}
abbrev seedType := CodingSeedSpec.seedType.{u}
abbrev rhoType := CodingSeedSpec.rhoType.{u}
abbrev entropyType := CodingSeedSpec.entropyType.{u}
abbrev hasSeedsType := CodingSeedSpec.hasSeedsType.{u}

def completedPrefixValue : completedPrefixType.{u} := @CodingSeedSpec.completedPrefix
def decoderInformationValue : decoderInformationType.{u} := @CodingSeedSpec.decoderInformation
def messageEntropyValue : messageEntropyType.{u} := @CodingSeedSpec.messageEntropy
def weightedErrorValue : weightedErrorType.{u} := @CodingSeedSpec.weightedError
def seedValue : seedType.{u} := @CodingSeedSpec.Seed
def rhoValue : rhoType.{u} := @CodingSeedSpec.Seed.rho
def entropyValue : entropyType.{u} := @CodingSeedSpec.Seed.K₀
def hasSeedsValue : hasSeedsType.{u} := @CodingSeedSpec.HasSeeds

def completedPrefixApply : Prop := CodingSeedSpec.completedPrefixApplyStatement.{u}
def completedPrefixProbability : Prop := CodingSeedSpec.completedPrefixProbabilityStatement.{u}
def decoderInformationLeCompleted : Prop :=
  CodingSeedSpec.decoderInformationLeCompletedStatement.{u}

/-- A bounded decoder on a prefix, with the trace of its decoder information,
extends to a bounded readable decoder on the whole space. -/
def extendPrefixDecoder : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] (P : PrefixData Ω) (t : Cutoff) (F : ℝ)
    {k n : ℕ} (C : Ω → Fin k) (Y : P.cutoffEvent t → Fin n → ℝ),
    @Measurable (P.cutoffEvent t) (Fin n → ℝ)
      ((decoderInformation P F C).comap Subtype.val) _ Y →
    (∀ x i, |Y x i| ≤ 1) →
    ∃ Z : Ω → Fin n → ℝ,
      P.Readable (decoderInformation P F C) Z ∧
      (∀ x : P.cutoffEvent t, Z x = Y x) ∧
      (∀ x i, |Z x i| ≤ 1)

/-- Temporary units for a fixed seed, in which its original prefix is the unit
prefix. The change of units preserves the prior information and signed letters. -/
def normalizeSeedPrefix : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {P : PrefixModel Ω}
    {O : Observable P} {η : ℝ} (s : CodingSeedSpec.Seed O η),
    ∃ Q : PrefixModel Ω,
      CodingScaleSpec.Rescales P Q s.T₀.val s.T₀.property ∧
      Q.M (CodingRawSpec.integerCutoff 0) = P.M s.T₀

end

end ComplexShiftLimits.Companion.InitialCodeDataSpec
