import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Entropy
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Laws.BitRules
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Laws.PastRate

open Filter MeasureTheory
open scoped Topology
open OrdinaryV89.ApEntropyDefsSpec (conditionalLaw)

namespace ComplexShiftLimits.EntropyFacts.Specs

open EntropySpec (conditionalEntropyBits)

universe u v w

def ChainRule : Prop := ShiftLimits.BitRulesSpec.conditionalEntropyChainRuleStatement.{u, v, w}
def Subadditivity : Prop := ShiftLimits.BitRulesSpec.conditionalEntropySubadditiveStatement.{u, v, w}
def LetterRangeBound : Prop := ShiftLimits.BitRulesSpec.letterEntropyRangeBoundStatement.{u, v}
def ConditionalSupportBound : Prop := ShiftLimits.BitRulesSpec.conditionalEntropySupportBoundStatement.{u, v}
def ConditioningDecreases : Prop := ShiftLimits.BitRulesSpec.conditionalEntropyDecreasesStatement.{u, v}

/-- A finite variable's conditional entropy is bounded by the log of its range. -/
def ConditionalRangeBound : Prop :=
  ∀ {Ω α : Type*} [m : MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Finite α] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {G : MeasurableSpace Ω} {A : Ω → α}, G ≤ m → Measurable[m] A →
    0 ≤ conditionalEntropyBits (m := m) μ G A ∧
      conditionalEntropyBits (m := m) μ G A ≤ Real.logb 2 ((Set.range A).ncard : ℝ)

/-- Enlarging the field preserves entropy exactly when the posterior is unchanged. -/
def ConditioningEquality : Prop :=
  ∀ {Ω α : Type*} [m : MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Finite α] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {F G : MeasurableSpace Ω} {A : Ω → α}, F ≤ G → G ≤ m → Measurable[m] A →
    (conditionalEntropyBits (m := m) μ G A = conditionalEntropyBits (m := m) μ F A ↔
      conditionalLaw (m := m) μ G A =ᵐ[μ] conditionalLaw (m := m) μ F A)

/-- A finite observation has zero conditional entropy exactly when it has a
version measurable in the conditioning field. -/
def ZeroIffRecoverable : Prop :=
  ∀ {Ω α : Type*} [m : MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Finite α] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {G : MeasurableSpace Ω} {A : Ω → α}, G ≤ m → Measurable[m] A →
    (conditionalEntropyBits (m := m) μ G A = 0 ↔ ∃ R : Ω → α, Measurable[G] R ∧ R =ᵐ[μ] A)

/-- Conditioning along increasing fields converges to conditioning on their join. -/
def IncreasingLimit : Prop :=
  ∀ {Ω α : Type*} [m : MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Finite α] (μ : Measure Ω) [IsProbabilityMeasure μ] {A : Ω → α}, Measurable[m] A →
    ∀ F : ℕ → MeasurableSpace Ω, (∀ n, F n ≤ m) → Monotone F →
    Tendsto (fun n => conditionalEntropyBits (m := m) μ (F n) A) atTop
      (𝓝 (conditionalEntropyBits (m := m) μ (⨆ n, F n) A))

def BlockRateLimit : Prop := ShiftLimits.PastRateSpec.entropyRateTendstoStatement.{u}
def RateEqPast : Prop := ShiftLimits.PastRateSpec.entropyRateEqPastStatement.{u}

end ComplexShiftLimits.EntropyFacts.Specs
