import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.FiniteInformation
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.EntropyFacts
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.Log.Base

open MeasureTheory
open scoped BigOperators

namespace ArithmeticShiftLaws.FiniteInformationSpec

universe u v w

open OrdinaryV89.ApEntropyDefsSpec
open ShiftLimits.EntropySpec (entropyBits conditionalEntropyBits)

abbrev EntropyFormula : Prop := ComplexShiftLimits.Companion.FiniteInformationSpec.EntropyFormula.{u}

def EntropyBitsFormula : Prop :=
  ∀ {α : Type*} [Fintype α] {p : α → ℝ}, IsProbabilityVector p →
    entropyBits p = -∑ a, p a * Real.logb 2 (p a)

def EntropyStrictConcavity : Prop :=
  ∀ {α : Type*} [Finite α],
    StrictConcaveOn ℝ {p : α → ℝ | IsProbabilityVector p} entropyReal

def EntropyBitsStrictConcavity : Prop :=
  ∀ {α : Type*} [Finite α],
    StrictConcaveOn ℝ {p : α → ℝ | IsProbabilityVector p} entropyBits

abbrev EntropySupportBound : Prop :=
  ComplexShiftLimits.Companion.FiniteInformationSpec.EntropySupportBound.{u}
abbrev EntropyBitsSupportBound : Prop := ShiftLimits.BitRulesSpec.entropySupportBoundStatement.{u}

abbrev CoveredKL : Prop := ComplexShiftLimits.Companion.FiniteInformationSpec.CoveredKL.{u}
abbrev UncoveredKL : Prop := ComplexShiftLimits.Companion.FiniteInformationSpec.UncoveredKL.{u}
abbrev GroupingDecreasesKL : Prop := ComplexShiftLimits.Companion.FiniteInformationSpec.GroupingDecreasesKL.{u, v}
abbrev Pinsker : Prop := ComplexShiftLimits.Companion.FiniteInformationSpec.Pinsker.{u}

abbrev ConditionalEntropyFormula : Prop :=
  ComplexShiftLimits.Companion.FiniteInformationSpec.ConditionalEntropyFormula.{u, v}

def ConditionalEntropyBitsFormula : Prop :=
  ∀ {Ω α : Type*} [m : MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSingletonClass α] [Fintype α] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {F : MeasurableSpace Ω} {C : Ω → α}, F ≤ m → Measurable[m] C →
    conditionalEntropyBits (m := m) μ F C =
      ∫ ω, entropyBits (conditionalLaw (m := m) μ F C ω) ∂μ

abbrev ConditionalChainRule : Prop :=
  ComplexShiftLimits.Companion.FiniteInformationSpec.ConditionalChainRule.{u, v, w}
abbrev ConditionalSubadditivity : Prop :=
  ComplexShiftLimits.Companion.FiniteInformationSpec.ConditionalSubadditivity.{u, v, w}
abbrev ConditioningDecreases : Prop :=
  ComplexShiftLimits.Companion.FiniteInformationSpec.ConditioningDecreases.{u, v}
abbrev PosteriorTower : Prop := ComplexShiftLimits.Companion.FiniteInformationSpec.PosteriorTower.{u, v}
abbrev ExpectedDivergence : Prop := ComplexShiftLimits.Companion.FiniteInformationSpec.ExpectedDivergence.{u, v}

abbrev ConditionalChainRuleBits : Prop := ComplexShiftLimits.EntropyFacts.Specs.ChainRule.{u, v, w}
abbrev ConditionalSubadditivityBits : Prop := ComplexShiftLimits.EntropyFacts.Specs.Subadditivity.{u, v, w}
abbrev ConditioningDecreasesBits : Prop := ComplexShiftLimits.EntropyFacts.Specs.ConditioningDecreases.{u, v}
abbrev ConditioningEqualityBits : Prop := ComplexShiftLimits.EntropyFacts.Specs.ConditioningEquality.{u, v}

def ConditioningEquality : Prop :=
  ∀ {Ω α : Type*} [m : MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSingletonClass α] [Finite α] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {F G : MeasurableSpace Ω} {C : Ω → α}, F ≤ G → G ≤ m → Measurable[m] C →
    (conditionalEntropyReal (m := m) μ G C = conditionalEntropyReal (m := m) μ F C ↔
      conditionalLaw (m := m) μ G C =ᵐ[μ] conditionalLaw (m := m) μ F C)

end ArithmeticShiftLaws.FiniteInformationSpec
