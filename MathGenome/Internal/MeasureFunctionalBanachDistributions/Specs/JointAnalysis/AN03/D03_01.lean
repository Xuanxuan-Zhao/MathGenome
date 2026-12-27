import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.Tightness

open MeasureTheory TopologicalSpace
open scoped ENNReal

namespace Specs.JointAnalysis.AN03.D03_01

universe u

def regular : Prop :=
  ∀ {S : Type u} [MetricSpace S] [CompleteSpace S] [SeparableSpace S]
    [MeasurableSpace S] [BorelSpace S] (μ : FiniteMeasure S)
    (E : Set S), MeasurableSet E → ∀ ε : ℝ, 0 < ε →
      ∃ K U : Set S, IsCompact K ∧ IsOpen U ∧ K ⊆ E ∧ E ⊆ U ∧
        (μ : Measure S) (E \ K) < ENNReal.ofReal ε ∧
        (μ : Measure S) (U \ E) < ENNReal.ofReal ε

def tight : Prop :=
  ∀ {S : Type u} [MetricSpace S] [CompleteSpace S] [SeparableSpace S]
    [MeasurableSpace S] [BorelSpace S] (μ : FiniteMeasure S), Tightness.TightValue μ

end Specs.JointAnalysis.AN03.D03_01
