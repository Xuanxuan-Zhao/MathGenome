import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.MeasureRegular

open MeasureTheory TopologicalSpace
open scoped ENNReal

namespace Specs.PC2D1.FND06

universe u v

def costOfContinuityRegularity : Prop :=
  finiteBorelTight.{u} ∧ compactInnerRegular.{u} ∧ universalMeasurabilityTests.{u}

def lusinCompact : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    {Y : Type v} [TopologicalSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y] (μ : Measure X) [IsFiniteMeasure μ]
    (f : X → Y), NullMeasurable f μ → ∀ ε : ℝ≥0∞, 0 < ε →
    ∃ K : Set X, IsCompact K ∧ μ Kᶜ < ε ∧ ContinuousOn f K

end Specs.PC2D1.FND06
