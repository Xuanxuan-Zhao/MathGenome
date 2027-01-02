import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.C06_07
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.C06_01
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.D01_01
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.MeasureRegular

namespace PC2D1.FND06.D01_07
open FND05.SequenceTrees GameRules MeasureTheory Projective C06_07
universe u

def Expected.regularity : Prop :=
  (∀ A : Set Baire, Analytic.analytic A → Determined (C06_01.full A)) →
  ∀ {X : Type u} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    (A : Set X),
    (sigma 2 A → PerfectSetProperty A ∧ BaireMeasurableSet A ∧
      ∀ μ : Measure X, SigmaFinite μ → NullMeasurableSet A μ) ∧
    (Projective.pi 2 A → BaireMeasurableSet A ∧
      ∀ μ : Measure X, SigmaFinite μ → NullMeasurableSet A μ)

end PC2D1.FND06.D01_07
