import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.PD
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.C06_07
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.MeasureRegular

namespace PC2D1.FND06.D01_08.Expected
open MeasureTheory Projective
universe u v

def sets : Prop :=
  PD → ∀ {X : Type u} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {A : Set X}, projective A →
    C06_07.PerfectSetProperty A ∧ BaireMeasurableSet A ∧
    ∀ μ : Measure X, SigmaFinite μ → NullMeasurableSet A μ

def functions : Prop :=
  PD → ∀ {X : Type u} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {Y : Type v} [TopologicalSpace Y]
    [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y] (f : X → Y),
    projective {p : X × Y | f p.1 = p.2} →
    (∀ V : Set Y, MeasurableSet V → BaireMeasurableSet (f ⁻¹' V)) ∧
    ∀ μ : Measure X, SigmaFinite μ → NullMeasurable f μ
end PC2D1.FND06.D01_08.Expected
