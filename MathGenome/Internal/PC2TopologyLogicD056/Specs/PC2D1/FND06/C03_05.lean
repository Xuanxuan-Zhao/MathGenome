import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Analytic
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.BaireAlgebra
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.MeasureRegular

namespace PC2D1.FND06.Regularity.Expected
open Analytic MeasureTheory
universe u

def generated_baire : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [PolishSpace X] {s : Set X},
    MeasurableSet[MeasurableSpace.generateFrom {A : Set X | analytic A}] s →
    BaireMeasurableSet s

def coanalytic_baire : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [PolishSpace X] {s : Set X},
    coanalytic s → BaireMeasurableSet s

def generated_universal : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] [StandardBorelSpace X] {s : Set X},
    MeasurableSet[MeasurableSpace.generateFrom {A : Set X | standardAnalytic A}] s →
    ∀ μ : Measure X, SigmaFinite μ → NullMeasurableSet s μ

def coanalytic_universal : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] [StandardBorelSpace X] {s : Set X},
    standardCoanalytic s → ∀ μ : Measure X, SigmaFinite μ → NullMeasurableSet s μ

end PC2D1.FND06.Regularity.Expected
