import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.C03_05

namespace PC2D1.FND06.C05_02.Expected
open Analytic MeasureTheory
universe u v

def selection : Prop :=
  ∀ {X : Type u} {Y : Type v} [mX : MeasurableSpace X] [StandardBorelSpace X]
    [mY : MeasurableSpace Y] [StandardBorelSpace Y]
    (P : Set (X × Y)), standardAnalytic P →
    let D := {x : X | ∃ y, (x, y) ∈ P}
    ∃ f : D → Y, (∀ x, (x.val, f x) ∈ P) ∧
      Measurable[(MeasurableSpace.generateFrom {A : Set X | standardAnalytic A}).comap (Subtype.val : D → X), mY] f ∧
      ∀ B : Set Y, MeasurableSet B → ∃ A : Set X,
        Subtype.val ⁻¹' A = f ⁻¹' B ∧ MeasurableSet[MeasurableSpace.generateFrom {S : Set X | standardAnalytic S}] A ∧
        (∀ μ : Measure X, SigmaFinite μ → NullMeasurableSet A μ) ∧
        (∀ [t : TopologicalSpace X] [PolishSpace X] [BorelSpace X], BaireMeasurableSet A)

end PC2D1.FND06.C05_02.Expected
