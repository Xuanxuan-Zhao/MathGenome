import Mathlib.Topology.MetricSpace.Polish
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.NullMeasurable
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

open MeasureTheory

universe u v

namespace Specs.JointAnalysis.AN03.D04_01

def analyticSetType := ∀ {X : Type u} [TopologicalSpace X] [PolishSpace X], Set X → Prop

def analyticSetValue {X : Type u} [TopologicalSpace X] [PolishSpace X] (A : Set X) : Prop :=
  ∃ F : Set (X × (ℕ → ℕ)), IsClosed F ∧ A = Prod.fst '' F

def universallyMeasurableSetType :=
  ∀ {X : Type u} [TopologicalSpace X] [PolishSpace X], Set X → Prop

def universallyMeasurableSetValue {X : Type u} [TopologicalSpace X] [PolishSpace X]
    (A : Set X) : Prop :=
  letI : MeasurableSpace X := borel X
  ∀ μ : Measure X, IsFiniteMeasure μ →
    MeasurableSet[eventuallyMeasurableSpace (borel X) (ae μ)] A

def universallyMeasurableType :=
  ∀ {X : Type u} {Y : Type v} [TopologicalSpace X] [PolishSpace X] [TopologicalSpace Y],
    (X → Y) → Prop

def universallyMeasurableValue {X : Type u} {Y : Type v} [TopologicalSpace X] [PolishSpace X]
    [TopologicalSpace Y] (f : X → Y) : Prop :=
  ∀ B : Set Y, MeasurableSet[borel Y] B → universallyMeasurableSetValue (f ⁻¹' B)

end Specs.JointAnalysis.AN03.D04_01
