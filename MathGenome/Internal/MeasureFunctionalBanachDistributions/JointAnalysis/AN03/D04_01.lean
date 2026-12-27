import Mathlib.Topology.MetricSpace.Polish
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.NullMeasurable
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

open MeasureTheory

universe u v

namespace JointAnalysis.AN03.D04_01

def analyticSet {X : Type u} [TopologicalSpace X] [PolishSpace X] (A : Set X) : Prop :=
  ∃ F : Set (X × (ℕ → ℕ)), IsClosed F ∧ A = Prod.fst '' F

def universallyMeasurableSet {X : Type u} [TopologicalSpace X] [PolishSpace X]
    (A : Set X) : Prop :=
  letI : MeasurableSpace X := borel X
  ∀ μ : Measure X, IsFiniteMeasure μ →
    MeasurableSet[eventuallyMeasurableSpace (borel X) (ae μ)] A

def universallyMeasurable {X : Type u} {Y : Type v} [TopologicalSpace X] [PolishSpace X]
    [TopologicalSpace Y] (f : X → Y) : Prop :=
  ∀ B : Set Y, MeasurableSet[borel Y] B → universallyMeasurableSet (f ⁻¹' B)

end JointAnalysis.AN03.D04_01
