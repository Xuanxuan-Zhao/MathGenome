import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.HausdorffData
import Mathlib.MeasureTheory.Measure.Count

open MeasureTheory Filter
open scoped ENNReal Topology

namespace A056.DiameterLimitSpec

def tendsto_HContent : Prop :=
  ∀ {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {s : ℝ}, 0 ≤ s → ∀ A : Set X,
      Tendsto (fun δ => HContent s δ A) (𝓝[>] 0) (𝓝 (H s A))

def H_isMetric : Prop :=
  ∀ {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {s : ℝ}, 0 ≤ s → (H (X := X) s).toOuterMeasure.IsMetric

def H_borel_le_caratheodory : Prop :=
  ∀ {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {s : ℝ}, 0 ≤ s → borel X ≤ (H (X := X) s).toOuterMeasure.caratheodory

def H_borel_hull : Prop :=
  ∀ {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {s : ℝ}, 0 ≤ s → ∀ A : Set X, ∃ B : Set X, A ⊆ B ∧ MeasurableSet B ∧ H s B = H s A

def H_zero : Prop :=
  ∀ {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X],
    H (X := X) 0 = Measure.count

end A056.DiameterLimitSpec
