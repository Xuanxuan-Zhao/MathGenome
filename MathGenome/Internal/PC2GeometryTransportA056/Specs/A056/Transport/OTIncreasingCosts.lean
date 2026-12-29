import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.AN20_C02_01

open MeasureTheory
open scoped ENNReal
noncomputable section
namespace A056.OT

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

def cappedProductDist (z w : X × Y) : ℝ≥0∞ :=
  min 1 (edist z.1 w.1) + min 1 (edist z.2 w.2)

def costMinorant (c : X × Y → EReal) (n : ℕ) (z : X × Y) : ℝ≥0∞ :=
  min n (⨅ w, (c w).toENNReal + n * cappedProductDist z w)

def minorantCost (c : X × Y → EReal) (n : ℕ) (z : X × Y) : EReal :=
  costMinorant c n z

namespace Spec

def costMinorant_bounds : Prop :=
  ∀ {X Y : Type*} [MetricSpace X] [MetricSpace Y] (c : X × Y → EReal) (n : ℕ),
    (∀ z, costMinorant c n z ≤ n) ∧
    (∀ z w, costMinorant c n z ≤ costMinorant c n w + n * cappedProductDist z w) ∧
    ((∀ z, c z = ⊤) → ∀ z, costMinorant c n z = n)

def minorantCost_increases : Prop :=
  ∀ {X Y : Type*} [MetricSpace X] [MetricSpace Y] {c : X × Y → EReal},
    LowerSemicontinuous c → (∀ z, 0 ≤ c z) →
    Monotone (minorantCost c) ∧ ∀ z, (⨆ n, minorantCost c n z) = c z

def kantorovich_minorantCost : Prop :=
  ∀ {X Y : Type*} [MetricSpace X] [MetricSpace Y] [CompleteSpace X] [CompleteSpace Y]
    [TopologicalSpace.SeparableSpace X] [TopologicalSpace.SeparableSpace Y]
    [Nonempty X] [Nonempty Y] [MeasurableSpace X] [MeasurableSpace Y]
    [BorelSpace X] [BorelSpace Y]
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) {c : X × Y → EReal},
    LowerSemicontinuous c → (∀ z, 0 ≤ c z) →
    Monotone (fun n => kantorovich (minorantCost c n) μ ν) ∧
    (⨆ n, kantorovich (minorantCost c n) μ ν) = kantorovich c μ ν

end Spec
end A056.OT
