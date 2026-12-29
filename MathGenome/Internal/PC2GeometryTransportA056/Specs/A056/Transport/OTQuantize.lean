import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.AN20_C01_01
import Mathlib.MeasureTheory.Measure.Prod

open MeasureTheory
open scoped ENNReal
noncomputable section
namespace A056.OT
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {n m : ℕ}

structure Quantizer (X : Type*) [MeasurableSpace X] (n : ℕ) where
  point : Fin n → X
  cell : X → Fin n
  measurable : Measurable cell

namespace Quantizer
def mass (q : Quantizer X n) (μ : Measure X) (i : Fin n) :=
  μ.real (q.cell ⁻¹' {i})

def move [MetricSpace X] (q : Quantizer X n) (x : X) :=
  min 1 (dist x (q.point (q.cell x)))

def feasible (q : Quantizer X n) (r : Quantizer Y m) (μ : Measure X) (ν : Measure Y)
    (w : Fin n → Fin m → ℝ) : Prop :=
  (∀ i j, 0 ≤ w i j) ∧ (∀ i, ∑ j, w i j = q.mass μ i) ∧
    (∀ j, ∑ i, w i j = r.mass ν j)

def value (q : Quantizer X n) (r : Quantizer Y m) (c : X × Y → ℝ)
    (w : Fin n → Fin m → ℝ) :=
  ∑ i, ∑ j, w i j * c (q.point i, r.point j)

def project (q : Quantizer X n) (r : Quantizer Y m) (π : Measure (X × Y))
    (i : Fin n) (j : Fin m) :=
  π.real ((q.cell ⁻¹' {i}) ×ˢ (r.cell ⁻¹' {j}))

def fiber (q : Quantizer X n) (μ : Measure X) (i : Fin n) :=
  (μ (q.cell ⁻¹' {i}))⁻¹ • μ.restrict (q.cell ⁻¹' {i})

def lift (q : Quantizer X n) (r : Quantizer Y m) (μ : Measure X) (ν : Measure Y)
    (w : Fin n → Fin m → ℝ) :=
  ∑ i, ∑ j, ENNReal.ofReal (w i j) • (q.fiber μ i).prod (r.fiber ν j)
end Quantizer

def Spec.quantize : Prop :=
  ∀ {X Y : Type*} [MetricSpace X] [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    [Nonempty X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [CompleteSpace Y] [TopologicalSpace.SeparableSpace Y]
    [Nonempty Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) (c : X × Y → ℝ) (L δ : ℝ),
    0 ≤ L → 0 < δ → (∃ B, ∀ z, |c z| ≤ B) →
    (∀ z t, |c z - c t| ≤ L * (min 1 (dist z.1 t.1) + min 1 (dist z.2 t.2))) →
    ∃ (n m : ℕ) (q : Quantizer X n) (r : Quantizer Y m),
      (∫ x, q.move x ∂(μ : Measure X)) + (∫ y, r.move y ∂(ν : Measure Y)) ≤ δ ∧
      (∀ π ∈ couplings μ ν, q.feasible r μ ν (q.project r π) ∧
        |(∫ z, c z ∂(π : Measure (X × Y))) - q.value r c (q.project r π)| ≤ L * δ) ∧
      (∀ w, q.feasible r μ ν w → ∃ π ∈ couplings μ ν,
        (π : Measure (X × Y)) = q.lift r μ ν w ∧ q.project r π = w ∧
        |(∫ z, c z ∂(π : Measure (X × Y))) - q.value r c w| ≤ L * δ) ∧
      ∃ w, q.feasible r μ ν w ∧ (∀ v, q.feasible r μ ν v → q.value r c w ≤ q.value r c v) ∧
        ((q.value r c w - L * δ : ℝ) : EReal) ≤ kantorovich (fun z => (c z : EReal)) μ ν ∧
        kantorovich (fun z => (c z : EReal)) μ ν ≤ ((q.value r c w + L * δ : ℝ) : EReal)
end A056.OT
