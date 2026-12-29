import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.RotationData
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.DensityData

noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology

namespace A056.ConeEvents
variable {n d k : ℕ}

def projectedCone (x : E n) (V : G n d) (W : G n k) (s : ℝ) : Set (E n) :=
  {z | ‖perpProj V (z - x)‖ < s * ‖perpProj W (z - x)‖}

def coneUpper (m : ℕ) (μ : Measure (E n)) (δ : ℝ) (x : E n)
    (C : ℝ → Set (E n)) : ℝ≥0∞ :=
  limsup (fun s : ℝ => ⨆ r ∈ Set.Ioo 0 δ,
    μ (Metric.ball x r ∩ C s) / ENNReal.ofReal (r * s) ^ m) (𝓝[>] 0)

def secondPoint (A : Set (E n)) (δ : ℝ) (x : E n) (V : G n d) : Prop :=
  ∃ z ∈ A, z ≠ x ∧ z ∈ Metric.ball x δ ∧ z - x ∈ planeSubspace V

def eventsBorel {T : Type} [MeasurableSpace T] (u : T → ℝ≥0∞) (b : T → Prop) : Prop :=
  Measurable u ∧ MeasurableSet {t | b t} ∧
    MeasurableSet {t | u t = 0 ∨ u t = ∞ ∨ b t}

def fullSpec : Prop :=
  ∀ {n m : ℕ}, 0 < m → m < n → ∀ {A : Set (E n)}, IsCompact A → H m A < ∞ →
    ∀ {δ : ℝ}, 0 < δ →
    eventsBorel (fun p : E n × G n (n-m) =>
      coneUpper m ((H m).restrict A) δ p.1 (X p.1 p.2))
      (fun p => secondPoint A δ p.1 p.2)

def projectedSpec : Prop :=
  ∀ {n m : ℕ}, 0 < m → m < n → ∀ {A : Set (E n)}, IsCompact A → H m A < ∞ →
    ∀ {δ : ℝ}, 0 < δ →
    eventsBorel (fun p : E n × G n (n-m) × G n (n-m-1) =>
      coneUpper m ((H m).restrict A) δ p.1 (projectedCone p.1 p.2.1 p.2.2))
      (fun p => secondPoint A δ p.1 p.2.1)

end A056.ConeEvents
