import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GPoissonData

noncomputable section
open MeasureTheory
open scoped NNReal ENNReal
namespace A056

def halfEdgeIntegral {d : ℕ} (ξ : PointConfig d) (W : Set (E d)) (r : ℝ≥0) : ℝ≥0∞ :=
  (∫⁻ x in W, ∫⁻ y in W,
    Set.indicator {z | x ≠ z ∧ dist x z ≤ (r : ℝ)} (fun _ => (1 : ℝ≥0∞)) y
      ∂ξ.val ∂ξ.val) / 2

namespace GCountingKernelSpec
universe u

def measurable_config_lintegral : Prop :=
  ∀ {d : ℕ} {α : Type u} [MeasurableSpace α] {ξ : α → PointConfig d}
    {f : α × E d → ℝ≥0∞}, Measurable ξ → Measurable f →
    Measurable (fun a => ∫⁻ x, f (a, x) ∂(ξ a).val)

def measurable_ballCount : Prop :=
  ∀ {d : ℕ} (r : ℝ≥0), Measurable (fun p : PointConfig d × E d =>
    pointCount p.1 (Metric.closedBall p.2 (r : ℝ)))

def mem_booleanCoverage_iff : Prop :=
  ∀ {d : ℕ} (ξ : PointConfig d) (r : ℝ≥0) (x : E d),
    x ∈ booleanCoverage ξ r ↔ 1 ≤ pointCount ξ (Metric.closedBall x (r : ℝ))

def measurableSet_booleanCoverage : Prop :=
  ∀ {d : ℕ} (r : ℝ≥0), MeasurableSet {p : PointConfig d × E d | p.2 ∈ booleanCoverage p.1 r}

def measurable_coverageIndicator : Prop :=
  ∀ {d : ℕ} (r : ℝ≥0), Measurable
    (Set.indicator {p : PointConfig d × E d | p.2 ∈ booleanCoverage p.1 r}
      (fun _ => (1 : ℝ≥0∞)))

def measurable_halfEdgeIntegral : Prop :=
  ∀ {d : ℕ} {W : Set (E d)}, MeasurableSet W → ∀ r : ℝ≥0,
    Measurable (fun ξ : PointConfig d => halfEdgeIntegral ξ W r)

def halfEdgeIntegral_eq : Prop :=
  ∀ {d : ℕ} (ξ : PointConfig d) {W : Set (E d)}, MeasurableSet W →
    Bornology.IsBounded W → (∀ x ∈ W, ξ.val {x} ≤ 1) → ∀ r : ℝ≥0,
    halfEdgeIntegral ξ W r = (windowEdgeCount ξ W r : ℝ≥0∞)

end GCountingKernelSpec
end A056
