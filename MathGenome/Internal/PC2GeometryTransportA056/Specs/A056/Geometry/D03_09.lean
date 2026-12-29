import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GIidEdges

open MeasureTheory ProbabilityTheory
open scoped NNReal
namespace A056.D03_09Spec
universe u

def fixed : Prop := GIidEdgesSpec.expected.{u}

def poisson : Prop :=
  ∀ {d : ℕ} {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {γ : ℝ≥0}
    {η : Ω → PointConfig d}, IsHomogeneousPoisson P γ η →
    ∀ {W : Set (E d)}, MeasurableSet W → Bornology.IsBounded W → ∀ r : ℝ≥0,
    Integrable (fun w => (windowEdgeCount (η w) W r : ℝ)) P ∧
    (∫ w, (windowEdgeCount (η w) W r : ℝ) ∂P) =
      (γ : ℝ)^2 / 2 * ∫ x in W,
        (euclideanVolume d).real (W ∩ Metric.ball x (r : ℝ)) ∂euclideanVolume d ∧
    (γ * (euclideanVolume d W).toNNReal = 0 →
      ∀ᵐ w ∂P, pointCount (η w) W = 0 ∧ windowEdgeCount (η w) W r = 0) ∧
    (r = 0 → (∫ w, (windowEdgeCount (η w) W r : ℝ) ∂P) = 0)

end A056.D03_09Spec
