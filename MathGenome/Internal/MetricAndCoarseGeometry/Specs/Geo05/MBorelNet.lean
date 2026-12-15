import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Approximation
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.Topology.MetricSpace.HausdorffDistance

open scoped NNReal

namespace Specs.Geo05

/-- A single ordered finite net gives a Borel selector of its first nearest points. -/
def exists_borel_nearest_net : Prop :=
  ∀ {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {A : Set Z}, IsCompact A → A.Nonempty → ∀ {δ : ℝ≥0}, 0 < δ →
    ∃ (n : ℕ) (c : Fin n → A) (f : Z → A),
      IsNet δ A (Set.range fun i => (c i : Z)) ∧
      Measurable f ∧ (Set.range f).Finite ∧
      (∀ z, ∃ i, f z = c i ∧
        (∀ j, dist z (c i : Z) ≤ dist z (c j : Z)) ∧
        (∀ j < i, dist z (c i : Z) < dist z (c j : Z))) ∧
      (∀ z, dist z (f z : Z) ≤ Metric.infDist z A + (δ : ℝ))

/-- Finite-valued Borel approximations to the identity exist at every positive radius. -/
def exists_borel_finite_approximation_id : Prop :=
  ∀ {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [CompactSpace Z] [Nonempty Z] {δ : ℝ≥0}, 0 < δ →
    ∃ f : Z → Z, Measurable f ∧ (Set.range f).Finite ∧
      ∀ z, dist z (f z) ≤ (δ : ℝ)

end Specs.Geo05
