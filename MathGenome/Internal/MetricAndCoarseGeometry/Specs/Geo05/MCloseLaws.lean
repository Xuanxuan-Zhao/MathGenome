import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MCouplings

/-! Close couplings and narrow convergence in D03.01 and D03.02. -/

open Filter MeasureTheory
open scoped Topology

universe u v

namespace Geo05.Specs.MCloseLaws

def integralSubTendstoType : Prop :=
  ∀ {Z : Type u} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z] [CompactSpace Z]
    (μ ν : ℕ → ProbabilityMeasure Z) (π : ℕ → ProbabilityMeasure (Z × Z)),
    (∀ j, π j ∈ MCouplings.couplingsValue (μ j) (ν j)) →
    (∀ ε : ℝ, 0 < ε →
      Tendsto (fun j => (π j).toMeasure {z | ε ≤ dist z.1 z.2}) atTop (𝓝 0)) →
    ∀ φ : Z → ℝ, Continuous φ →
      Tendsto (fun j => (∫ z, φ z ∂(μ j).toMeasure) - (∫ z, φ z ∂(ν j).toMeasure))
        atTop (𝓝 0)

def tendstoIffType : Prop :=
  ∀ {Z : Type u} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z] [CompactSpace Z]
    (μ ν : ℕ → ProbabilityMeasure Z) (π : ℕ → ProbabilityMeasure (Z × Z)),
    (∀ j, π j ∈ MCouplings.couplingsValue (μ j) (ν j)) →
    (∀ ε : ℝ, 0 < ε →
      Tendsto (fun j => (π j).toMeasure {z | ε ≤ dist z.1 z.2}) atTop (𝓝 0)) →
    ∀ ρ : ProbabilityMeasure Z, Tendsto μ atTop (𝓝 ρ) ↔ Tendsto ν atTop (𝓝 ρ)

def graphCouplingMemType : Prop :=
  ∀ {Z : Type u} [MeasurableSpace Z] {S : Type v} [MeasurableSpace S]
    (m : ProbabilityMeasure S) (f g : S → Z),
    Measurable f → Measurable g →
    m.map (fun x => (f x, g x)) ∈ MCouplings.couplingsValue (m.map f) (m.map g)

def graphIntegralSubTendstoType : Prop :=
  ∀ {Z : Type u} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z] [CompactSpace Z]
    {S : ℕ → Type v} [∀ j, MeasurableSpace (S j)]
    (m : ∀ j, ProbabilityMeasure (S j)) (f g : ∀ j, S j → Z)
    (δ : ℕ → ℝ),
    (∀ j, Measurable (f j)) → (∀ j, Measurable (g j)) →
    Tendsto δ atTop (𝓝 0) → (∀ j x, dist (f j x) (g j x) ≤ δ j) →
    ∀ φ : Z → ℝ, Continuous φ →
      Tendsto (fun j =>
        (∫ z, φ z ∂((m j).map (f j)).toMeasure) -
        (∫ z, φ z ∂((m j).map (g j)).toMeasure)) atTop (𝓝 0)

def graphTendstoIffType : Prop :=
  ∀ {Z : Type u} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z] [CompactSpace Z]
    {S : ℕ → Type v} [∀ j, MeasurableSpace (S j)]
    (m : ∀ j, ProbabilityMeasure (S j)) (f g : ∀ j, S j → Z)
    (δ : ℕ → ℝ),
    (∀ j, Measurable (f j)) → (∀ j, Measurable (g j)) →
    Tendsto δ atTop (𝓝 0) → (∀ j x, dist (f j x) (g j x) ≤ δ j) →
    ∀ ρ : ProbabilityMeasure Z,
      Tendsto (fun j => (m j).map (f j)) atTop (𝓝 ρ) ↔
        Tendsto (fun j => (m j).map (g j)) atTop (𝓝 ρ)

end Geo05.Specs.MCloseLaws
