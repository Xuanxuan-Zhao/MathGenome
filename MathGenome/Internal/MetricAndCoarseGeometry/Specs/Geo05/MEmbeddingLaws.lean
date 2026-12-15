import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MCouplings

/-! Isometric change of ambient space for probability laws and quadratic transport. -/

open MeasureTheory
open Geo05.Specs.MCouplings

universe u v

namespace Geo05.Specs.MEmbeddingLaws

def mapInjective : Prop :=
  ∀ {X : Type u} {Z : Type v}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z],
  ∀ {i : X → Z}, Isometry i →
    Function.Injective (fun μ : ProbabilityMeasure X => μ.map i)

def lawPullback : Prop :=
  ∀ {X : Type u} {Z : Type v}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z],
  ∀ {i : X → Z}, Isometry i → ∀ (ρ : ProbabilityMeasure Z),
    ρ.toMeasure (Set.range i)ᶜ = 0 ↔ ∃! μ : ProbabilityMeasure X, μ.map i = ρ

def squareLawPullback : Prop :=
  ∀ {X : Type u} {Z : Type v}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z] [CompactSpace Z],
  ∀ {i : X → Z}, Isometry i → ∀ (ρ : ProbabilityMeasure (Z × Z)),
    ρ.toMeasure (Set.range i ×ˢ Set.range i)ᶜ = 0 ↔
      ∃! π : ProbabilityMeasure (X × X), π.map (Prod.map i i) = ρ

def couplingsBijection : Prop :=
  ∀ {X : Type u} {Z : Type v}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z] [CompactSpace Z],
  ∀ {i : X → Z}, Isometry i → ∀ (μ ν : ProbabilityMeasure X),
    Set.BijOn (fun π : ProbabilityMeasure (X × X) => π.map (Prod.map i i))
      (couplingsValue μ ν) (couplingsValue (μ.map i) (ν.map i))

def costPreserved : Prop :=
  ∀ {X : Type u} {Z : Type v}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z] [CompactSpace Z],
  ∀ {i : X → Z}, Isometry i → ∀ (π : ProbabilityMeasure (X × X)),
    transportCostValue (π.map (Prod.map i i)) = transportCostValue π

def w2Preserved : Prop :=
  ∀ {X : Type u} {Z : Type v}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z] [CompactSpace Z],
  ∀ {i : X → Z}, Isometry i → ∀ (μ ν : ProbabilityMeasure X),
    w2Value (μ.map i) (ν.map i) = w2Value μ ν

def optimalityPreserved : Prop :=
  ∀ {X : Type u} {Z : Type v}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z] [CompactSpace Z],
  ∀ {i : X → Z}, Isometry i → ∀ (μ ν : ProbabilityMeasure X)
    (π : ProbabilityMeasure (X × X)),
    isOptimalCouplingValue (μ.map i) (ν.map i) (π.map (Prod.map i i)) ↔
      isOptimalCouplingValue μ ν π

end Geo05.Specs.MEmbeddingLaws
