import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MCouplings

/-! Compactness and attainment of the quadratic transport problem in D03.02. -/

open MeasureTheory
open Geo05.Specs.MCouplings

universe u

namespace Geo05.Specs.MOptimal

def couplingsNonempty : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] (μ ν : ProbabilityMeasure X),
    (couplingsValue μ ν).Nonempty

def couplingsCompact : Prop :=
  ∀ {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X],
    ∀ (μ ν : ProbabilityMeasure X), IsCompact (couplingsValue μ ν)

def transportCostContinuous : Prop :=
  ∀ {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X],
    Continuous (transportCostValue : ProbabilityMeasure (X × X) → ℝ)

def optimalCouplingExists : Prop :=
  ∀ {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X],
    ∀ (μ ν : ProbabilityMeasure X), ∃ π, isOptimalCouplingValue μ ν π

def optimalCouplingIffCost : Prop :=
  ∀ {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X],
    ∀ (μ ν : ProbabilityMeasure X) (π : ProbabilityMeasure (X × X)),
      π ∈ couplingsValue μ ν →
        (isOptimalCouplingValue μ ν π ↔ transportCostValue π = w2Value μ ν ^ (2 : ℕ))

def w2SqLeTransportCost : Prop :=
  ∀ {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X],
    ∀ (μ ν : ProbabilityMeasure X) (π : ProbabilityMeasure (X × X)),
      π ∈ couplingsValue μ ν → w2Value μ ν ^ (2 : ℕ) ≤ transportCostValue π

end Geo05.Specs.MOptimal
