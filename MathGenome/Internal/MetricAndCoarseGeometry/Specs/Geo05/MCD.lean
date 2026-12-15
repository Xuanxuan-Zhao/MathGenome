import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MPaths
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MEntropy
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MDistortion
import Mathlib.MeasureTheory.Measure.OpenPos

/-! The weak finite-dimensional curvature-dimension condition. -/

open MeasureTheory unitInterval
open scoped ENNReal

namespace Geo05.Specs.MCD

universe u

noncomputable section

section Density

variable {X : Type u} [MeasurableSpace X]

def reciprocalDensityType :=
  ∀ {X : Type u} [MeasurableSpace X], ℝ → Measure X → Measure X → X → ℝ≥0∞

/-- The real density represents an infinite Radon–Nikodym value by zero,
so the positive branch is exactly the positive finite range. -/
def reciprocalDensityValue (N : ℝ) (μ m : Measure X) (x : X) : ℝ≥0∞ :=
  let ρ := _root_.Specs.Geo05.entropyDensity μ m x
  if 0 < ρ then ENNReal.ofReal (ρ ^ (-(1 / N))) else 0

def reciprocalDensityMeasurable : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] (N : ℝ) (μ m : Measure X),
    Measurable (reciprocalDensityValue N μ m)

end Density

section Metric

variable {X : Type u} [MetricSpace X] [MeasurableSpace X]

def cdIntegralType :=
  ∀ {X : Type u} [MetricSpace X] [MeasurableSpace X],
    ℝ → ℝ → I → ProbabilityMeasure X → ProbabilityMeasure X → ProbabilityMeasure X →
      ProbabilityMeasure (X × X) → ℝ≥0∞

/-- The right-hand side of the finite-dimensional entropy inequality. -/
def cdIntegralValue (K N : ℝ) (t : I) (m μ₀ μ₁ : ProbabilityMeasure X)
    (q : ProbabilityMeasure (X × X)) : ℝ≥0∞ :=
  ∫⁻ z : X × X,
    _root_.Specs.Geo05.MDistortion.tauValue K N (1 - (t : ℝ)) (dist z.1 z.2) *
      reciprocalDensityValue N μ₀.toMeasure m.toMeasure z.1 +
    _root_.Specs.Geo05.MDistortion.tauValue K N (t : ℝ) (dist z.1 z.2) *
      reciprocalDensityValue N μ₁.toMeasure m.toMeasure z.2 ∂q.toMeasure

variable [BorelSpace X] [CompactSpace X]

def isCDPlanType :=
  ∀ {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X],
    ℝ → ℝ → ProbabilityMeasure X → ProbabilityMeasure X → ProbabilityMeasure X →
      MPaths.dynamicalPlanValue X → Prop

/-- One optimal dynamical plan supplies all the intermediate laws. -/
def isCDPlanValue (K N : ℝ) (m μ₀ μ₁ : ProbabilityMeasure X)
    (plan : MPaths.dynamicalPlanValue X) : Prop :=
  MPaths.isOptimalDynamicalPlanValue μ₀ μ₁ plan ∧
    ∀ (N' : ℝ), N ≤ N' → ∀ t : I, 0 < (t : ℝ) → (t : ℝ) < 1 →
      cdIntegralValue K N' t m μ₀ μ₁ (MPaths.endpointLawValue plan) ≤
        ENNReal.ofReal (_root_.Specs.Geo05.powerEntropy (1 - 1 / N')
          (MPaths.timeMarginalValue t plan).toMeasure m.toMeasure)

def cdType :=
  ∀ {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X],
    ℝ → ℝ → ProbabilityMeasure X → Prop

/-- The weak `CD(K,N)` condition on a nonempty compact geodesic metric
space with a Borel probability of full support. -/
def cdValue (K N : ℝ) (m : ProbabilityMeasure X) : Prop :=
  Nonempty X ∧ SegmentSpec.Geodesic X ∧ m.toMeasure.IsOpenPosMeasure ∧ 1 < N ∧
    ∀ (μ₀ μ₁ : ProbabilityMeasure X),
      μ₀.toMeasure ≪ m.toMeasure → μ₁.toMeasure ≪ m.toMeasure →
      ∃ plan : MPaths.dynamicalPlanValue X, isCDPlanValue K N m μ₀ μ₁ plan

end Metric

end

end Geo05.Specs.MCD
