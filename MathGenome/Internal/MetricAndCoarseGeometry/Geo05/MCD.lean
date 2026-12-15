import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MPaths
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MEntropy
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MDistortion
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MCD
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! The finite-dimensional weak curvature-dimension condition of D03. -/

open MeasureTheory unitInterval
open scoped ENNReal

namespace Geo05

universe u

noncomputable section

section Density

variable {X : Type u} [MeasurableSpace X]

/-- The reciprocal density power on the positive finite range of the
Radon–Nikodym derivative, extended by zero. -/
def reciprocalDensity (N : ℝ) (μ m : Measure X) (x : X) : ℝ≥0∞ :=
  let ρ := entropyDensity μ m x
  if 0 < ρ then ENNReal.ofReal (ρ ^ (-(1 / N))) else 0

theorem reciprocalDensity_measurable (N : ℝ) (μ m : Measure X) :
    Measurable (reciprocalDensity N μ m) := by
  have hρ := entropyDensity_measurable μ m
  have hpow : Measurable (fun x =>
      (ENNReal.ofReal (entropyDensity μ m x)) ^ (-(1 / N))) :=
    ENNReal.continuous_rpow_const.measurable.comp (ENNReal.measurable_ofReal.comp hρ)
  have hpiece : Measurable (fun x =>
      if 0 < entropyDensity μ m x then
        (ENNReal.ofReal (entropyDensity μ m x)) ^ (-(1 / N)) else 0) :=
    Measurable.ite (measurableSet_lt measurable_const hρ) hpow measurable_const
  convert hpiece using 1
  funext x
  by_cases hx : 0 < entropyDensity μ m x
  · simp [reciprocalDensity, hx, ENNReal.ofReal_rpow_of_pos hx]
  · simp [reciprocalDensity, hx]

end Density

section Metric

variable {X : Type u} [MetricSpace X] [MeasurableSpace X]

/-- The weighted reciprocal-density integral over the endpoint law. -/
def cdIntegral (K N : ℝ) (t : I) (m μ₀ μ₁ : ProbabilityMeasure X)
    (q : ProbabilityMeasure (X × X)) : ℝ≥0∞ :=
  ∫⁻ z : X × X,
    MDistortion.tau K N (1 - (t : ℝ)) (dist z.1 z.2) *
      reciprocalDensity N μ₀.toMeasure m.toMeasure z.1 +
    MDistortion.tau K N (t : ℝ) (dist z.1 z.2) *
      reciprocalDensity N μ₁.toMeasure m.toMeasure z.2 ∂q.toMeasure

variable [BorelSpace X] [CompactSpace X]

/-- An optimal dynamical plan satisfying the finite-dimensional inequalities
for every dimension at least `N` and every interior time. -/
def IsCDPlan (K N : ℝ) (m μ₀ μ₁ : ProbabilityMeasure X)
    (plan : DynamicalPlan X) : Prop :=
  IsOptimalDynamicalPlan μ₀ μ₁ plan ∧
    ∀ (N' : ℝ), N ≤ N' → ∀ t : I, 0 < (t : ℝ) → (t : ℝ) < 1 →
      cdIntegral K N' t m μ₀ μ₁ (endpointLaw plan) ≤
        ENNReal.ofReal (powerEntropy (1 - 1 / N')
          (timeMarginal t plan).toMeasure m.toMeasure)

/-- The weak `CD(K,N)` condition for a compact geodesic space with a
full-support reference probability. -/
def CD (K N : ℝ) (m : ProbabilityMeasure X) : Prop :=
  Nonempty X ∧ Geodesic X ∧ m.toMeasure.IsOpenPosMeasure ∧ 1 < N ∧
    ∀ (μ₀ μ₁ : ProbabilityMeasure X),
      μ₀.toMeasure ≪ m.toMeasure → μ₁.toMeasure ≪ m.toMeasure →
      ∃ plan : DynamicalPlan X, IsCDPlan K N m μ₀ μ₁ plan

end Metric

end

end Geo05
