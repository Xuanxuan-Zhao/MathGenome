import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Shift

open Filter MeasureTheory
open scoped BigOperators Topology

namespace ComplexShiftLimits.MixedResidualSpec

/-- Mixed factorization at distinct fixed sites, with one-extension. -/
def factorizationStatement : Prop :=
  ∀ {k : ℕ} (N : ℕ → ℕ) (a : ℕ → Fin k → ShiftSpec.Phase) (h : Fin k → ℤ),
    (∀ j, 0 < N j) → Tendsto N atTop atTop → Function.Injective h →
    (∀ i, ShiftLimits.Phase.PrimeConvergence (fun j => a j i)) →
    (∀ i, ShiftLimits.Phase.BoundedPrimeDistance N (fun j => a j i)) →
    Tendsto (fun j =>
      (∑ n ∈ Finset.Icc 1 (N j), ∏ i, ((a j i).circleExtend ((n : ℤ) + h i) : ℂ)) /
        (N j : ℂ) -
      ∏ i, (∑ n ∈ Finset.Icc 1 (N j), (a j i n : ℂ)) / (N j : ℂ)) atTop (𝓝 0)

/-- Mixed factorization for arbitrary fixed signed powers. -/
def factorizationPowersStatement : Prop :=
  ∀ {k : ℕ} (N : ℕ → ℕ) (a : ℕ → Fin k → ShiftSpec.Phase) (h e : Fin k → ℤ),
    (∀ j, 0 < N j) → Tendsto N atTop atTop → Function.Injective h →
    (∀ i, ShiftLimits.Phase.PrimeConvergence (fun j => a j i)) →
    (∀ i, ShiftLimits.Phase.BoundedPrimeDistance N (fun j => a j i)) →
    Tendsto (fun j =>
      (∑ n ∈ Finset.Icc 1 (N j),
        ∏ i, (((a j i).circleExtend ((n : ℤ) + h i) ^ e i : Circle) : ℂ)) / (N j : ℂ) -
      ∏ i, (∑ n ∈ Finset.Icc 1 (N j), ((a j i ^ e i) n : ℂ)) / (N j : ℂ)) atTop (𝓝 0)

/-- A scalar residual shift limit is iid with its own marginal at zero. -/
def shiftLimitIidStatement : Prop :=
  ∀ (a : ℕ → ShiftSpec.Phase) (N : ℕ → ShiftSpec.Positive)
    (μ : ShiftSpec.ProcessLaw Circle),
    ShiftLimits.Phase.PrimeConvergence a →
    ShiftLimits.Phase.BoundedPrimeDistance (fun j => (N j : ℕ)) a →
    ShiftSpec.IsShiftLimitAlong (fun j => ShiftSpec.extend (fun n => a j (n : ℕ))) N μ →
    μ = ShiftLimits.ProcessSpec.iid (ShiftLimits.ProcessSpec.marginal 0 μ)

/-- Convergence of the scalar site-zero laws forces convergence of the paths. -/
def shiftLimitOfMarginalStatement : Prop :=
  ∀ (a : ℕ → ShiftSpec.Phase) (N : ℕ → ShiftSpec.Positive)
    (ν : ProbabilityMeasure Circle),
    Tendsto (fun j => (N j : ℕ)) atTop atTop →
    ShiftLimits.Phase.PrimeConvergence a →
    ShiftLimits.Phase.BoundedPrimeDistance (fun j => (N j : ℕ)) a →
    Tendsto (fun j => ShiftLimits.ProcessSpec.marginal 0
      (ShiftSpec.empiricalLaw (ShiftSpec.extend (fun n => a j (n : ℕ))) (N j))) atTop (𝓝 ν) →
    ShiftSpec.IsShiftLimitAlong (fun j => ShiftSpec.extend (fun n => a j (n : ℕ))) N
      (ShiftLimits.ProcessSpec.iid ν)

end ComplexShiftLimits.MixedResidualSpec
