import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Shift

open Filter
open scoped BigOperators Topology

namespace ComplexShiftLimits.ResidualMeansSpec

/-- Companion Corollary 2.2, with the companion's zero extension at nonpositive arguments. -/
def residualMeanFactorizationStatement : Prop :=
  ∀ {k : ℕ} (N : ℕ → ℕ) (a : ℕ → Fin k → ShiftSpec.Phase) (h : Fin k → ℤ),
    (∀ j, 0 < N j) → Tendsto N atTop atTop → Function.Injective h →
    (∀ i, ShiftLimits.Phase.PrimeConvergence (fun j => a j i)) →
    (∀ i, ShiftLimits.Phase.BoundedPrimeDistance N (fun j => a j i)) →
    Tendsto (fun j =>
      (∑ n ∈ Finset.Icc 1 (N j), ∏ i, (a j i).zeroExtend ((n : ℤ) + h i)) / (N j : ℂ) -
        ∏ i, (∑ n ∈ Finset.Icc 1 (N j), (a j i n : ℂ)) / (N j : ℂ)) atTop (𝓝 0)

/-- Fixed integer powers are taken on the phases before zero extension. -/
def residualMeanPowersStatement : Prop :=
  ∀ {k : ℕ} (N : ℕ → ℕ) (a : ℕ → Fin k → ShiftSpec.Phase) (h e : Fin k → ℤ),
    (∀ j, 0 < N j) → Tendsto N atTop atTop → Function.Injective h →
    (∀ i, ShiftLimits.Phase.PrimeConvergence (fun j => a j i)) →
    (∀ i, ShiftLimits.Phase.BoundedPrimeDistance N (fun j => a j i)) →
    Tendsto (fun j =>
      (∑ n ∈ Finset.Icc 1 (N j), ∏ i, (a j i ^ e i).zeroExtend ((n : ℤ) + h i)) / (N j : ℂ) -
        ∏ i, (∑ n ∈ Finset.Icc 1 (N j), ((a j i ^ e i) n : ℂ)) / (N j : ℂ)) atTop (𝓝 0)

/-- The same factorization for the main paper's path convention, including the
unpowered averages by taking all exponents equal to one. -/
def residualPathMeanPowersStatement : Prop :=
  ∀ {k : ℕ} (N : ℕ → ℕ) (a : ℕ → Fin k → ShiftSpec.Phase) (h e : Fin k → ℤ),
    (∀ j, 0 < N j) → Tendsto N atTop atTop → Function.Injective h →
    (∀ i, ShiftLimits.Phase.PrimeConvergence (fun j => a j i)) →
    (∀ i, ShiftLimits.Phase.BoundedPrimeDistance N (fun j => a j i)) →
    Tendsto (fun j =>
      (∑ n ∈ Finset.Icc 1 (N j),
        ∏ i, (((a j i).circleExtend ((n : ℤ) + h i) ^ e i : Circle) : ℂ)) / (N j : ℂ) -
          ∏ i, (∑ n ∈ Finset.Icc 1 (N j), ((a j i ^ e i) n : ℂ)) / (N j : ℂ)) atTop (𝓝 0)

/-- The shift limit of a single residual array is the infinite product of its
own marginal at site zero. -/
def residualShiftLimitIidStatement : Prop :=
  ∀ (a : ℕ → ShiftSpec.Phase) (N : ℕ → ShiftSpec.Positive)
    (μ : ShiftSpec.ProcessLaw Circle),
    ShiftLimits.Phase.PrimeConvergence a →
    ShiftLimits.Phase.BoundedPrimeDistance (fun j => (N j : ℕ)) a →
    ShiftSpec.IsShiftLimitAlong (fun j => ShiftSpec.extend (fun n => a j (n : ℕ))) N μ →
    μ = ShiftLimits.ProcessSpec.iid (ShiftLimits.ProcessSpec.marginal 0 μ)

end ComplexShiftLimits.ResidualMeansSpec
