import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Laws.Moments
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Phases.ShiftEndpoints

open Filter
open scoped Topology BigOperators

namespace ShiftLimits.PhaseAverageSpec

/-- Empirical monomials of an arbitrary circle row converge to the corresponding
moments of its shift limit. -/
def pathMomentStatement : Prop :=
  ∀ (rows : ℕ → ProcessSpec.Path Circle) (N : ℕ → ℕ+)
    (μ : ProcessSpec.ProcessLaw Circle) (H : Finset ℤ) (a : ℤ → ℤ),
    ProcessSpec.IsShiftLimitAlong rows N μ →
    Tendsto (fun j ↦ ShiftEndpointSpec.signedMean (N j) fun n ↦
      MomentsSpec.circleMonomial H a (fun h ↦ rows j (n + h))) atTop
      (𝓝 (MomentsSpec.processMoment μ H a))

/-- The same passage to moments for ordinary arithmetic averages with zero extension
after taking the signed power. -/
def mixedMomentStatement : Prop :=
  ∀ (rows : ℕ → Phase) (N : ℕ → ℕ+)
    (μ : ProcessSpec.ProcessLaw Circle) (H : Finset ℤ) (a : ℤ → ℤ),
    ProcessSpec.IsShiftLimitAlong (fun j ↦ (rows j).circleExtend) N μ →
    Tendsto (fun j ↦ Phase.mixedShiftAverage (N j)
      (fun h : H ↦ rows j ^ a h) (fun h : H ↦ (h : ℤ))) atTop
      (𝓝 (MomentsSpec.processMoment μ H a))

/-- Vanishing mean absolute error on positive prefixes persists at each fixed signed
offset, with the two rows sampled at the same starting point. -/
def shiftedDistanceStatement : Prop :=
  ∀ (rows other : ℕ → ProcessSpec.Path Circle) (N : ℕ → ℕ+),
    Tendsto (fun j ↦ (N j : ℕ)) atTop atTop →
    Tendsto (fun j ↦ (∑ n ∈ Finset.Icc 1 (N j : ℕ),
      dist (rows j n) (other j n)) / (N j : ℝ)) atTop (𝓝 0) →
    ∀ h : ℤ, Tendsto (fun j ↦ (∑ n ∈ Finset.Icc 1 (N j : ℕ),
      dist (rows j ((n : ℤ) + h)) (other j ((n : ℤ) + h))) / (N j : ℝ)) atTop (𝓝 0)

/-- Rows whose prefix mean absolute discrepancy tends to zero have equivalent
shift-limit assertions along these cutoffs. -/
def shiftLimitCongrStatement : Prop :=
  ∀ (rows other : ℕ → ProcessSpec.Path Circle) (N : ℕ → ℕ+)
    (μ : ProcessSpec.ProcessLaw Circle),
    Tendsto (fun j ↦ (∑ n ∈ Finset.Icc 1 (N j : ℕ),
      dist (rows j n) (other j n)) / (N j : ℝ)) atTop (𝓝 0) →
    (ProcessSpec.IsShiftLimitAlong rows N μ ↔ ProcessSpec.IsShiftLimitAlong other N μ)

end ShiftLimits.PhaseAverageSpec
