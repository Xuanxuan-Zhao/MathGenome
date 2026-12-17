import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.MixedResidual

open Filter MeasureTheory ShiftLimits
open scoped BigOperators Topology

namespace ComplexShiftLimits.PhaseRowsSpec

/-- The squared prime distance of a fixed signed monomial is bounded by
a sum of the component distances. -/
def productDistanceStatement : Prop :=
  ∀ {s : ℕ} (N : ℕ) (a : Fin s → ShiftSpec.Phase) (e : Fin s → ℤ),
    Phase.delta N (∏ i, a i ^ e i) 1 ≤
      (s : ℝ) * ∑ i, (e i).natAbs ^ (2 : ℕ) * Phase.delta N (a i) 1

/-- Collapse the coordinates at each site into a signed torus character.
The factor at each site is averaged against the common one-site vector law. -/
def factorizationStatement : Prop :=
  ∀ {s k : ℕ} (a : ℕ → Fin s → ShiftSpec.Phase) (N : ℕ → ShiftSpec.Positive)
    (h : Fin k → ℤ) (e : Fin k → Fin s → ℤ),
    Tendsto (fun j => (N j : ℕ)) atTop atTop → Function.Injective h →
    (∀ i, Phase.PrimeConvergence (fun j => a j i)) →
    (∀ i, Phase.BoundedPrimeDistance (fun j => (N j : ℕ)) (fun j => a j i)) →
    Tendsto (fun j =>
      Phase.mean (N j : ℕ) (fun n => ∏ t, ∏ i,
        (((a j i).circleExtend ((n : ℤ) + h t) ^ e t i : Circle) : ℂ)) -
      ∏ t, Phase.mean (N j : ℕ) (fun n => ∏ i, (((a j i n ^ e t i : Circle) : ℂ))))
      atTop (𝓝 0)

/-- Every vector shift limit is iid with its own joint law at time zero. -/
def shiftLimitIidStatement : Prop :=
  ∀ {s : ℕ} (a : ℕ → Fin s → ShiftSpec.Phase) (N : ℕ → ShiftSpec.Positive)
    (μ : ShiftSpec.ProcessLaw (Fin s → Circle)),
    (∀ i, Phase.PrimeConvergence (fun j => a j i)) →
    (∀ i, Phase.BoundedPrimeDistance (fun j => (N j : ℕ)) (fun j => a j i)) →
    ShiftSpec.IsShiftLimitAlong (fun j => ShiftSpec.jointRow (fun i n => a j i (n : ℕ))) N μ →
    μ = ProcessSpec.iid (ProcessSpec.marginal 0 μ)

/-- Convergence of the joint law at time zero suffices for convergence
of the vector paths to the iid law with that joint marginal. -/
def shiftLimitOfMarginalStatement : Prop :=
  ∀ {s : ℕ} (a : ℕ → Fin s → ShiftSpec.Phase) (N : ℕ → ShiftSpec.Positive)
    (ν : ProbabilityMeasure (Fin s → Circle)),
    Tendsto (fun j => (N j : ℕ)) atTop atTop →
    (∀ i, Phase.PrimeConvergence (fun j => a j i)) →
    (∀ i, Phase.BoundedPrimeDistance (fun j => (N j : ℕ)) (fun j => a j i)) →
    Tendsto (fun j => ProcessSpec.marginal 0
      (ShiftSpec.empiricalLaw (ShiftSpec.jointRow (fun i n => a j i (n : ℕ))) (N j))) atTop (𝓝 ν) →
    ShiftSpec.IsShiftLimitAlong (fun j => ShiftSpec.jointRow (fun i n => a j i (n : ℕ))) N
      (ProcessSpec.iid ν)

end ComplexShiftLimits.PhaseRowsSpec
