import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.APhaseEstimates
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ShiftLaw
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Disjoint
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Laws.Moments

open Filter MeasureTheory ShiftLimits.ProcessSpec
open scoped Topology

namespace ArithmeticShiftLaws.ResidualIIDSpec

open CoreSpec APhaseEstimatesSpec

/-- Signed finite products preserve both residual hypotheses. -/
def signedResidualProductStatement : Prop :=
  ∀ {ι : Type*} (N : ℕ → ℕ) (g : ℕ → ι → CompletePhase)
    (S : Finset ι) (a : ι → ℤ),
    (∀ i ∈ S, ShiftLimits.Phase.PrimeConvergence (fun j => g j i)) →
    (∀ i ∈ S, ShiftLimits.Phase.BoundedPrimeDistance N (fun j => g j i)) →
    ShiftLimits.Phase.PrimeConvergence (fun j => ∏ i ∈ S, g j i ^ a i) ∧
      ShiftLimits.Phase.BoundedPrimeDistance N (fun j => ∏ i ∈ S, g j i ^ a i)

/-- Under (L), the joint character at distinct sites factors asymptotically into
unshifted one-site means, with all coordinates at a given site evaluated together. -/
def residualCylinderFactorizationStatement : Prop :=
  PhaseResidualFactorization →
  ∀ {ι : Type*} (N : ℕ → ℕ) (g : ℕ → ι → CompletePhase)
    (k : ℕ) (h : Fin k → ℤ) (S : Fin k → Finset ι) (a : Fin k → ι → ℤ),
    Function.Injective h → IsCutoffSequence N →
    (∀ i, ShiftLimits.Phase.PrimeConvergence (fun j => g j i)) →
    (∀ i, ShiftLimits.Phase.BoundedPrimeDistance N (fun j => g j i)) →
    Tendsto (fun j =>
      prefixAverage (N j) (fun n => ∏ b,
        ShiftLimits.MomentsSpec.circleMonomial (S b) (a b)
          (fun i => (g j i).circleExtend ((n : ℤ) + h b))) -
        ∏ b, prefixAverage (N j) (fun n =>
          ShiftLimits.MomentsSpec.circleMonomial (S b) (a b) (fun i => g j i n)))
      atTop (𝓝 0)

/-- Every subsequential joint limit under (L) is iid over sites, with the full
vector law at site zero as its common marginal. -/
def residualShiftLimitIIDStatement : Prop :=
  PhaseResidualFactorization →
  ∀ {ι : Type*} [Countable ι] (N : ℕ → ℕ+) (g : ℕ → ι → CompletePhase)
    (d : ι → Circle) (μ : ProcessLaw (ι → Circle)),
    (∀ i, ShiftLimits.Phase.PrimeConvergence (fun j => g j i)) →
    (∀ i, ShiftLimits.Phase.BoundedPrimeDistance (fun j => (N j : ℕ)) (fun j => g j i)) →
    ShiftLawSpec.IsJointShiftLimit d (fun j i n => g j i n) N μ →
    μ = iid (marginal 0 μ)

/-- In any stationary joining, the residual path is independent of the entire
zero-entropy path. -/
def residualZeroEntropyIndependenceStatement : Prop :=
  PhaseResidualFactorization →
  ∀ {ι A : Type*} [Countable ι] [MeasurableSpace A]
    (N : ℕ → ℕ+) (g : ℕ → ι → CompletePhase) (d : ι → Circle)
    (μ : ProcessLaw (ι → Circle)) (ρ : ProcessLaw A)
    (joint : ProcessLaw ((ι → Circle) × A)),
    (∀ i, ShiftLimits.Phase.PrimeConvergence (fun j => g j i)) →
    (∀ i, ShiftLimits.Phase.BoundedPrimeDistance (fun j => (N j : ℕ)) (fun j => g j i)) →
    ShiftLawSpec.IsJointShiftLimit d (fun j i n => g j i n) N μ →
    IsStationaryJoining₂ joint μ ρ → ComplexShiftLimits.EntropySpec.processEntropy ρ = 0 →
    (joint : Measure (Path ((ι → Circle) × A))).map
      (fun x => ((fun h => (x h).1), (fun h => (x h).2))) =
      (μ : Measure (Path (ι → Circle))).prod (ρ : Measure (Path A))

end ArithmeticShiftLaws.ResidualIIDSpec
