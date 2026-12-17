import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.APhaseEstimates
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ShiftLaw

open Filter
open scoped BigOperators Topology

namespace ArithmeticShiftLaws.A3IndependenceSpec

open CoreSpec ShiftLawSpec

/-- The circle-extension version of estimate (L). -/
def residualFactorizationStatement : Prop :=
  APhaseEstimatesSpec.PhaseResidualFactorization

/-- Corollary MA.3 with the arithmetic zero extension at nonpositive arguments. -/
def residualMeanFactorizationStatement : Prop :=
  ∀ {k : ℕ} (N : ℕ → ℕ) (a : ℕ → Fin k → CompletePhase) (h : Fin k → ℤ),
    IsCutoffSequence N → Function.Injective h →
    (∀ i, ShiftLimits.Phase.PrimeConvergence (fun j => a j i)) →
    (∀ i, ShiftLimits.Phase.BoundedPrimeDistance N (fun j => a j i)) →
    Tendsto (fun j =>
      prefixAverage (N j) (fun n => ∏ i,
        signedExtension (0 : ℂ) (fun m => (a j i m : ℂ)) ((n : ℤ) + h i)) -
        ∏ i, prefixAverage (N j) (fun n => (a j i n : ℂ))) atTop (𝓝 0)

/-- Form each signed power before applying the zero extension. -/
def residualMeanPowersStatement : Prop :=
  ∀ {k : ℕ} (N : ℕ → ℕ) (a : ℕ → Fin k → CompletePhase) (h e : Fin k → ℤ),
    IsCutoffSequence N → Function.Injective h →
    (∀ i, ShiftLimits.Phase.PrimeConvergence (fun j => a j i)) →
    (∀ i, ShiftLimits.Phase.BoundedPrimeDistance N (fun j => a j i)) →
    Tendsto (fun j =>
      prefixAverage (N j) (fun n => ∏ i,
        signedExtension (0 : ℂ) (fun m => ((a j i ^ e i) m : ℂ)) ((n : ℤ) + h i)) -
        ∏ i, prefixAverage (N j) (fun n => ((a j i ^ e i) n : ℂ))) atTop (𝓝 0)

/-- The Fourier version using the circle path with identity as its default. -/
def residualPathMeanPowersStatement : Prop :=
  ∀ {k : ℕ} (N : ℕ → ℕ) (a : ℕ → Fin k → CompletePhase) (h e : Fin k → ℤ),
    IsCutoffSequence N → Function.Injective h →
    (∀ i, ShiftLimits.Phase.PrimeConvergence (fun j => a j i)) →
    (∀ i, ShiftLimits.Phase.BoundedPrimeDistance N (fun j => a j i)) →
    Tendsto (fun j =>
      prefixAverage (N j) (fun n => ∏ i,
        (((a j i).circleExtend ((n : ℤ) + h i) ^ e i : Circle) : ℂ)) -
        ∏ i, prefixAverage (N j) (fun n => ((a j i ^ e i) n : ℂ))) atTop (𝓝 0)

/-- Along a weakly convergent cutoff sequence, the limit is the product of
its own site-zero marginal, for any fixed circle default. -/
def residualShiftLimitAlongIidStatement : Prop :=
  ∀ (a : ℕ → CompletePhase) (N : ℕ → ℕ+) (default : Circle) (μ : ProcessLaw Circle),
    ShiftLimits.Phase.PrimeConvergence a →
    ShiftLimits.Phase.BoundedPrimeDistance (fun j => (N j : ℕ)) a →
    IsOrdinaryShiftLimitAlong default (fun j n => a j n) N μ →
    μ = ShiftLimits.ProcessSpec.iid (ShiftLimits.ProcessSpec.marginal 0 μ)

/-- Every subsequential ordinary shift limit of one residual row sequence is iid. -/
def residualShiftLimitIidStatement : Prop :=
  ∀ (a : ℕ → CompletePhase) (N : ℕ → ℕ+) (default : Circle) (μ : ProcessLaw Circle),
    ShiftLimits.Phase.PrimeConvergence a →
    ShiftLimits.Phase.BoundedPrimeDistance (fun j => (N j : ℕ)) a →
    IsOrdinaryShiftLimit default (fun j n => a j n) N μ →
    μ = ShiftLimits.ProcessSpec.iid (ShiftLimits.ProcessSpec.marginal 0 μ)

end ArithmeticShiftLaws.A3IndependenceSpec
