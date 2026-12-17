import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.CharacterPhase
import Mathlib.Data.PNat.Defs

open Filter
open scoped BigOperators Topology

namespace ArithmeticShiftLaws.APhaseEstimatesSpec

open CoreSpec CharacterPhaseSpec

/-- Weighted ordinary correlation at signed shifts, with value one at nonpositive
arguments in each phase. -/
noncomputable def weightedPhaseCorrelation {k : ℕ} (N : ℕ) (ψ : ℤ → ℂ)
    (h : Fin k → ℤ) (f : Fin k → CompletePhase) : ℂ :=
  prefixAverage N fun n =>
    ψ (n : ℤ) * ∏ i, ((f i).circleExtend ((n : ℤ) + h i) : ℂ)

/-- Estimate (I), the inverse estimate for periodic weighted phase correlations. -/
def PhaseInverseEstimate : Prop :=
  ∀ (k : ℕ) (h : Fin k → ℤ) (d : ℕ+) (δ : ℝ),
    1 ≤ k → Function.Injective h → 0 < δ →
    ∃ (C : ℝ) (N₀ : ℕ), 0 < C ∧
      ∀ (N : ℕ+) (ψ : ℤ → ℂ) (f : Fin k → CompletePhase),
        N₀ ≤ (N : ℕ) → Function.Periodic ψ ((d : ℕ) : ℤ) →
        (∀ n : ℤ, ‖ψ n‖ ≤ 1) → δ ≤ ‖weightedPhaseCorrelation (N : ℕ) ψ h f‖ →
        ∀ i : Fin k, ∃ (q : ℕ+) (χ : DirichletCharacter ℂ (q : ℕ)) (t : ℝ),
          ((q : ℕ) : ℝ) ≤ C ∧ |t| ≤ C * ((N : ℕ) : ℝ) ^ (max 2 k) ∧
          primeDistance (N : ℕ) (fun n => f i n) (fun n => (characterStar χ * twist t) n) ≤ C

/-- Estimate (L), factorization at distinct sites along arbitrary positive
diverging cutoffs, using the unshifted means at the same cutoff. -/
def PhaseResidualFactorization : Prop :=
  ∀ (k : ℕ) (h : Fin k → ℤ) (N : ℕ → ℕ) (g : ℕ → Fin k → CompletePhase),
    Function.Injective h → IsCutoffSequence N →
    (∀ i, ShiftLimits.Phase.PrimeConvergence (fun j => g j i)) →
    (∀ i, ShiftLimits.Phase.BoundedPrimeDistance N (fun j => g j i)) →
    Tendsto (fun j =>
      weightedPhaseCorrelation (N j) (fun _ => 1) h (g j) -
        ∏ i, prefixAverage (N j) (fun n => (g j i n : ℂ))) atTop (𝓝 0)

abbrev weightedPhaseCorrelationType := type_of% @weightedPhaseCorrelation
abbrev PhaseInverseEstimateType := type_of% PhaseInverseEstimate
abbrev PhaseResidualFactorizationType := type_of% PhaseResidualFactorization

end ArithmeticShiftLaws.APhaseEstimatesSpec
