import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.CountRows
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.PhaseClass

namespace ArithmeticShiftLaws.BandPhasesSpec

open CoreSpec CountRowsSpec PhaseClassSpec

/-- The moving band count has uniformly bounded ordinary prefix mean. -/
def poissonPrimeCount_mean_boundStatement : Prop :=
  ∀ θ : ℝ, 0 < θ → ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 0 < N →
    prefixAverage N (fun n => (poissonPrimeCount θ N n : ℝ)) ≤ C

/-- Every bounded test on the integer values of the moving band count satisfies PA.
This includes the restrictions of bounded continuous tests on real or complex values. -/
def poissonPrimeCount_phaseApproximableStatement : Prop :=
  ∀ (θ : ℝ), 0 < θ → ∀ (N : ℕ → ℕ), IsCutoffSequence N →
    ∀ (g : ℕ → ℂ), (∃ B : ℝ, ∀ k, ‖g k‖ ≤ B) →
      IsPhaseApproximable N (fun j n => g (poissonPrimeCount θ (N j) n))

/-- The moving band count, viewed as a real-valued observation, is tight and
satisfies PA after every bounded continuous one-site test. -/
def poissonPrimeCount_inPhaseApproximationClassStatement : Prop :=
  ∀ (θ : ℝ), 0 < θ → ∀ (N : ℕ → ℕ) (hN : IsCutoffSequence N),
    InPhaseApproximationClass N hN (fun j n => (poissonPrimeCount θ (N j) n : ℝ))

/-- The same count as a complex-valued observation, in the paper's scalar convention. -/
def poissonPrimeCount_complex_inPhaseApproximationClassStatement : Prop :=
  ∀ (θ : ℝ), 0 < θ → ∀ (N : ℕ → ℕ) (hN : IsCutoffSequence N),
    InPhaseApproximationClass N hN (fun j n => (poissonPrimeCount θ (N j) n : ℂ))

end ArithmeticShiftLaws.BandPhasesSpec
