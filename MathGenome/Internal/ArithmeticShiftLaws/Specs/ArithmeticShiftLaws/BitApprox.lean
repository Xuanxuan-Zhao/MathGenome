import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.BitData
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.PhaseClass

open Filter

namespace ArithmeticShiftLaws.BitApproxSpec

open CoreSpec BitDataSpec PhaseClassSpec

/-- Every continuous scalar test on the closed interval has phase approximations
along arbitrary positive cutoffs and digit counts tending to infinity. -/
def binaryRow_tests_phaseApproximableStatement : Prop :=
  ∀ (N J : ℕ → ℕ), IsCutoffSequence N → Tendsto J atTop atTop →
    ∀ (ψ : C(Set.Icc (0 : ℝ) 1, ℂ))
      (h : ∀ j n : ℕ, binaryRow (N j) (J j) n ∈ Set.Icc (0 : ℝ) 1),
      IsPhaseApproximable N (fun j n => ψ ⟨binaryRow (N j) (J j) n, h j n⟩)

/-- The real-valued binary row itself, regarded as a complex row for PA. -/
def binaryRow_phaseApproximableStatement : Prop :=
  ∀ (N J : ℕ → ℕ), IsCutoffSequence N → Tendsto J atTop atTop →
    IsPhaseApproximable N (fun j n => (binaryRow (N j) (J j) n : ℂ))

end ArithmeticShiftLaws.BitApproxSpec
