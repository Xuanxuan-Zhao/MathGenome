import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.Schwartz
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.Tests
import MathGenome.Internal.FourierSobolev.Specs.P102.U4.SchwartzRestriction

open P102.U4 P102.Specs.U3
namespace Specs.JointAnalysis.AN11

/-- AN11-C03-02. The bound uses one pair of indices for all compact tests. -/
def comparingTests : Prop := ∀ d : ℕ,
  Continuous (testToSchwartz d ℂ) ∧ Function.Injective (testToSchwartz d ℂ) ∧
  DenseRange (testToSchwartz d ℂ) ∧
  ∃ r : Tempered d →L[ℂ] (WholeTests d ℂ →L[ℂ] ℂ),
    (∀ u φ, r u φ = u (testToSchwartz d ℂ φ)) ∧ Function.Injective r ∧
    ∀ T : WholeTests d ℂ →L[ℂ] ℂ, T ∈ Set.range r ↔
      ∃ (m N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ φ : WholeTests d ℂ,
        ‖T φ‖ ≤ C * Schwartz.pValue m N (testToSchwartz d ℂ φ)

end Specs.JointAnalysis.AN11
