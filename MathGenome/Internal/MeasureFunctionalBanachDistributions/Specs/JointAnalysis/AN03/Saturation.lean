import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.D05_01
import Mathlib.Data.Finset.Range

namespace JointAnalysis.Loeb.Expected
universe u

/-- Countable saturation, with indices starting at zero. The sort X may itself
be a power set, including a power set of pairs for graphs. -/
def countableSaturation : Prop :=
  ∀ (U : Ultrafilter ℕ), IsFree U → ∀ (X : Type u) [Nonempty X]
    (S₀ : InternalSet U X) (B : ℕ → InternalSet U X),
    (∀ j, realize (B j) ⊆ realize S₀) →
    (∀ F : Finset ℕ, ∃ x : Star U X, ∀ j ∈ F, x ∈ realize (B j)) →
    ∃ x : Star U X, x ∈ realize S₀ ∧ ∀ j, x ∈ realize (B j)

end JointAnalysis.Loeb.Expected
