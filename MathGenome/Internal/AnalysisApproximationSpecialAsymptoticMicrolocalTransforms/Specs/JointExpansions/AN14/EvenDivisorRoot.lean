import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Complex.Basic

namespace Specs.JointExpansions.AN14

def evenDivisorRoot : Prop :=
  ∀ (f : ℂ → ℂ), Meromorphic f →
    (∀ z, ∃ j : ℤ, meromorphicOrderAt f z = ↑(2 * j)) →
    ∀ (a b : ℂ), AnalyticAt ℂ f a → f a ≠ 0 → b ^ 2 = f a →
      ∃ r : ℂ → ℂ, Meromorphic r ∧ (∀ z, r z ^ 2 = f z) ∧
        AnalyticAt ℂ r a ∧ r a = b

end Specs.JointExpansions.AN14
