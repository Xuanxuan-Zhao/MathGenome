import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.KernelDefs
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

namespace OrdinaryV89.ShortRowSpec

/-- The short-row estimate (rr-shortrow), uniform in the real center and scale.
Both endpoints of the prime-power sum are included. -/
def shortRowStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ T y : ℝ, 8 ≤ T → T ^ (2 / rho0) ≤ y →
    (∑ n ∈ (Finset.Ioc 0 ⌊y + 4 * y / T⌋₊).filter
        (fun n : ℕ => |(n : ℝ) - y| ≤ 4 * y / T),
        ArithmeticFunction.vonMangoldt n) ≤ C * (y / T)

end OrdinaryV89.ShortRowSpec
