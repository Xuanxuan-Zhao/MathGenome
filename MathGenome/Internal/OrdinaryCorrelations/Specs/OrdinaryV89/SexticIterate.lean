import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticSieveDefs
import Mathlib.Analysis.SpecificLimits.Basic

namespace OrdinaryV89.SexticIterate.Spec

open LocalUniformity.Eisenstein
open SexticSieveDefs.Spec (hypothesisValue)

/-- One iteration of the exponent in the restricted sextic sieve bound. -/
def stepStatement : Prop :=
  ∀ (S : Set (Ideal Integer)), ValidExclusions ∅ S →
    ∀ β : ℝ, 7 / 6 < β → β ≤ 2 → hypothesisValue S β →
      hypothesisValue S (2 - 5 / (6 * β - 1))

/-- The exponents obtained by starting at two decrease to (7/6). -/
def convergenceStatement : Prop :=
  ∀ β : ℕ → ℝ, β 0 = 2 → (∀ n, β (n + 1) = 2 - 5 / (6 * β n - 1)) →
    (∀ n, 7 / 6 < β n ∧ β n ≤ 2) ∧ StrictAnti β ∧
      Filter.Tendsto β Filter.atTop (nhds (7 / 6))

/-- The restricted bound with the term (B), with every positive loss
((2AB)^ε) and a constant uniform in both cutoffs. -/
def hypothesisOne : Prop :=
  ∀ (S : Set (Ideal Integer)), ValidExclusions ∅ S → hypothesisValue S 1

end OrdinaryV89.SexticIterate.Spec
