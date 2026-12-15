import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticSieveDefs
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticIdealSizes

namespace OrdinaryV89.SexticRemoveSixth.Spec

open LocalUniformity.Eisenstein
open SexticSieveDefs.Spec SexticIdealSizes.Spec

/-- The cutoffs and the coefficient vector all vary in the loss estimate. -/
abbrev SieveData (S : Set (Ideal Integer)) :=
  Σ p : ℝ × ℝ, columnsValue S p.2 → ℂ

def unrestrictedBound (S : Set (Ideal Integer)) (β : ℝ) : Prop :=
  SexticIdeals.Spec.sieveBoundValue
    (fun i : SieveData S => i.1.1) (fun i => i.1.2)
    (fun i => ∑ᶠ k : elementsUpTo i.1.1,
      ‖∑ᶠ b : columnsValue S i.1.2, i.2 b * sexticSymbol b.val k.val‖ ^ 2)
    (fun i => dualBoundValue β i.1.1 i.1.2 *
      ∑ᶠ b : columnsValue S i.1.2, ‖i.2 b‖ ^ 2)

/-- Appendix B, the estimate obtained from the transposed hypothesis. -/
def removeSixthStatement : Prop :=
  ∀ (S : Set (Ideal Integer)) (β : ℝ), ValidExclusions ∅ S →
    7 / 6 < β → β ≤ 2 → hypothesisValue S β → unrestrictedBound S β

/-- The same passage to all rows once the restricted sieve has exponent one. -/
def removeSixthOneStatement : Prop :=
  ∀ (S : Set (Ideal Integer)), ValidExclusions ∅ S →
    hypothesisValue S 1 → unrestrictedBound S 1

end OrdinaryV89.SexticRemoveSixth.Spec
