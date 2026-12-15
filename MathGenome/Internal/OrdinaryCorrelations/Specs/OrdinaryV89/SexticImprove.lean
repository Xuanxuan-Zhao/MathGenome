import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticSieveDefs

namespace OrdinaryV89.SexticImprove.Spec

open LocalUniformity.Eisenstein
open SexticSieveDefs.Spec

/-- The improvement in (cut-improve) on the range (A \ge B \ge 1). -/
def improveStatement : Prop :=
  ∀ (S : Set (Ideal Integer)), ValidExclusions ∅ S →
    ∀ β : ℝ, 7 / 6 < β → β ≤ 2 → hypothesisValue S β →
      SexticIdeals.Spec.sieveBoundValue (ι := {p : ℝ × ℝ // p.2 ≤ p.1})
        (fun p => p.val.1) (fun p => p.val.2)
        (fun p => sieveNormValue S p.val.1 p.val.2)
        (fun p => p.val.1 + p.val.1 ^ (5 / 6 : ℝ) * p.val.2 ^ (1 / 3 : ℝ) +
          p.val.1 ^ (1 - β) * p.val.2 ^ (2 * β - 1))

end OrdinaryV89.SexticImprove.Spec
