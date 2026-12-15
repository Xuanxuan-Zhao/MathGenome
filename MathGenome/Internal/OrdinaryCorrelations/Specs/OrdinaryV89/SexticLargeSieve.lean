import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticRemoveSixth

namespace OrdinaryV89.SexticLargeSieve.Spec

open LocalUniformity.Eisenstein
open SexticIdeals.Spec SexticSieveDefs.Spec SexticIdealSizes.Spec
open SexticRemoveSixth.Spec (SieveData)

/-- Appendix B, Lemma B.3, with both cutoffs on good sixth-power-free ideals. -/
def restrictedStatement : Prop :=
  ∀ (S : Set (Ideal Integer)), ValidExclusions ∅ S →
    sieveBoundValue (ι := ℝ × ℝ) Prod.fst Prod.snd
      (fun p => sieveNormValue S p.1 p.2)
      (fun p => p.1 + p.2 + p.1 ^ (5 / 6 : ℝ) * p.2 ^ (1 / 3 : ℝ) +
        p.1 ^ (1 / 3 : ℝ) * p.2 ^ (5 / 6 : ℝ))

/-- Appendix B, Lemma B.3, with all nonzero lattice elements as rows.
The loss constant is uniform in both cutoffs and in the coefficient vector. -/
def allRowsStatement : Prop :=
  ∀ (S : Set (Ideal Integer)), ValidExclusions ∅ S →
    sieveBoundValue
      (fun i : SieveData S => i.1.1) (fun i => i.1.2)
      (fun i => ∑ᶠ k : elementsUpTo i.1.1,
        ‖∑ᶠ b : columnsValue S i.1.2, i.2 b * sexticSymbol b.val k.val‖ ^ 2)
      (fun i => (i.1.1 + i.1.2 * i.1.1 ^ (1 / 6 : ℝ) +
        i.1.1 ^ (5 / 6 : ℝ) * i.1.2 ^ (1 / 3 : ℝ) +
        i.1.1 ^ (1 / 3 : ℝ) * i.1.2 ^ (5 / 6 : ℝ)) *
        ∑ᶠ b : columnsValue S i.1.2, ‖i.2 b‖ ^ 2)

end OrdinaryV89.SexticLargeSieve.Spec
