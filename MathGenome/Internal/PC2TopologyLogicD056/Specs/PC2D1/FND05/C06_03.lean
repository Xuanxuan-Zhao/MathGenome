import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RemoveEquality
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.GraphTags

namespace PC2D1.FND05.C06_03
open FirstOrder FirstOrder.Language EffectiveSyntax GraphTags
universe u v w

/-- The target syntax has only edge atoms, negation, conjunction and existential
quantification. The code map acts on sentences for any effective input numbering. -/
def reductionSpec : Prop :=
  ∀ (L : Language.{u,v}) [Finite L.Symbols],
    Nonempty (Signature L) ∧ Function.Injective GraphF.code ∧
    ∃ tr : L.Sentence → GraphF,
      (∀ S : Signature L, ∃ f : ℕ → ℕ, Computable f ∧
        ∀ p, f (sent S p) = (tr p).code) ∧
      ∀ p, (tr p).closedIn [] ∧
        (RemoveEquality.Sat.{u,v,w} p ↔
          ∃ (V : Type w) (_ : Nonempty V) (E : V → V → Prop) (a : Name → V),
            (tr p).holds E a)

end PC2D1.FND05.C06_03
