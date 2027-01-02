import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.HenkinDecisions
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.Presentation

open FirstOrder FirstOrder.Language JointFoundations.FND03
namespace PC2D1.FND05.C04_02
open EffectiveSyntax HenkinDecisions
universe u v

def effectiveCompletenessSpec : Prop :=
  ∀ {L : Language.{u,v}} (S : Signature L) (T : L.Theory),
    ¬ Hilbert.Proves T ⊥ → ConsequenceDecidable S T →
    ∃ B : Presentation.Model L,
      ((∀ i, B.test i = true) ∨ ∃ n, ∀ i, B.test i = true ↔ i < n) ∧
      Computable B.test ∧ (letI := B.interp; B.domain ⊨ T) ∧
      Computable (Oracle.bit (Presentation.elementary S B))
end PC2D1.FND05.C04_02
