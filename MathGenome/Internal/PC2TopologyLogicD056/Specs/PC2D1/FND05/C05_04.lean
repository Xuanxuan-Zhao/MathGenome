import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.BorelSeparator
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.BorelTruth

namespace PC2D1.FND05.C05_04.Expected
open SequenceTrees Lightface BorelSyntax

/-- The two index transformations work simultaneously for every base oracle.
The second conjunct presents separation directly for analytic sets. -/
def separation : Prop :=
  BorelSeparator.Expected.separate ∧
  ∀ (z : Base) (A B : Set Baire),
    Sigma11 (m := 0) (r := 1) z (fun _ x => x 0 ∈ A) →
    Sigma11 (m := 0) (r := 1) z (fun _ x => x 0 ∈ B) →
    Disjoint A B → ∃ C : Code z, A ⊆ denotes C ∧ Disjoint (denotes C) B

def suslinKleene : Prop :=
  ∀ (z : Base) (A : Set Baire),
    (∃ C : Code z, denotes C = A) ↔
      Delta11 (m := 0) (r := 1) z (fun _ x => x 0 ∈ A)

end PC2D1.FND05.C05_04.Expected
