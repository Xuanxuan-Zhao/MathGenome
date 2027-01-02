import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.InternalCuts

open JointFoundations.FND02 JointFoundations.FND02.Core
universe u
namespace PC2D1.FND06.DescentCutLegal
open InternalIteration InternalCuts

def Expected.legal : Prop :=
  ∀ {M : Type u} [Nonempty M] {E : M → M → Prop} {o t D : M},
  SetTheory.models E Core.ZFC → Omega.leastInductive E o → OmegaTree E o t →
  (∀ i, E i o → ∃ b k r g, Active E t i b k r g) → Diagram E o t D →
  ∀ {i j b k r g β B C U J γ P F W K δ Q R X N : M},
  E i o → Next E i j → Active E t i b k r g →
  Row E D i β B C U J → Row E D b γ P F W K → Row E D j δ Q R X N →
  ∀ {v T q : M}, Bound E v → transSet E v → transSet E T →
  E o v → E o T → (∀ n, E n o → E n v) → (∀ n, E n o → E n T) →
  (∀ x, E x T → ∃! y, E y v ∧ graphValue E q y x) →
  (∀ {α : Type} [Finite α] (φ : Form α) (s : α → {x // E x T}) (w : α → {x // E x v}),
    (∀ i, graphValue E q (w i).val (s i).val) →
    (Core.truth (fun x y => E x.val y.val) φ s ↔ Core.truth (fun x y => E x.val y.val) φ w)) →
  graphValue E q o o → (∀ n, E n o → graphValue E q n n) →
  ∀ {A P' k' r' g' : M},
  E B v → E P v → E k v → E r v → E g v →
  E A T → E P' T → E k' T → E r' T → E g' T →
  graphValue E q B A → graphValue E q P P' → graphValue E q k k' →
  graphValue E q r r' → graphValue E q g g' →
  Legal E (fun x => E x A) (fun x => E x P') o k' r' g'
end PC2D1.FND06.DescentCutLegal
