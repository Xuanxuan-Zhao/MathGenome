import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.InternalTrees
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.InternalPlays
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Measure

universe u
namespace PC2D1.FND06.Erasure
open JointFoundations.FND02 JointFoundations.FND02.Core Core.Omega Core.Recursion
open InternalPlays.Meaning InternalTrees
variable {M : Type u} (E : M → M → Prop)

/-- Projection on the body. F is an arbitrary internal relation, allowing parameters. -/
def Projects (w a t F : M) (P : M → Prop) : Prop :=
  ∃ D, (∀ x, E x D ↔ branch E w a t x) ∧ ClosedOn E w a D F ∧
    ∀ x, E x D → (P x ↔ ∃ y, graphValue E F x y)

def Expected.smallGames : Prop :=
  ∀ {M : Type u} [Nonempty M] (E : M → M → Prop), SetTheory.models E Core.ZFC →
    ∀ k, Core.measurableCardinal E k → ∀ w a t b, game E w a t b →
    Core.sizeBelow E t k → ∀ F,
    Projects E w a t F (fun x => E x b) ∨ Projects E w a t F (fun x => ¬ E x b) →
    determined E w a t b

def Expected.analyticIntegers : Prop :=
  ∀ {M : Type u} [Nonempty M] (E : M → M → Prop), SetTheory.models E Core.ZFC →
    (∃ k, Core.measurableCardinal E k) → ∀ w t b, game E w w t b →
    fullTree E w w t → (∃ F, Projects E w w t F (fun x => E x b)) →
    determined E w w t b

/-- The player p pursuing well-foundedness can be either player. -/
def Presentation (w a t b p D V : M) : Prop :=
  (∀ x, E x D ↔ branch E w a t x) ∧
  (∃ e F U, Enumeration E w e ∧ ClosedOn E w a D F ∧ Assignment E w e D F U V) ∧
  ∀ x R, graphValue E V x R → (wins E b p x ↔ minimalProperty E w R)

def Embeds (n R B f : M) : Prop :=
  finiteSeq E B n f ∧ ∀ i j c d, graphValue E f i c → graphValue E f j d →
    (graphValue E R i j ↔ E c d)

/-- On p's move i the extra coordinate announces f restricted to i+1.
The other player uses the empty set as a dummy coordinate. -/
def Lift (w p n s f r : M) : Prop :=
  graphOn E r n ∧ ∀ i z, graphValue E r i z →
    ∃ x y, graphValue E s i x ∧ kuratowski E x y z ∧
      (E i p → ∃ m, E m w ∧ nextSet E i m ∧ isRestriction E f m y) ∧
      (¬ E i p → voidSet E y)

/-- Arbitrary successive announcements are legal. Coherence is tested in the payoff. -/
def Decorated (w a t k p A T : M) : Prop :=
  treeCode E w A T ∧ ∀ r, E r T ↔ ∃ n s, E s t ∧ word E w a n s ∧
    graphOn E r n ∧ ∀ i z, graphValue E r i z →
      ∃ x y, graphValue E s i x ∧ kuratowski E x y z ∧
        (E i p → ∃ m, E m w ∧ nextSet E i m ∧ finiteSeq E k m y) ∧
        (¬ E i p → voidSet E y)

def Test (w k p D V r : M) : Prop :=
  ∃ x R f, E x D ∧ graphValue E V x R ∧ Embeds E w R k f ∧ Lift E w p w x f r

/-- Auxiliary game outcome expressed with the annotating player as beneficiary. -/
def Solution (w k p A T D V h S : M) : Prop :=
  strategy E w A T h S ∧ ∀ r, branch E w A S r → (Test E w k p D V r ↔ h = p)

/-- Agreement of replies on histories in the opponent's strategy, for all
coherent annotations drawn from B. Only visits at the opponent's turn count. -/
def Stable (w a t p q D V S B : M) : Prop :=
  ∀ n s x R f g r r', E s t → word E w a n s → E n q →
    E x D → isRestriction E x n s → graphValue E V x R →
    Embeds E n R B f → Embeds E n R B g →
    Lift E w p n s f r → Lift E w p n s g r' → E r S → E r' S →
    ∀ u v z z', E u S → E v S → child E w n r u → child E w n r' v →
      graphValue E u n z → graphValue E v n z' → z = z'

end PC2D1.FND06.Erasure
