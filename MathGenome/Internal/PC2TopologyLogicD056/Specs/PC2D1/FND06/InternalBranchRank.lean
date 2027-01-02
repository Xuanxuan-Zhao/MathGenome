import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.InternalBranchTables
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.AbsoluteTree

open JointFoundations.FND02 JointFoundations.FND02.Core Core.Recursion
universe u
namespace PC2D1.FND06.InternalBranchRank
open InternalIteration InternalBranchTables
variable {M : Type u} (E : M → M → Prop)

def Vertex (o t θ x : M) :=
  ∃ n f d, E n o ∧ kuratowski E n f x ∧
    (∀ b, E b d ↔ Cofinal E o t b ∧ E n b) ∧ Into E f d θ

def Below (o t x y : M) :=
  ∃ n f m g, kuratowski E n f x ∧ kuratowski E m g y ∧
    Ancestor E o t m n ∧ m ≠ n ∧
    ∀ b, Cofinal E o t b → E n b →
      ∃ a c, graphValue E f b a ∧ graphValue E g b c ∧ E a c

structure Test (o t θ A R : M) : Prop where
  nodes : ∀ x, E x A ↔ Vertex E o t θ x
  edges : ∀ p, E p R ↔ ∃ x y, E x A ∧ E y A ∧ Below E o t x y ∧ kuratowski E x y p

def RankGraph (A R h : M) :=
  AbsoluteTree.Ranking E A R h ∧
  ∀ x y, E x A → graphValue E h x y →
    ∀ a, E a y ↔ ∃ i, E i A ∧ graphValue E R i x ∧
      ∃ z, graphValue E h i z ∧ Le E a z

/-- L lists the evaluations at the rows of F. The same images of the
test and rank at n work simultaneously for all its strict ancestors. -/
def Transport (o t A R h F L : M) :=
  InternalBranchCodes.Decreases E o t L ∧
  ∀ z n f a, Zero E z → graphValue E F n f → graphValue E L n a →
    ∃ U S H x, Map E o t z n A U ∧ Map E o t z n R S ∧ Map E o t z n h H ∧
      kuratowski E n f x ∧ E x U ∧ graphValue E H x a ∧
      ∀ m g, Ancestor E o t m n → m ≠ n → graphValue E F m g →
        ∃ k y, Map E o t m n g k ∧ kuratowski E m k y ∧ E y U ∧ graphValue E S x y

def Expected.rank : Prop :=
  ∀ {V : Type u} [Nonempty V] (r : V → V → Prop), SetTheory.models r Core.ZFC →
    ∀ o, Omega.leastInductive r o → ∀ t, OmegaTree r o t →
    (∀ θ, isOrdSet r θ → ∃ A R h, Test r o t θ A R ∧ minimalProperty r A R ∧
      RankGraph r A R h ∧ ∀ P Q B D F, Tables r o t P Q B D θ F →
        ∃ L, Transport r o t A R h F L ∧ Descent r o t) ∧
    ((∀ b, Cofinal r o t b → Bad r o t b) → Descent r o t)

end PC2D1.FND06.InternalBranchRank
