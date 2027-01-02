import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.InternalBranchCodes

open JointFoundations.FND02 JointFoundations.FND02.Core
universe u
namespace PC2D1.FND06.InternalBranchTables
open InternalIteration
variable {M : Type u} (E : M → M → Prop)

def Fixed (o t x : M) :=
  (∀ i, E i o → Domain E o t i x) ∧
  ∀ i j, Ancestor E o t i j → Map E o t i j x x

/-- P codes the immediate parent relation and R the reflexive tree order.
D and F are graphs indexed by the full internal omega. -/
structure Tables (o t P R B D θ F : M) : Prop where
  parent : ∀ p, E p P ↔ ∃ i j, E i o ∧ E j o ∧ Link E t i j ∧ kuratowski E i j p
  order : ∀ p, E p R ↔ ∃ i j, Ancestor E o t i j ∧ kuratowski E i j p
  branches : ∀ b, E b B ↔ Cofinal E o t b
  domains : graphOn E D o
  through : ∀ n d, graphValue E D n d → ∀ b, E b d ↔ E b B ∧ E n b
  bound : isOrdSet E θ
  family : graphOn E F o
  rows : ∀ n d f, graphValue E D n d → graphValue E F n f →
    Into E f d θ ∧ Domain E o t n f ∧ (Zero E d → Zero E f)
  decrease : ∀ m n f g b a c, Ancestor E o t m n → m ≠ n →
    graphValue E F m f → graphValue E F n g → E b B → E n b →
    graphValue E f b a → graphValue E g b c →
    ∃ y, Map E o t m n a y ∧ E c y
  fixParent : Fixed E o t P
  fixOrder : Fixed E o t R
  fixBranches : Fixed E o t B
  fixReal : ∀ b, E b B → Fixed E o t b
  fixDomain : ∀ n d, graphValue E D n d → Fixed E o t d
  moved : ∀ z n, Zero E z → E n o → ∃ y, Map E o t z n θ y ∧ Le E θ y

def Expected.tables : Prop :=
  ∀ {V : Type u} [Nonempty V] (r : V → V → Prop), SetTheory.models r Core.ZFC →
    ∀ o, Omega.leastInductive r o → ∀ t, OmegaTree r o t →
    (∀ b, Cofinal r o t b → Bad r o t b) →
    ∃ P R B D θ F, Tables r o t P R B D θ F

end PC2D1.FND06.InternalBranchTables
