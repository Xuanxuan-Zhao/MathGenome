import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.InternalJoin
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.InternalBranch
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.D01_09b4

open JointFoundations.FND02 JointFoundations.FND02.Core
namespace PC2D1.FND06.TwoBranches
open TypeRecords LiftData ResponseTree D01_09e1 Homogeneity InternalIteration
  InternalPrefixes InternalJoin
universe u

/-- The line is identified in the joined tree, with the duplicate root included. -/
def Outcome {M : Type u} (W : World M) (P : Data M) (A T D R x B C : M) : Prop :=
  (C = B ∧ Even W P C ∧ projects W.r P.ω P.X D R x) ∨
  ∃ f y, Odd W P T C f y ∧ projected W P x y ∧ W.r (W.pair x y) A ∧ ¬ inB W P A x

namespace Expected

def internalDichotomy : Prop :=
  ∀ {M : Type u} [Nonempty M] (W : World M) (P : Data M) (A : M)
    (H : {C // Hierarchy W C}) (T L L₁ R Γ : M), assumptions W P A →
    Defined W H → listing W P T → indiscernibles W P H L L₁ →
    construction W P H T L L₁ R Γ →
    ∀ F N j, Family W P T L R Γ F N j → ∀ D, (∀ z, W.r z D ↔ inV W z P.δ) →
    ∀ x, Omega.finiteSeq W.r P.X P.ω x →
    ∀ t B, Joined W P T F x t B N j →
    ∀ C, Cofinal W.r P.ω t C → ¬ Bad W.r P.ω t C → Outcome W P A T D R x B C

def internalEven : Prop :=
  ∀ {M : Type u} [Nonempty M] (W : World M) (P : Data M) (A : M)
    (H : {C // Hierarchy W C}) (T L L₁ R Γ : M), assumptions W P A →
    Defined W H → listing W P T → indiscernibles W P H L L₁ →
    construction W P H T L L₁ R Γ →
    ∀ F N j, Family W P T L R Γ F N j → ∀ D, (∀ z, W.r z D ↔ inV W z P.δ) →
    ∀ x, inB W P A x → limitWF W.r P.ω x N j ∧ projects W.r P.ω P.X D R x

/-- Standard specialization via the coded prefix family. Compare every ordinary
branch with its set of times, including the branch of all even stages. -/
def standard : Prop :=
  ∀ (W : World ZFSet.{u}), W.r = D01_09b1.V.{u}.r →
    ∀ (P : Data ZFSet.{u}) (A : ZFSet.{u}) (H : {C // Hierarchy W C}) (T L L₁ R Γ : ZFSet.{u}),
    assumptions W P A → Defined W H → listing W P T → indiscernibles W P H L L₁ →
    construction W P H T L L₁ R Γ →
    ∀ F N j, Family W P T L R Γ F N j → ∀ D, (∀ z, W.r z D ↔ inV W z P.δ) →
    ∀ x, Omega.finiteSeq W.r P.X P.ω x → ∀ t B, Joined W P T F x t B N j →
    (∀ i, W.r i P.ω ↔ ∃ n, i = W.num n) ∧
    (∀ f : ℕ → ZFSet.{u}, ∃ g, graphOn W.r g P.ω ∧ ∀ i, graphValue W.r g (W.num i) (f i)) ∧
    ∃ U : Iteration.OmegaTree.{u+1}, U.Nice ∧ U.Marked ∧ U.M 0 = D01_09b1.V.{u} ∧
      (∀ n, Parent W.r t (W.num n) (W.num (U.parent n))) ∧
      (∃ p : Iteration.Branch U, ∀ i, W.r i B ↔ ∃ n, i = W.num (p.b n)) ∧
      (∃ (p : Iteration.Branch U) (h : PadCompression.Laws p),
        WellFounded (PadCompression.diagram p h).edge) ∧
      ∀ p : Iteration.Branch U, ∃ (h : PadCompression.Laws p) (C : ZFSet.{u}),
        (∀ i, W.r i C ↔ ∃ n, i = W.num (p.b n)) ∧ Cofinal W.r P.ω t C ∧
        (WellFounded (PadCompression.diagram p h).edge ↔ ¬ Bad W.r P.ω t C) ∧
        (WellFounded (PadCompression.diagram p h).edge → Outcome W P A T D R x B C)

end Expected
end PC2D1.FND06.TwoBranches
