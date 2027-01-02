import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.InternalPrefixes
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.InternalBranchCodes

open JointFoundations.FND02 JointFoundations.FND02.Core
namespace PC2D1.FND06.InternalJoin
open TypeRecords LiftData ResponseTree D01_09e1 Homogeneity InternalIteration InternalOddRound
  InternalPrefixes
universe u
variable {M : Type u} (W : World M) (P : Data M)

/-- The first even edge leaves the second name of the root. -/
def Even (B : M) : Prop :=
  ∀ b, W.r b B ↔ b = W.num 1 ∨ ∃ n, W.r n P.ω ∧ Twice W n b

/-- f enumerates the listing indices on the odd branch. -/
structure Odd (T B f y : M) : Prop where
  indices : Into W.r f P.ω P.ω
  start : graphValue W.r f (W.num 0) (W.num 0)
  increasing : InternalBranchCodes.Increasing W.r P.ω f
  range : ∀ b, W.r b B ↔ b = W.num 0 ∨
    ∃ i n a, graphValue W.r f i n ∧ Twice W n a ∧ Next W.r a b
  previous : ∀ i j m n, Next W.r i j → graphValue W.r f i m → graphValue W.r f j n →
    ∃ t u, graphValue W.r T n t ∧ graphValue W.r T m u ∧ cut W.r t i u
  real : Omega.finiteSeq W.r P.ω P.ω y
  lengths : ∀ i n, graphValue W.r f i n →
    ∃ t, graphValue W.r T n t ∧ Omega.finiteSeq W.r P.ω i t ∧ cut W.r y i t
  union_eq : ∀ z, W.r z y ↔ ∃ i n t, graphValue W.r f i n ∧ graphValue W.r T n t ∧ W.r z t

structure Joined (T F x t B : M) (N : M → Set M) (j : M → M → M → M) : Prop where
  nice : OmegaTree W.r P.ω t
  prefixes : ∀ n s c a q G, cut W.r x n s → Entry W F s n c a q G →
    cut W.r t a c ∧ InternalEvaluation.Stable W.r P.ω c t a
  covers : ∀ i, W.r i P.ω → ∃ n s c a q G, cut W.r x n s ∧ Entry W F s n c a q G ∧ W.r i a
  even : Even W P B
  cofinal : Cofinal W.r P.ω t B
  branches : ∀ C, Cofinal W.r P.ω t C → C = B ∨ ∃ f y, Odd W P T C f y
  limit : ¬ Bad W.r P.ω t B ↔ limitWF W.r P.ω x N j

def Expected.join : Prop :=
  ∀ {M : Type u} [Nonempty M] (W : World M) (P : Data M) (A : M)
    (H : {C // Hierarchy W C}) (T L L₁ R Γ : M), assumptions W P A →
    Defined W H → listing W P T → indiscernibles W P H L L₁ →
    construction W P H T L L₁ R Γ →
    ∀ F N j, Family W P T L R Γ F N j → ∀ x, Omega.finiteSeq W.r P.X P.ω x →
      ∃ t B, Joined W P T F x t B N j

end PC2D1.FND06.InternalJoin
