import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.InternalEvenRound

open JointFoundations.FND02 JointFoundations.FND02.Core
namespace PC2D1.FND06.InternalPrefixes
open TypeRecords LiftData ResponseTree D01_09e1 Homogeneity InternalIteration InternalOddRound
universe u
variable {M : Type u} (W : World M) (P : Data M)

/-- At word s the nested graph stores length, word, edge code, endpoint,
paired input/response graph and witness graph. Each nonempty edge entry
stores its parent, critical point, strength and extender. -/
def Entry (F s n c a q G : M) : Prop :=
  graphValue W.r F s (key W n s c a q G)

/-- One table on all the words. The diagonal entries give stage membership. -/
def Tables (F : M) : Prop :=
  ∀ b, ∃ d f, graphOn W.r f d ∧ ∀ z y, graphValue W.r f z y ↔
    ∃ s n c a q G i j x, Entry W F s n c a q G ∧ Le W.r j a ∧ W.r x b ∧
      z = W.pair s (W.pair i (W.pair j x)) ∧ Map W.r P.ω c i j x y

/-- The same two set functions drive all rounds, independently of the
next letter. Their values are read only at reached arguments. -/
def Recurs (T L R Γ F : M) : Prop :=
  ∃ J D U B V, graphOn W.r U D ∧ graphOn W.r V B ∧
    ∀ s n c a q G, Entry W F s n c a q G →
      ∃ d o g u κ r c' e w,
        graphValue W.r U (key W n s c a q G) (output W d o g u κ r) ∧
        graphValue W.r V (W.pair (key W n s c a q G) (output W d o g u κ r))
          (W.pair c' (W.pair e w)) ∧
        Extension W P T L Γ n s c a q G d o g u κ r ∧
        InternalEvenRound.Completion W P T L J R Γ n s a q G d o g u κ r c' e w ∧
        ∀ x, W.r x P.X → ∃ m t p H, Next W.r n m ∧ InternalEvenRound.Append W n m s x t ∧
          InternalEvenRound.Append W n m q (W.pair x w) p ∧
          InternalEvenRound.Append W n m G g H ∧ Entry W F t m c' e p H

structure Family (T L R Γ F : M) (N : M → Set M) (j : M → M → M → M) : Prop where
  graph : ∃ D, graphOn W.r F D ∧ ∀ s, W.r s D ↔ word W.r P.ω P.X s
  start : let z := W.num 0
          Entry W F z z z z z z
  total : ∀ s n, W.r n P.ω → Omega.finiteSeq W.r P.X n s → ∃ c a q G, Entry W F s n c a q G
  valid : ∀ s n c a q G, Entry W F s n c a q G → Prefix W P T L R Γ n s c a q G
  stages : ∀ s n c a q G, Entry W F s n c a q G → InternalStages.Result W.r P.ω c a
  delta : ∀ s n c a q G, Entry W F s n c a q G →
    ∀ i k, Ancestor W.r P.ω c i k → Map W.r P.ω c i k P.δ P.δ
  recursion : Recurs W P T L R Γ F
  agree : ∀ s m c a q G t n d b p H, Entry W F s m c a q G → Entry W F t n d b p H →
    setIncl W.r s t → Le W.r m n ∧ Le W.r a b ∧ cut W.r d a c ∧ cut W.r p m q ∧
      cut W.r H m G ∧ InternalEvaluation.Stable W.r P.ω c d a
  tables : Tables W P F
  models : ∀ s n c a q G, Entry W F s n c a q G → N s = InternalIteration.Domain W.r P.ω c a
  maps : ∀ s m c a q G t n d b p H, Entry W F s m c a q G → Entry W F t n d b p H →
    setIncl W.r s t → Ancestor W.r P.ω d a b ∧ ∀ x, x ∈ N s → Map W.r P.ω d a b x (j s t x)
  restrictions : Homogeneity.restrictions W.r P.ω P.X N j

namespace Expected
def FamilyType := ∀ {M : Type u}, World M → Data M → M → M → M → M → M →
  (M → Set M) → (M → M → M → M) → Prop
def FamilyValue := @InternalPrefixes.Family.{u}
def coherent : Prop :=
  ∀ {M : Type u} [Nonempty M] (W : World M) (P : Data M) (A : M)
    (H : {C // Hierarchy W C}) (T L L₁ R Γ : M), assumptions W P A →
    Defined W H → listing W P T → indiscernibles W P H L L₁ →
    construction W P H T L L₁ R Γ →
    ∃ F N j, Family W P T L R Γ F N j
end Expected
end PC2D1.FND06.InternalPrefixes
