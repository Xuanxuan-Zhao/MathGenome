import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Spaces
import Mathlib.SetTheory.Ordinal.Rank

namespace PC2D1.FND06.RankMaps
open PC2D1.FND05.SequenceTrees

abbrev Rooted := {T : PC2D1.FND05.SequenceTrees.Tree ℕ // [] ∈ T.val}
abbrev Node := Word ℕ

def Child (T : Rooted) (u s : Node) : Prop :=
  u ∈ T.val.val ∧ ∃ i : ℕ, u = s ++ [i]

/-- Total codes, with restrictions only on nodes and edges of S. -/
def Preserves (S T : Rooted) (f : Node → Node) : Prop :=
  (∀ s ∈ S.val.val, f s ∈ T.val.val) ∧
  ∀ u s, Child S u s → Child T (f u) (f s)

def Weak (S T : Rooted) : Prop :=
  ∃ f, Preserves S T f ∧ f [] = []

def Strict (S T : Rooted) : Prop :=
  ∃ f, Preserves S T f ∧ Child T (f []) []

/-- The default at inaccessible nodes is unused in rank comparisons. -/
noncomputable def nodeRank (T : Rooted) (s : Node) : Ordinal.{0} := by
  classical
  exact if h : Acc (Child T) s then h.rank else 0

noncomputable def rootRank (T : Rooted) := nodeRank T []

namespace Expected
def RootedType := Type
def NodeType := Type
def ChildType := Rooted → Node → Node → Prop
def PreservesType := Rooted → Rooted → (Node → Node) → Prop
def WeakType := Rooted → Rooted → Prop
def StrictType := Rooted → Rooted → Prop
def nodeRankType := Rooted → Node → Ordinal.{0}
def rootRankType := Rooted → Ordinal.{0}

def wf_iff : Prop := ∀ T : Rooted,
  WellFounded (Child T) ↔ ¬ (body T.val).Nonempty

def rank_eq : Prop := ∀ (T : Rooted) (s : Node), Acc (Child T) s →
  nodeRank T s = ⨆ u : {u // Child T u s}, Order.succ (nodeRank T u.val)

def rank_leaf : Prop := ∀ (T : Rooted) (s : Node),
  (∀ u, ¬ Child T u s) → nodeRank T s = 0

def into_branch : Prop := ∀ S T : Rooted,
  (body T.val).Nonempty → Weak S T ∧ Strict S T

def weak_iff : Prop := ∀ S T : Rooted, ¬ (body T.val).Nonempty →
  (Weak S T ↔ ¬ (body S.val).Nonempty ∧ rootRank S ≤ rootRank T)

def strict_iff : Prop := ∀ S T : Rooted, ¬ (body T.val).Nonempty →
  (Strict S T ↔ ¬ (body S.val).Nonempty ∧ rootRank S < rootRank T)
end Expected
end PC2D1.FND06.RankMaps
