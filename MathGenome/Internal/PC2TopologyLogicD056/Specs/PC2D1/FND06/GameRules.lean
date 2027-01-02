import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.SequenceTrees

namespace PC2D1.FND06.GameRules
open PC2D1.FND05.SequenceTrees (Word body)
open PC2D1.FND05.SequenceTrees renaming Tree → PlayTree, Stream → Run
open List (IsPrefix)
open scoped List
universe u
variable {M : Type u}

/-- The move alphabet carries no additional structure. -/
def Pruned (T : PlayTree M) : Prop :=
  ∀ s ∈ T.val, ∃ a : M, s ++ [a] ∈ T.val

structure Game (M : Type u) where
  tree : PlayTree M
  root : [] ∈ tree.val
  pruned : Pruned tree
  payoff : Set (Run M)
  legal : payoff ⊆ body tree

inductive Player where
  | I
  | II
  deriving DecidableEq

def turn (s : Word M) : Player :=
  if s.length % 2 = 0 then .I else .II

def Wins (G : Game M) (P : Player) (x : Run M) : Prop :=
  match P with
  | .I => x ∈ G.payoff
  | .II => x ∉ G.payoff

/-- Keep the forced past, so all levels and winner tests are absolute. -/
abbrev Subgame (G : Game M) := {p : Word M // p ∈ G.tree.val}

def subgameTree (G : Game M) (p : Subgame G) : PlayTree M :=
  ⟨{s | s ∈ G.tree.val ∧ (s <+: p.val ∨ p.val <+: s)}, by
    intro s t h ht
    refine ⟨G.tree.property h ht.1, ?_⟩
    rcases ht.2 with htp | hpt
    · exact Or.inl (h.trans htp)
    · exact List.prefix_or_prefix_of_prefix h hpt⟩

/-- The original payoff restricted to runs through the given position. -/
def subgamePayoff (G : Game M) (p : Subgame G) : Set (Run M) :=
  G.payoff ∩ body (subgameTree G p)

def QuasistrategyAt (G : Game M) (p : Subgame G) (P : Player) (S : PlayTree M) : Prop :=
  p.val ∈ S.val ∧ S.val ⊆ (subgameTree G p).val ∧ Pruned S ∧
    ∀ s ∈ S.val, p.val <+: s → turn s ≠ P →
      ∀ a : M, s ++ [a] ∈ G.tree.val → s ++ [a] ∈ S.val

def StrategyAt (G : Game M) (p : Subgame G) (P : Player) (S : PlayTree M) : Prop :=
  QuasistrategyAt G p P S ∧
    ∀ s ∈ S.val, p.val <+: s → turn s = P → ∃! a : M, s ++ [a] ∈ S.val

def WinningAt (G : Game M) (p : Subgame G) (P : Player) (S : PlayTree M) : Prop :=
  StrategyAt G p P S ∧ ∀ x ∈ body S, Wins G P x

def DeterminedAt (G : Game M) (p : Subgame G) : Prop :=
  ∃ P S, WinningAt G p P S

def start (G : Game M) : Subgame G := ⟨[], G.root⟩

def Quasistrategy (G : Game M) := QuasistrategyAt G (start G)
def Strategy (G : Game M) := StrategyAt G (start G)
def Winning (G : Game M) := WinningAt G (start G)
def Determined (G : Game M) := DeterminedAt G (start G)

def through (S : PlayTree M) (m : ℕ) : PlayTree M :=
  ⟨{s | s ∈ S.val ∧ s.length ≤ m}, by
    intro s t h ht
    exact ⟨S.property h ht.1, h.length_le.trans ht.2⟩⟩

namespace Expected
def GameValue := @Game.{u}
def PlayerValue := Player
def PrunedType := {M : Type u} → PlayTree M → Prop
def GameType := Type u → Type u
def PlayerType := Type
def turnType := {M : Type u} → Word M → Player
def WinsType := {M : Type u} → Game M → Player → Run M → Prop
def SubgameType := {M : Type u} → Game M → Type u
def subgameTreeType := {M : Type u} → (G : Game M) → Subgame G → PlayTree M
def subgamePayoffType := {M : Type u} → (G : Game M) → Subgame G → Set (Run M)
def startType := {M : Type u} → (G : Game M) → Subgame G
def throughType := {M : Type u} → PlayTree M → ℕ → PlayTree M
def QuasistrategyType := {M : Type u} → Game M → Player → PlayTree M → Prop
def QuasistrategyAtType := {M : Type u} → (G : Game M) → Subgame G → Player → PlayTree M → Prop
def StrategyType := {M : Type u} → Game M → Player → PlayTree M → Prop
def StrategyAtType := {M : Type u} → (G : Game M) → Subgame G → Player → PlayTree M → Prop
def WinningType := {M : Type u} → Game M → Player → PlayTree M → Prop
def WinningAtType := {M : Type u} → (G : Game M) → Subgame G → Player → PlayTree M → Prop
def DeterminedType := {M : Type u} → Game M → Prop
def DeterminedAtType := {M : Type u} → (G : Game M) → Subgame G → Prop

def body_subgame : Prop :=
  ∀ {M : Type u} (G : Game M) (p : Subgame G),
    body (subgameTree G p) = body G.tree ∩ FND05.SequenceTrees.cylinder p.val

def strategy_iff : Prop :=
  ∀ {M : Type u} (G : Game M) (P : Player) (S : PlayTree M),
    Strategy G P S ↔
      [] ∈ S.val ∧ S.val ⊆ G.tree.val ∧ Pruned S ∧
      (∀ s ∈ S.val, turn s ≠ P → ∀ a : M, s ++ [a] ∈ G.tree.val → s ++ [a] ∈ S.val) ∧
      (∀ s ∈ S.val, turn s = P → ∃! a : M, s ++ [a] ∈ S.val)
end Expected
end PC2D1.FND06.GameRules
