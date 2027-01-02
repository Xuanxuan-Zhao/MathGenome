import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.GameRules
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.SequenceTrees

namespace PC2D1.FND06.GameRules
open PC2D1.FND05.SequenceTrees (Word body)
open PC2D1.FND05.SequenceTrees renaming Tree → PlayTree, Stream → Run
open List (IsPrefix)
open scoped List
universe u
variable {M : Type u}
namespace Realization
abbrev Pruned := @PC2D1.FND06.GameRules.Pruned.{u}
abbrev Game := @PC2D1.FND06.GameRules.Game.{u}
abbrev Player := @PC2D1.FND06.GameRules.Player
abbrev turn := @PC2D1.FND06.GameRules.turn.{u}
abbrev Wins := @PC2D1.FND06.GameRules.Wins.{u}
abbrev Subgame := @PC2D1.FND06.GameRules.Subgame.{u}
abbrev subgameTree := @PC2D1.FND06.GameRules.subgameTree.{u}
abbrev subgamePayoff := @PC2D1.FND06.GameRules.subgamePayoff.{u}
abbrev start := @PC2D1.FND06.GameRules.start.{u}
abbrev through := @PC2D1.FND06.GameRules.through.{u}
abbrev Quasistrategy := @PC2D1.FND06.GameRules.Quasistrategy.{u}
abbrev QuasistrategyAt := @PC2D1.FND06.GameRules.QuasistrategyAt.{u}
abbrev Strategy := @PC2D1.FND06.GameRules.Strategy.{u}
abbrev StrategyAt := @PC2D1.FND06.GameRules.StrategyAt.{u}
abbrev Winning := @PC2D1.FND06.GameRules.Winning.{u}
abbrev WinningAt := @PC2D1.FND06.GameRules.WinningAt.{u}
abbrev Determined := @PC2D1.FND06.GameRules.Determined.{u}
abbrev DeterminedAt := @PC2D1.FND06.GameRules.DeterminedAt.{u}
end Realization

open PC2D1.FND05.SequenceTrees (initial length_initial cylinder)

private theorem initial_prefix (x : Run M) {i j : ℕ} (h : i ≤ j) :
    initial x i <+: initial x j := by
  refine List.prefix_iff_getElem.mpr ⟨by simpa only [length_initial] using h, ?_⟩
  intro k hk
  simp [initial]

theorem body_subgame (G : Game M) (p : Subgame G) :
    body (subgameTree G p) = body G.tree ∩ cylinder p.val := by
  ext x
  constructor
  · intro h
    refine ⟨fun n => (h n).1, ?_⟩
    change initial x p.val.length = p.val
    rcases (h p.val.length).2 with h₁ | h₂
    · exact h₁.eq_of_length (length_initial _ _)
    · exact (h₂.eq_of_length (length_initial _ _).symm).symm
  · rintro ⟨hx, hp⟩ n
    refine ⟨hx n, ?_⟩
    change initial x n <+: p.val ∨ p.val <+: initial x n
    change initial x p.val.length = p.val at hp
    rcases Nat.le_total n p.val.length with h | h
    · exact Or.inl (hp ▸ initial_prefix x h : initial x n <+: p.val)
    · exact Or.inr (hp ▸ initial_prefix x h : p.val <+: initial x n)

theorem strategy_iff (G : Game M) (P : Player) (S : PlayTree M) :
    Strategy G P S ↔
      [] ∈ S.val ∧ S.val ⊆ G.tree.val ∧ Pruned S ∧
      (∀ s ∈ S.val, turn s ≠ P → ∀ a : M, s ++ [a] ∈ G.tree.val → s ++ [a] ∈ S.val) ∧
      (∀ s ∈ S.val, turn s = P → ∃! a : M, s ++ [a] ∈ S.val) := by
  constructor
  · rintro ⟨⟨hr, hs, hn, ho⟩, hu⟩
    exact ⟨hr, fun _ h => (hs h).1, hn, fun s h => ho s h List.nil_prefix,
      fun s h => hu s h List.nil_prefix⟩
  · rintro ⟨hr, hs, hn, ho, hu⟩
    exact ⟨⟨hr, fun _ h => ⟨hs h, Or.inr List.nil_prefix⟩, hn,
      fun s h _ => ho s h⟩, fun s h _ => hu s h⟩

end PC2D1.FND06.GameRules
