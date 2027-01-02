import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.C06_01

namespace PC2D1.FND06.Restriction
open GameRules
open PC2D1.FND05.SequenceTrees (Word body initial cylinder)
open PC2D1.FND05.SequenceTrees renaming Tree → PlayTree, Stream → Run
open scoped List
universe u
variable {M : Type u}

def restricted (G : Game M) (S : PlayTree M) (r : [] ∈ S.val) (h : Pruned S) : Game M :=
  ⟨S, r, h, G.payoff ∩ body S, fun _ hx => hx.2⟩

def CanWin (G : Game M) (p : Word M) : Prop :=
  ∃ hp : p ∈ G.tree.val, ∃ W, WinningAt G ⟨p,hp⟩ .I W

/-- Relative G-delta, using the prefix basis of the discrete product. -/
def RelativeGDelta (T : PlayTree M) (B : Set (Run M)) : Prop :=
  ∃ U : ℕ → Set (Run M), B = body T ∩ ⋂ n, U n ∧
    ∀ n, ∀ x ∈ body T, x ∈ U n → ∃ k, body T ∩ cylinder (initial x k) ⊆ U n

namespace Expected
def nonlosing : Prop :=
  ∀ {M : Type u} (G : Game M) (p : Subgame G), ¬ CanWin G p.val →
    ∃ S : PlayTree M, ∃ r : [] ∈ S.val, ∃ h : Pruned S,
      QuasistrategyAt G p .II S ∧
      (∀ s, s ∈ S.val ↔ s ∈ (subgameTree G p).val ∧
        ∀ t, p.val <+: t → t <+: s → ¬ CanWin G t) ∧
      ∀ s ∈ S.val, p.val <+: s → ¬ CanWin (restricted G S r h) s

def excludeGDelta : Prop :=
  ∀ {M : Type u} (G : Game M) (B : Set (Run M)), B ⊆ G.payoff →
    RelativeGDelta G.tree B → ¬ C06_01.HasWin G .I →
    ∃ S : PlayTree M, ∃ r : [] ∈ S.val, ∃ h : Pruned S,
      Quasistrategy G .II S ∧ Disjoint (body S) B ∧
      ¬ C06_01.HasWin (restricted G S r h) .I
end Expected
end PC2D1.FND06.Restriction
