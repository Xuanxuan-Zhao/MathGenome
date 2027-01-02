import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.GameRules

namespace PC2D1.FND06.Cover
open GameRules
open PC2D1.FND05.SequenceTrees (body initial)
open PC2D1.FND05.SequenceTrees renaming Tree → PlayTree, Stream → Run
open scoped List
universe u v
variable {M : Type u} {N : Type v}

/-- Only the rooted pruned tree of each game is used. The payoffs are arbitrary.
The two alphabets can differ to accommodate announcements. The embeddings give
common names to moves, so equality at early levels is literal word equality
after naming, with no history-dependent recoding. -/
structure Projection (k : ℕ) (S : Game M) (T : Game N) where
  project : Subgame S → Subgame T
  length_eq : ∀ s, (project s).val.length = s.val.length
  prefix_map : ∀ s t, s.val <+: t.val → (project s).val <+: (project t).val
  early : ∃ (i : M ↪ M ⊕ N) (j : N ↪ M ⊕ N),
    List.map i '' (through S.tree (2*k)).val = List.map j '' (through T.tree (2*k)).val ∧
    ∀ s : Subgame S, s.val.length ≤ 2*k →
      s.val.map i = (project s).val.map j

/-- A strategy is represented by its entire tree of compatible histories. -/
abbrev Strategies (S : Game M) (p : Player) := {A : PlayTree M // Strategy S p A}

/-- One player's transfer along a fixed projection. A run lifts when all its
prefixes are projections of the prefixes of a single compatible run. -/
structure Transfer {k : ℕ} {S : Game M} {T : Game N}
    (π : Projection k S T) (p : Player) where
  send : Strategies S p → Strategies T p
  early : ∀ A (s : Subgame S), s.val.length ≤ 2*k →
    ((π.project s).val ∈ (send A).val.val ↔ s.val ∈ A.val.val)
  through_eq : ∀ m A B, through A.val m = through B.val m →
    through (send A).val m = through (send B).val m
  lift : ∀ A (y : Run N), y ∈ body (send A).val →
    ∃ x : Run M, x ∈ body A.val ∧ ∀ n, ∃ h : initial x n ∈ S.tree.val,
      (π.project ⟨initial x n, h⟩).val = initial y n

/-- S is the covering tree and T the base. Both players use the same projection. -/
structure KCover (k : ℕ) (S : Game M) (T : Game N) extends Projection k S T where
  transfer : ∀ p : Player, Transfer toProjection p

namespace Expected
def StrategiesType := {M : Type u} → Game M → Player → Type u
def ProjectionType := {M : Type u} → {N : Type v} → ℕ → Game M → Game N → Type (max u v)
def ProjectionValue := @Projection.{u,v}
def TransferType := {M : Type u} → {N : Type v} → {k : ℕ} → {S : Game M} → {T : Game N} →
  Projection k S T → Player → Type (max u v)
def TransferValue := @Transfer.{u,v}
def KCoverType := {M : Type u} → {N : Type v} → ℕ → Game M → Game N → Type (max u v)
def KCoverValue := @KCover.{u,v}
end Expected
end PC2D1.FND06.Cover
