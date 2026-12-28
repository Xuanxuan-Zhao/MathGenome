import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Rank

open FirstOrder
universe u v w
namespace Specs.JointFoundations.FND03

def morleyRankGE_mono_type : Prop :=
  ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M]
    {n : ℕ} {X Y : Set (Fin n → M)} {α : Ordinal.{w}},
    X ⊆ Y → morleyRankGE_value L X α → morleyRankGE_value L Y α

def morleyRankGE_anti_type : Prop :=
  ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M]
    {n : ℕ} {X : Set (Fin n → M)} {α β : Ordinal.{w}},
    β ≤ α → morleyRankGE_value L X α → morleyRankGE_value L X β

/-- The maximum rule at every threshold includes both infinite ranks. -/
def morleyRankGE_sUnion_type : Prop :=
  ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M]
    {n : ℕ} {S : Set (Set (Fin n → M))} {α : Ordinal.{w}},
    S.Finite → (∀ X ∈ S, (Set.univ : Set M).Definable L X) →
    (morleyRankGE_value L (⋃₀ S) α ↔ ∃ X ∈ S, morleyRankGE_value L X α)

def morleyRank_bounded_type : Prop :=
  ∀ (L : Language.{u,v}) (M : Type w) [L.Structure M] [Nonempty M],
    ∃ γ : Ordinal.{w}, ∀ (n : ℕ) (X : Set (Fin n → M)) (α : Ordinal.{w}),
      HasMorleyRank_value L X α → α < γ

def totallyTranscendental_iff_rank_type : Prop :=
  ∀ (L : Language.{u,v}) (M : Type w) [L.Structure M] [Nonempty M],
    IsTotallyTranscendental_value L M ↔
      ∀ (n : ℕ) (X : Set (Fin n → M)), (Set.univ : Set M).Definable L X →
        X.Nonempty → ∃ α, HasMorleyRank_value L X α

end Specs.JointFoundations.FND03
