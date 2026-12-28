import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Stability

open FirstOrder FirstOrder.Language
universe u v w z
namespace Specs.JointFoundations.FND03

variable {L : Language.{u,v}} {m n : ℕ}

def splitRankGE_type := ∀ {L : Language.{u,v}} {m n : ℕ},
  L.Formula (Fin m ⊕ Fin n) → ∀ {M : Type w} [L.Structure M],
  ((Fin m → M) → Prop) → ℕ → Prop

/-- P is the realization predicate of the formula with parameters fixed. -/
def splitRankGE_value (φ : L.Formula (Fin m ⊕ Fin n)) {M : Type w} [L.Structure M]
    (P : (Fin m → M) → Prop) : ℕ → Prop
  | 0 => ∃ a, P a
  | k+1 => ∃ d : Fin n → M,
      splitRankGE_value φ (fun a => P a ∧ φ.Realize (Sum.elim a d)) k ∧
      splitRankGE_value φ (fun a => P a ∧ ¬ φ.Realize (Sum.elim a d)) k

def splitRankDefinable_type : Prop :=
  ∀ {L : Language.{u,v}} {m n : ℕ} (φ : L.Formula (Fin m ⊕ Fin n))
    (k : ℕ) {α : Type z} (θ : L.Formula (Fin m ⊕ α)),
    ∃ ψ : L.Formula α, ∀ (M : Type w) [L.Structure M] (c : α → M),
      ψ.Realize c ↔ splitRankGE_value φ (fun a => θ.Realize (Sum.elim a c)) k

def splitRankBound_type : Prop :=
  ∀ {L : Language.{u,v}} {T : L.Theory}, CompleteWithInfiniteModel_value T →
    Stable_value T → ∀ {m n : ℕ} (φ : L.Formula (Fin m ⊕ Fin n)),
      ∃ k : ℕ, ∀ (M : Theory.ModelType.{u,v,w} T) (P : (Fin m → M) → Prop),
        ¬ splitRankGE_value φ P k

end Specs.JointFoundations.FND03
