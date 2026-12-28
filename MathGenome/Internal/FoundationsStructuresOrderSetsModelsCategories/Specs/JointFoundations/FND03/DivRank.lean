import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Fork

open FirstOrder FirstOrder.Language
universe u v w

namespace JointFoundations.FND03

/-- Trees consistent with the condition P on path realizations. Each node
chooses one schema, and the children are indexed by the natural numbers. -/
def divRankGE {L : Language.{u,v}} {n d : ℕ} {m : Fin d → ℕ}
    (Δ : ∀ i, L.Formula (Fin n ⊕ Fin (m i))) (k : ℕ)
    {M : Type w} [L.Structure M] : Set (Fin n → M) → ℕ → Prop
  | P, 0 => P.Nonempty
  | P, h+1 => ∃ (i : Fin d) (s : ℕ → Fin (m i) → M),
      (∀ j : Fin k → ℕ, Function.Injective j →
        ¬ ∃ a : Fin n → M, ∀ r, (Δ i).Realize (Sum.elim a (s (j r)))) ∧
      ∀ l, divRankGE Δ k {a | a ∈ P ∧ (Δ i).Realize (Sum.elim a (s l))} h

end JointFoundations.FND03

open JointFoundations.FND03
namespace Specs.JointFoundations.FND03

def divRankBound_type : Prop :=
  ∀ {L : Language.{u,v}} {T : L.Theory}, CompleteWithInfiniteModel_value T →
    SimpleTheory_value T → ∀ {n d : ℕ} {m : Fin d → ℕ}
    (Δ : ∀ i, L.Formula (Fin n ⊕ Fin (m i))) (k : ℕ), 0 < k →
    ∃ h : ℕ, ∀ (M : Type w) [L.Structure M] [Nonempty M] [M ⊨ T],
      ¬ divRankGE Δ k (Set.univ : Set (Fin n → M)) h

end Specs.JointFoundations.FND03
