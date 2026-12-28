import Mathlib.Data.Set.Countable
import Mathlib.Data.Finset.Card

namespace Specs.JointFoundations.FND03

universe u v w

def infiniteRamsey : Prop :=
  ∀ {α : Type u} [Infinite α] {β : Type v} [Finite β]
    (r : ℕ) (_ : 0 < r) (c : ∀ s : Finset α, s.card = r → β),
    ∃ H : Set α, H.Countable ∧ H.Infinite ∧
      ∃ b : β, ∀ (s : Finset α) (hs : s.card = r), ↑s ⊆ H → c s hs = b

def simultaneousRamsey : Prop :=
  ∀ {α : Type u} [Infinite α] {ι : Type w} [Finite ι]
    {β : ι → Type v} [∀ i, Finite (β i)]
    (r : ι → ℕ) (_ : ∀ i, 0 < r i)
    (c : ∀ i, ∀ s : Finset α, s.card = r i → β i),
    ∃ H : Set α, H.Countable ∧ H.Infinite ∧
      ∀ i, ∃ b : β i, ∀ (s : Finset α) (hs : s.card = r i), ↑s ⊆ H → c i s hs = b

end Specs.JointFoundations.FND03
