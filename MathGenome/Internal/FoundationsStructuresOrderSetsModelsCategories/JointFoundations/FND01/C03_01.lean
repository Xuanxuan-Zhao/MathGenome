import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

namespace JointFoundations.FND01.C03_01

universe u v

theorem uniqueSize :
  ∀ (A : Type u), (∃ m : ℕ, Nonempty (A ≃ Fin m)) →
    ∃! m : ℕ, Nonempty (A ≃ Fin m) := by
  rintro A ⟨m, ⟨e⟩⟩
  refine ⟨m, ⟨e⟩, ?_⟩
  rintro n ⟨d⟩
  simpa only [Fintype.card_fin] using Fintype.card_congr (d.symm.trans e)

theorem finiteCardinality :
  ∀ (A : Type u) (B : Type v) (m n : ℕ),
    Nonempty (A ≃ Fin m) → Nonempty (B ≃ Fin n) →
    (∀ f : A → B, Function.Injective f → m ≤ n) ∧
    (∀ f : A → B, Function.Surjective f → n ≤ m) ∧
    (m = n → ∀ f : A → B, Function.Injective f ↔ Function.Surjective f) ∧
    Nonempty ((A ⊕ B) ≃ Fin (m + n)) ∧
    Nonempty ((A × B) ≃ Fin (m * n)) := by
  rintro A B m n ⟨e⟩ ⟨d⟩
  let := Fintype.ofEquiv (Fin m) e.symm
  let := Fintype.ofEquiv (Fin n) d.symm
  have ha : Fintype.card A = m := (Fintype.card_congr e).trans (Fintype.card_fin m)
  have hb : Fintype.card B = n := (Fintype.card_congr d).trans (Fintype.card_fin n)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro f hf
    simpa only [ha, hb] using Fintype.card_le_of_injective f hf
  · intro f hf
    simpa only [ha, hb] using Fintype.card_le_of_surjective f hf
  · intro h f
    exact Finite.injective_iff_surjective_of_equiv (e.trans ((finCongr h).trans d.symm))
  · exact ⟨Fintype.equivFinOfCardEq (by rw [Fintype.card_sum, ha, hb])⟩
  · exact ⟨Fintype.equivFinOfCardEq (by rw [Fintype.card_prod, ha, hb])⟩

end JointFoundations.FND01.C03_01
