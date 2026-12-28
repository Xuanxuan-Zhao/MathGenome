import Mathlib.ModelTheory.Skolem
import Mathlib.ModelTheory.Satisfiability

open FirstOrder FirstOrder.Language Cardinal
universe u v w z

namespace JointFoundations.FND03

theorem downwardExact {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M]
    (A : Set M) (κ : Cardinal.{z}) (hω : ℵ₀ ≤ κ)
    (hL : lift.{z} L.card ≤ lift.{max u v} κ) (hA : lift.{z} #A ≤ lift.{w} κ)
    (hM : lift.{w} κ ≤ lift.{z} #M) :
    ∃ S : L.ElementarySubstructure M, A ⊆ S ∧ lift.{z} #S = lift.{w} κ :=
  L.exists_elementarySubstructure_card_eq A κ hω hA hL hM

theorem downwardBound {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M]
    (A : Set M) :
    ∃ S : L.ElementarySubstructure M, A ⊆ S ∧
      lift.{max u v} #S ≤ max (max (lift.{w} L.card) (lift.{max u v} #A)) ℵ₀ := by
  let κ := max (max (lift.{w} L.card) (lift.{max u v} #A)) ℵ₀
  rcases le_total (lift.{max u v} #M) κ with h | h
  · refine ⟨⊤, fun x _ => ElementarySubstructure.mem_top x, ?_⟩
    exact (lift_le.mpr (mk_subtype_le _)).trans h
  · have hL : lift.{w} L.card ≤ κ := (le_max_left _ _).trans (le_max_left _ _)
    have hA : lift.{max u v} #A ≤ κ := (le_max_right _ _).trans (le_max_left _ _)
    obtain ⟨S, hS, e⟩ := downwardExact (L := L) A κ (le_max_right _ _)
      (by rw [lift_umax.{max u v,w}, lift_id'.{max u v,w}]; exact hL)
      (by rw [lift_umax.{w,max u v}, lift_id'.{w,max u v}]; exact hA)
      (by rw [lift_umax.{w,max u v}, lift_id'.{w,max u v}]; exact h)
    rw [lift_umax.{w,max u v}, lift_id'.{w,max u v}] at e
    exact ⟨S, hS, e.le⟩

theorem upwardExact {L : Language.{u,v}} {M : Type w} [L.Structure M] [Infinite M]
    (κ : Cardinal.{z}) (hL : lift.{z} L.card ≤ lift.{max u v} κ)
    (hM : lift.{z} #M ≤ lift.{w} κ) :
    ∃ N : CategoryTheory.Bundled.{z} L.Structure, Nonempty (M ↪ₑ[L] N) ∧ #N = κ :=
  L.exists_elementaryEmbedding_card_eq_of_ge M κ hL hM

theorem modelExact {L : Language.{u,v}} (T : L.Theory)
    (h : ∃ M : Theory.ModelType.{u,v,w} T, Infinite M)
    (κ : Cardinal.{z}) (hω : ℵ₀ ≤ κ) (hL : lift.{z} L.card ≤ lift.{max u v} κ) :
    ∃ N : Theory.ModelType.{u,v,z} T, #N = κ := by
  obtain ⟨M, hM⟩ := h
  obtain ⟨N, e, rfl⟩ := L.exists_elementarilyEquivalent_card_eq M κ hω hL
  have : Nonempty N := e.nonempty
  exact ⟨e.theory_model.bundled, rfl⟩

end JointFoundations.FND03
