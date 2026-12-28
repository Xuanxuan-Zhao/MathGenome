import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.Sobriety
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.D02_01
import Mathlib.Order.Zorn

open TopologicalSpace
universe u

namespace JointFoundations.FND07

theorem scottFilterPoint {X : Type u} [TopologicalSpace X]
    (zorn : ∀ S : Set (Opens X),
      (∀ c ⊆ S, IsChain (· ≤ ·) c → ∃ W ∈ S, ∀ U ∈ c, U ≤ W) →
      ∃ W, Maximal (· ∈ S) W)
    (hs : IsSober X)
    (F : Set (Opens X)) (ht : ⊤ ∈ F) (hu : IsUpperSet F)
    (hi : ∀ U ∈ F, ∀ W ∈ F, U ⊓ W ∈ F) (_hp : ⊥ ∉ F)
    (hsc : ∀ D : Set (Opens X), D.Nonempty → DirectedOn (· ≤ ·) D →
      sSup D ∈ F → ∃ U ∈ D, U ∈ F)
    (V : Opens X) (hv : V ∉ F) : ∃ x : X, x ∉ V ∧ ∀ U ∈ F, x ∈ U := by
  let S : Set (Opens X) := {W | V ≤ W ∧ W ∉ F}
  have bounds : ∀ c ⊆ S, IsChain (· ≤ ·) c → ∃ W ∈ S, ∀ U ∈ c, U ≤ W := by
    intro c hc hchain
    rcases c.eq_empty_or_nonempty with rfl | hne
    · exact ⟨V, ⟨le_rfl, hv⟩, fun _ h => False.elim h⟩
    obtain ⟨U, hU⟩ := hne
    refine ⟨sSup c, ⟨(hc hU).1.trans (le_sSup hU), ?_⟩, fun _ h => le_sSup h⟩
    intro h
    obtain ⟨A, ha, haf⟩ := hsc c ⟨U, hU⟩ hchain.directedOn h
    exact (hc ha).2 haf
  obtain ⟨W, hw⟩ := zorn S bounds
  have hvw : V ≤ W := hw.1.1
  have hwf : W ∉ F := hw.1.2
  let C := (W : Set X)ᶜ
  have meets (U : Opens X) (hf : U ∈ F) : (C ∩ (U : Set X)).Nonempty := by
    by_contra hn
    apply hwf
    apply hu (a := U) _ hf
    intro x hx
    by_contra h
    exact hn ⟨x, h, hx⟩
  have enlarge (U : Opens X) (h : (C ∩ (U : Set X)).Nonempty) : W ⊔ U ∈ F := by
    obtain ⟨x, hx, hxu⟩ := h
    by_contra hn
    have hle : W ⊔ U ≤ W := hw.2 ⟨hvw.trans le_sup_left, hn⟩ le_sup_left
    exact hx (hle (Opens.mem_sup.mpr (.inr hxu)))
  have hirr : IsIrreducibleClosed C := by
    refine ⟨W.isOpen.isClosed_compl, (meets ⊤ ht).mono Set.inter_subset_left, ?_⟩
    intro A B ha hb hca hcb
    have h := hi _ (enlarge ⟨A, ha⟩ hca) _ (enlarge ⟨B, hb⟩ hcb)
    rw [← sup_inf_left] at h
    obtain ⟨x, hx, hxab⟩ := meets _ h
    exact ⟨x, hx, (Opens.mem_sup.mp hxab).resolve_left hx⟩
  obtain ⟨x, he, _⟩ := hs C hirr
  have hx : x ∈ C := he ▸ (subset_closure (Set.mem_singleton x) : x ∈ closure {x})
  refine ⟨x, fun h => hx (hvw h), ?_⟩
  intro U hf
  obtain ⟨y, hy, hyu⟩ := meets U hf
  rw [← he] at hy
  obtain ⟨z, hz, hzx⟩ := mem_closure_iff.mp hy U U.isOpen hyu
  exact (Set.mem_singleton_iff.mp hzx) ▸ hz

end JointFoundations.FND07
