import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Ramsey
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Choose

namespace JointFoundations.FND03
universe u v w

private theorem thinTotal {α : Type u} {β : Type v} [Finite β]
    (r : ℕ) (c : Finset α → β) (S : Set α) (hS : S.Infinite) :
    ∃ H ⊆ S, H.Infinite ∧ ∃ b, ∀ s : Finset α, s.card = r → ↑s ⊆ H → c s = b := by
  classical
  induction r generalizing S c with
  | zero =>
    refine ⟨S, Set.Subset.rfl, hS, c ∅, fun s hs _ => ?_⟩
    rw [Finset.card_eq_zero.mp hs]
  | succ r ih =>
    let D := {U : Set α // U.Infinite}
    have step (U : D) : ∃ (x : α) (V : D) (b : β),
        x ∈ U.val ∧ V.val ⊆ U.val \ {x} ∧
        ∀ t : Finset α, t.card = r → ↑t ⊆ V.val → c (insert x t) = b := by
      obtain ⟨x, hx⟩ := U.property.nonempty
      obtain ⟨V, hV, hi, b, hb⟩ := ih (fun t => c (insert x t)) _
        (U.property.sdiff (Set.finite_singleton x))
      exact ⟨x, ⟨V, hi⟩, b, hx, hV, hb⟩
    choose x next color h using step
    let U : ℕ → D := Nat.rec ⟨S, hS⟩ (fun _ V => next V)
    let a (n : ℕ) := x (U n)
    have nested : Antitone (fun n => (U n).val) :=
      antitone_nat_of_succ_le fun n _ hy => ((h (U n)).2.1 hy).1
    have later {n m : ℕ} (hnm : n < m) : a m ∈ (U (n+1)).val :=
      nested hnm (h (U m)).1
    have ne {n m : ℕ} (hnm : n < m) : a m ≠ a n :=
      ((h (U n)).2.1 (later hnm)).2
    have inj : Function.Injective a := by
      intro n m he
      exact le_antisymm (le_of_not_gt fun hm => ne hm he)
        (le_of_not_gt fun hn => ne hn he.symm)
    obtain ⟨b, hb⟩ := Finite.exists_infinite_fiber (fun n => color (U n))
    let I := {n : ℕ | color (U n) = b}
    have hi : I.Infinite := Set.infinite_coe_iff.mp hb
    refine ⟨a '' I, ?_, hi.image inj.injOn, b, ?_⟩
    · rintro _ ⟨n, _, rfl⟩
      exact nested (Nat.zero_le n) (h (U n)).1
    intro s hs hsub
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (hs.symm ▸ Nat.succ_pos r : 0 < s.card)
    obtain ⟨k, hk, rfl⟩ := hsub hy
    have ex : ∃ n, n ∈ I ∧ a n ∈ s := ⟨k, hk, hy⟩
    let n := Nat.find ex
    obtain ⟨hn, ha⟩ := Nat.find_spec ex
    have tail : ↑(s.erase (a n)) ⊆ (U (n+1)).val := by
      intro z hz
      obtain ⟨hne, hz'⟩ := Finset.mem_erase.mp hz
      obtain ⟨m, hm, rfl⟩ := hsub hz'
      exact later (lt_of_le_of_ne (Nat.find_min' ex ⟨hm, hz'⟩)
        (fun he => hne (congrArg a he.symm)))
    have eq := (h (U n)).2.2 (s.erase (a n))
      (by rw [Finset.card_erase_of_mem ha, hs, Nat.add_sub_cancel]) tail
    rw [Finset.insert_erase ha] at eq
    exact eq.trans hn

private theorem thin {α : Type u} {β : Type v} [Finite β]
    (r : ℕ) (c : ∀ s : Finset α, s.card = r → β) (S : Set α) (hS : S.Infinite) :
    ∃ H ⊆ S, H.Countable ∧ H.Infinite ∧
      ∃ b : β, ∀ (s : Finset α) (hs : s.card = r), ↑s ⊆ H → c s hs = b := by
  obtain ⟨t, _, ht⟩ := hS.exists_subset_card_eq r
  let C (s : Finset α) := if hs : s.card = r then c s hs else c t ht
  obtain ⟨V, hV, hi, b, hb⟩ := thinTotal r C S hS
  obtain ⟨H, hH, hc, hinf⟩ := hi.exists_subset_countable_infinite
  refine ⟨H, hH.trans hV, hc, hinf, b, fun s hs h => ?_⟩
  simpa only [C, dite_eq_left hs] using hb s hs (h.trans hH)

theorem infiniteRamsey {α : Type u} [Infinite α] {β : Type v} [Finite β]
    (r : ℕ) (_ : 0 < r) (c : ∀ s : Finset α, s.card = r → β) :
    ∃ H : Set α, H.Countable ∧ H.Infinite ∧
      ∃ b : β, ∀ (s : Finset α) (hs : s.card = r), ↑s ⊆ H → c s hs = b := by
  obtain ⟨H, _, h⟩ := thin r c _ Set.infinite_univ
  exact ⟨H, h⟩

theorem simultaneousRamsey {α : Type u} [Infinite α] {ι : Type w} [Finite ι]
    {β : ι → Type v} [∀ i, Finite (β i)]
    (r : ι → ℕ) (_ : ∀ i, 0 < r i)
    (c : ∀ i, ∀ s : Finset α, s.card = r i → β i) :
    ∃ H : Set α, H.Countable ∧ H.Infinite ∧
      ∀ i, ∃ b : β i, ∀ (s : Finset α) (hs : s.card = r i), ↑s ⊆ H → c i s hs = b := by
  classical
  let := Fintype.ofFinite ι
  have aux (F : Finset ι) : ∃ H : Set α, H.Countable ∧ H.Infinite ∧
      ∀ i ∈ F, ∃ b : β i, ∀ (s : Finset α) (hs : s.card = r i), ↑s ⊆ H → c i s hs = b := by
    induction F using Finset.induction_on with
    | empty =>
      obtain ⟨H, _, hc, hi⟩ := (Set.infinite_univ (α := α)).exists_subset_countable_infinite
      exact ⟨H, hc, hi, by simp⟩
    | @insert i F _ ih =>
      obtain ⟨S, _, hS, hF⟩ := ih
      obtain ⟨H, hH, hc, hi, h⟩ := thin (r i) (c i) S hS
      refine ⟨H, hc, hi, fun j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact h
      obtain ⟨b, hb⟩ := hF j hj
      exact ⟨b, fun s hs hsub => hb s hs (hsub.trans hH)⟩
  obtain ⟨H, hc, hi, h⟩ := aux Finset.univ
  exact ⟨H, hc, hi, fun i => h i (Finset.mem_univ i)⟩

end JointFoundations.FND03
