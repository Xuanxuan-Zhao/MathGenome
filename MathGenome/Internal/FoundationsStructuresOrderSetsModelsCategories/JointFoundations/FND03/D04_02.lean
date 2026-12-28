import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.D04_01
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.D04_02
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Data.Nat.Find

namespace JointFoundations.FND03.Sorted
open Filter
universe i w k

theorem countableSaturation {I : Type i} (U : Ultrafilter I)
    (hU : CountablyIncomplete U) {S : Type w} [Nonempty S] {κ : Type k} [Countable κ]
    (A : κ → Set (Star U S)) (hA : ∀ a, Internal U (A a))
    (hf : ∀ t : Finset κ, ∃ x, ∀ a ∈ t, x ∈ A a) : (⋂ a, A a).Nonempty := by
  classical
  obtain ⟨E, hdec, hlarge, hempty⟩ := hU
  obtain ⟨f, hinj⟩ := Countable.exists_injective_nat κ
  choose B hB using hA
  let C : κ → I → Set S := fun a => rep U.toFilter (B a)
  let P := fun (j : I) (n : ℕ) => ∃ s : S, ∀ a, f a < n → s ∈ C a j
  have feasible (n : ℕ) : ∀ᶠ j in U.toFilter, P j n := by
    let t := ((Finset.range n).finite_toSet.preimage hinj.injOn).toFinset
    have ht (a : κ) : a ∈ t ↔ f a < n := by simp [t]
    obtain ⟨x, hx⟩ := hf t
    have hall : ∀ᶠ j in U.toFilter, ∀ a ∈ t, rep U.toFilter x j ∈ C a j := by
      apply (eventually_all_finset t).mpr
      intro a ha
      have hb := hx a ha
      rw [← hB a] at hb
      exact hb
    exact hall.mono fun j hj => ⟨rep U.toFilter x j, fun a ha => hj a ((ht a).mpr ha)⟩
  -- Stop just before the first failed request, counting from zero.
  have stop (j : I) : ∃ n, ¬ (j ∈ E n ∧ P j (n+1)) := by
    by_contra! h
    have hj : j ∈ ⋂ n, E n := Set.mem_iInter.mpr fun n => (h n).1
    rw [hempty] at hj
    exact hj
  let m := fun j => Nat.find (stop j)
  have pm (j : I) : P j (m j) := by
    cases hm : m j with
    | zero => exact ⟨Classical.arbitrary S, fun a ha => False.elim (Nat.not_lt_zero _ ha)⟩
    | succ n =>
      have hn : n < Nat.find (stop j) := by change n < m j; rw [hm]; exact Nat.lt_succ_self n
      exact (not_not.mp (Nat.find_min (stop j) hn)).2
  unfold P at pm
  choose x hx using pm
  refine ⟨starClass U x, Set.mem_iInter.mpr fun a => ?_⟩
  rw [← hB a, ← starClass_rep U (B a)]
  apply (mem_represented I U S x (C a)).mpr
  have he : ∀ᶠ j in U.toFilter, j ∈ E (f a) := hlarge _
  apply (he.and (feasible (f a + 1))).mono
  intro j hj
  apply hx j a
  by_contra! h
  obtain ⟨s, hs⟩ := hj.2
  exact Nat.find_spec (stop j) ⟨hdec h hj.1,
    s, fun b hb => hs b (lt_of_lt_of_le hb (Nat.succ_le_succ h))⟩

theorem natCountablyIncomplete (U : Ultrafilter ℕ) (h : ∀ n, U ≠ pure n) :
    CountablyIncomplete U := by
  have hu : U.toFilter ≤ atTop :=
    (U.le_cofinite_or_eq_pure.resolve_right (not_exists.mpr h)).trans_eq Nat.cofinite_eq_atTop
  refine ⟨Set.Ici, fun _ _ hab => Set.Ici_subset_Ici.mpr hab, fun n => hu (Ici_mem_atTop n), ?_⟩
  apply Set.eq_empty_of_forall_notMem
  intro j hj
  exact Nat.not_succ_le_self j (Set.mem_iInter.mp hj (j+1))

theorem natCountableSaturation (U : Ultrafilter ℕ) (h : ∀ n, U ≠ pure n)
    {S : Type w} [Nonempty S] {κ : Type k} [Countable κ]
    (A : κ → Set (Star U S)) (hA : ∀ a, Internal U (A a))
    (hf : ∀ t : Finset κ, ∃ x, ∀ a ∈ t, x ∈ A a) : (⋂ a, A a).Nonempty :=
  countableSaturation U (natCountablyIncomplete U h) A hA hf

end JointFoundations.FND03.Sorted
