import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.D04_02
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.D04_03
import Mathlib.Data.Finset.Lattice.Fold

namespace JointFoundations.FND03.Sorted
open Filter
universe i
variable {I : Type i} (U : Ultrafilter I)

private theorem rep_diagonal_nat (n : ℕ) :
    ∀ᶠ j in U.toFilter, rep U.toFilter (diagonal U n) j = n :=
  rep_class U.toFilter (D := fun _ => ℕ) (fun _ => n)

theorem mem_standardTail (n : ℕ) (x : Star U ℕ) :
    x ∈ standardTail U n ↔ ∀ᶠ j in U.toFilter, n ≤ rep U.toFilter x j := by
  change (∀ᶠ j in U.toFilter, rep U.toFilter (diagonal U n) j ≤ rep U.toFilter x j) ↔ _
  constructor
  · intro h
    exact ((rep_diagonal_nat U n).and h).mono fun _ e => e.1 ▸ e.2
  · intro h
    exact ((rep_diagonal_nat U n).and h).mono fun _ e => le_trans e.1.le e.2

theorem internal_standardTail (n : ℕ) : Internal U (standardTail U n) :=
  internal_coords U (fun j => Set.Ici (rep U.toFilter (diagonal U n) j))

private theorem diagonal_mem_tail (n : ℕ) : diagonal U n ∈ standardTail U n :=
  Eventually.of_forall fun _ => le_rfl

theorem overflow (hU : CountablyIncomplete U) (A : Set (Star U ℕ)) (hA : Internal U A)
    (hmeet : ∀ n, (A ∩ standardTail U n).Nonempty) : ∃ x ∈ A, InfiniteHyperNat U x := by
  have hi (n : ℕ) : Internal U (A ∩ standardTail U n) :=
    ((internalBoolean U).2.2 A hA).2 _ (internal_standardTail U n) |>.1
  have hf (t : Finset ℕ) : ∃ x, ∀ n ∈ t, x ∈ A ∩ standardTail U n := by
    obtain ⟨x, hx, ht⟩ := hmeet (t.sup id)
    refine ⟨x, fun n hn => ⟨hx, (mem_standardTail U n x).mpr ?_⟩⟩
    have hle : n ≤ t.sup id := Finset.le_sup (f := id) hn
    exact ((mem_standardTail U _ x).mp ht).mono fun _ h => le_trans hle h
  obtain ⟨x, hx⟩ := countableSaturation U hU _ hi hf
  have hall := Set.mem_iInter.mp hx
  exact ⟨x, (hall 0).1, fun n => (mem_standardTail U (n+1) x).mp (hall (n+1)).2⟩

theorem exists_infiniteHyperNat (hU : CountablyIncomplete U) :
    ∃ x, InfiniteHyperNat U x := by
  obtain ⟨x, _, hx⟩ := overflow U hU Set.univ (internalBoolean U).2.1
    (fun n => ⟨_, Set.mem_univ _, diagonal_mem_tail U n⟩)
  exact ⟨x, hx⟩

theorem underflow (hU : CountablyIncomplete U) (A : Set (Star U ℕ)) (hA : Internal U A)
    (hall : ∀ x, InfiniteHyperNat U x → x ∈ A) : ∃ n, standardTail U n ⊆ A := by
  by_contra h
  have hm (n : ℕ) : (Aᶜ ∩ standardTail U n).Nonempty := by
    obtain ⟨x, hx, ha⟩ := Set.not_subset.mp (not_exists.mp h n)
    exact ⟨x, ha, hx⟩
  obtain ⟨x, hx, hi⟩ := overflow U hU _ ((internalBoolean U).2.2 A hA).1 hm
  exact hx (hall x hi)

theorem standardCopy_external (hU : CountablyIncomplete U) :
    ¬ Internal U (Set.range (diagonal U (S := ℕ))) := by
  intro ha
  obtain ⟨_, ⟨n, rfl⟩, hi⟩ := overflow U hU _ ha
    (fun n => ⟨_, ⟨n, rfl⟩, diagonal_mem_tail U n⟩)
  obtain ⟨_, he, hl⟩ := ((rep_diagonal_nat U n).and (hi n)).exists
  exact (ne_of_lt hl) he.symm

theorem infiniteInitialSegment (hU : CountablyIncomplete U) (A : Set (Star U ℕ))
    (hA : Internal U A) (hstd : ∀ n, diagonal U n ∈ A) :
    ∃ x, InfiniteHyperNat U x ∧ ∀ y, hyperNatLE U y x → y ∈ A := by
  obtain ⟨B, rfl⟩ := hA
  -- At each coordinate, retain the endpoints of segments contained in B.
  let C : I → Set ℕ := fun j => {k | ∀ m ≤ k, m ∈ rep U.toFilter B j}
  have hm (m : ℕ) : ∀ᶠ j in U.toFilter, m ∈ rep U.toFilter B j := by
    have h : ∀ᶠ j in U.toFilter, rep U.toFilter (diagonal U m) j ∈ rep U.toFilter B j :=
      hstd m
    exact ((rep_diagonal_nat U m).and h).mono fun _ e => e.1 ▸ e.2
  have hit (n : ℕ) :
      ({x : Star U ℕ | ∀ᶠ j in U.toFilter, rep U.toFilter x j ∈ C j} ∩
        standardTail U n).Nonempty := by
    refine ⟨diagonal U n, ?_, diagonal_mem_tail U n⟩
    have hseg : ∀ᶠ j in U.toFilter, ∀ m ∈ Finset.range (n+1), m ∈ rep U.toFilter B j :=
      (eventually_all_finset _).mpr fun m _ => hm m
    exact ((rep_diagonal_nat U n).and hseg).mono fun _ e m h =>
      e.2 m (Finset.mem_range.mpr (Nat.lt_succ_of_le (le_trans h e.1.le)))
  obtain ⟨x, hx, hi⟩ := overflow U hU _ (internal_coords U C) hit
  refine ⟨x, hi, fun y hle => ?_⟩
  change ∀ᶠ j in U.toFilter, rep U.toFilter x j ∈ C j at hx
  exact (hx.and hle).mono fun _ h => h.1 _ h.2

end JointFoundations.FND03.Sorted
