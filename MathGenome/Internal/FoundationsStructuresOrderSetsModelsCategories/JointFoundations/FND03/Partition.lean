import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Partition
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.EndHomogeneous
import Mathlib.SetTheory.Cardinal.Pigeonhole
import Mathlib.Data.Finset.Max

open Cardinal Order
universe u
namespace JointFoundations.FND03

theorem partition : PartitionSpec.{u} := by
  classical
  intro κ hκ r hr C hC
  obtain _ | n := r
  · exact (Nat.lt_irrefl _ hr).elim
  clear hr
  induction n with
  | zero =>
    intro X f
    have hX : #X = succ κ := mk_ord_toType _
    let g : X → C := fun x => f ⟨{x}, Finset.card_singleton x⟩
    obtain ⟨c, hc⟩ := infinite_pigeonhole g
      (by rw [hX]; exact hκ.trans (le_succ _))
      (by rw [hX, (isRegular_succ hκ).cof_ord]; exact hC.trans_lt (lt_succ _))
    refine ⟨g ⁻¹' {c}, c, hc.trans hX, ?_⟩
    intro s hs h
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hs
    exact h x (Finset.mem_singleton_self x)
  | succ n ih =>
    have hbeth : finiteBeth κ (n + 2 - 1) = 2 ^ finiteBeth κ n :=
      Function.iterate_succ_apply' _ _ _
    rw [hbeth]
    intro X f
    let I := points (finiteBeth κ n)
    obtain ⟨b, a, ha, hb, hend⟩ := endHomogeneous κ hκ (n + 2) (by omega) C hC f
    have added (t : Finset I) (ht : t.card = n + 1) :
        (insert b (t.image a)).card = n + 2 := by
      have hn : b ∉ t.image a := by
        intro h
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h
        exact (hb j).ne hj
      rw [Finset.card_insert_of_notMem hn, Finset.card_image_of_injective _ ha.injective, ht]
    let g : {t : Finset I // t.card = n + 1} → C :=
      fun t => f ⟨insert b (t.val.image a), added _ t.property⟩
    obtain ⟨H, c, hH, hmono⟩ := ih g
    refine ⟨a '' H, c, (mk_image_eq ha.injective).trans hH, ?_⟩
    intro s hs hsub
    have hne := Finset.card_pos.mp (show 0 < s.card by omega)
    let m := s.max' hne
    have hm : m ∈ s := s.max'_mem hne
    obtain ⟨i, _, hi⟩ := hsub m hm
    have sub : (s.erase m : Set X) ⊆ a '' H := fun x hx => hsub x (Finset.mem_of_mem_erase hx)
    obtain ⟨t, ht, he⟩ := Finset.subset_set_image_iff.mp sub
    have hcard : (s.erase m).card = n + 1 := by
      rw [Finset.card_erase_of_mem hm, hs, Nat.add_sub_cancel]
    have htcard : t.card = n + 1 := by
      rw [← Finset.card_image_of_injective t ha.injective, he, hcard]
    have prior (x) (hx : x ∈ s.erase m) : ∃ j < i, a j = x := by
      obtain ⟨j, _, hj⟩ := sub hx
      refine ⟨j, ha.lt_iff_lt.mp ?_, hj⟩
      rw [hj, hi]
      exact s.lt_max'_of_mem_erase_max' hne hx
    obtain ⟨ca, cb, eq⟩ := hend i (s.erase m) hcard prior
    have hleft : insert (a i) (s.erase m) = s := by rw [hi, Finset.insert_erase hm]
    calc
      f ⟨s, hs⟩ = f ⟨insert (a i) (s.erase m), ca⟩ :=
        congrArg f (Subtype.ext hleft.symm)
      _ = f ⟨insert b (s.erase m), cb⟩ := eq
      _ = g ⟨t, htcard⟩ := congrArg f (Subtype.ext (congrArg (insert b) he.symm))
      _ = c := hmono t htcard (fun _ hx => ht hx)

end JointFoundations.FND03
