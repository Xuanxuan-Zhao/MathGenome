import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.C05_05
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.NormalizedEmbedding
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.HolderSup

namespace JointFoundations.FND07.C05_05

open HolderSup
open JointFoundations.FND01.C05_04

universe u

theorem holder {G : Type u} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    [Nontrivial G] (h : ∀ x y : G, 0 < x → 0 < y → ∃ n : ℤ, 1 ≤ n ∧ y ≤ n • x)
    (a : G) (ha : 0 < a) :
    ∃ r : G →+o ℝ, Function.Injective r ∧ (∀ x y, r x ≤ r y ↔ x ≤ y) ∧ r a = 1 ∧
      (∀ x, IsLUB (cut a x) (r x) ∧ r x = sSup (cut a x)) ∧
      ∀ s : G →+o ℝ, Function.Injective s → (∀ x y, s x ≤ s y ↔ x ≤ y) → s a = 1 → s = r := by
  obtain ⟨r, hi, hr, hu⟩ := exists_normalized_embedding h a ha
  have mono : StrictMono r := fun x y hxy => lt_of_not_ge fun hle => hxy.not_ge ((hr y x).mp hle)
  refine ⟨r, hi, hr, hu, fun x => (supremum r.toAddMonoidHom mono hu x).2.2, ?_⟩
  intro s _ hs hsa
  have sm : StrictMono s := fun x y hxy => lt_of_not_ge fun hle => hxy.not_ge ((hs y x).mp hle)
  exact DFunLike.ext s r fun x => DFunLike.congr_fun
    (HolderSup.unique s.toAddMonoidHom r.toAddMonoidHom sm hsa mono hu) x

theorem subgroup_archimedean (H : AddSubgroup ℝ) (x y : H) (hx : 0 < x) (hy : 0 < y) :
    ∃ n : ℤ, 1 ≤ n ∧ y ≤ n • x := by
  have hx' : 0 < (x : ℝ) := hx
  have hy' : 0 < (y : ℝ) := hy
  obtain ⟨n, hn⟩ := naturalsUnbounded realHasSuprema ((y : ℝ) / (x : ℝ))
  have hp : 0 < n := Nat.cast_pos.mp ((div_pos hy' hx').trans hn)
  refine ⟨n, Int.ofNat_le.mpr hp, ?_⟩
  rw [natCast_zsmul]
  change (y : ℝ) ≤ ((n • x : H) : ℝ)
  rw [AddSubgroup.coe_nsmul, nsmul_eq_mul]
  exact ((div_lt_iff₀ hx').mp hn).le

theorem zero_group {G : Type u} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    [Subsingleton G] :
    ∃! r : G →+o ℝ, Function.Injective r ∧ (∀ x y, r x ≤ r y ↔ x ≤ y) := by
  refine ⟨0, ⟨fun _ _ _ => Subsingleton.elim _ _, ?_⟩, ?_⟩
  · intro x y
    rw [Subsingleton.elim x y]
    simp
  · intro s _
    apply DFunLike.ext
    intro x
    rw [Subsingleton.elim x 0, map_zero, map_zero]

end JointFoundations.FND07.C05_05
