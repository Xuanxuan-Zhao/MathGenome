import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.WayRules
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.C01_01
import Mathlib.Data.Set.Finite.Range

universe u v

namespace JointFoundations.FND07

variable {P : Type u} [PartialOrder P]

theorem wayBelow_union_dir_join (hP : IsContinuousDcpo P) (x : P) :
    let T := {t : P | ∃ y ∈ wayBelowSet x, t ∈ wayBelowSet y}
    Dir T ∧ IsJoin T x := by
  intro T
  obtain ⟨dx, sx⟩ := hP.2 x
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · obtain ⟨y, hy⟩ := dx.1
    obtain ⟨t, ht⟩ := (hP.2 y).1.1
    exact ⟨t, y, hy, ht⟩
  · rintro t ⟨y, hy, ht⟩ s ⟨z, hz, hs⟩
    obtain ⟨w, hw, hyw, hzw⟩ := dx.2 y hy z hz
    obtain ⟨b, hb, htb, hsb⟩ := (hP.2 w).1.2 t
      (wayBelow_mono hP.1 le_rfl ht hyw) s (wayBelow_mono hP.1 le_rfl hs hzw)
    exact ⟨b, ⟨w, hw, hb⟩, htb, hsb⟩
  · rintro t ⟨y, hy, ht⟩
    exact le_trans ((hP.2 y).2.1 ht) (sx.1 hy)
  · intro b hb
    apply sx.2
    intro y hy
    exact (hP.2 y).2.2 fun _ ht => hb ⟨y, hy, ht⟩

theorem wayBelow_interpolate (hP : IsContinuousDcpo P) {a x : P}
    (ha : WayBelow a x) : ∃ y, WayBelow a y ∧ WayBelow y x := by
  obtain ⟨hd, hj⟩ := wayBelow_union_dir_join hP x
  obtain ⟨t, ⟨y, hy, ht⟩, hat⟩ := ha _ hd x hj le_rfl
  exact ⟨y, wayBelow_mono hP.1 hat ht le_rfl, hy⟩

theorem basisBelow_interpolate_finite {B : Set P} (hB : IsDcpoBasis B)
    {x : P} {ι : Type v} [Finite ι] (a : ι → P) (ha : ∀ i, WayBelow (a i) x) :
    ∃ b ∈ basisBelow B x, ∀ i, WayBelow (a i) b := by
  obtain ⟨hd, hj⟩ := hB.2 x
  have hex (i : ι) : ∃ b ∈ basisBelow B x, WayBelow (a i) b := by
    obtain ⟨y, hay, hy⟩ := wayBelow_interpolate hB.1 (ha i)
    obtain ⟨b, hb, hyb⟩ := hy _ hd x hj le_rfl
    exact ⟨b, hb, wayBelow_mono hB.1.1 le_rfl hay hyb⟩
  let f (i : ι) := (hex i).choose
  have sub : Set.range f ⊆ basisBelow B x := by
    rintro _ ⟨i, rfl⟩
    exact (hex i).choose_spec.1
  obtain ⟨b, hb, hub⟩ := dir_iff_finite_bounds.mp hd _ sub (Set.finite_range f)
  exact ⟨b, hb, fun i => wayBelow_mono hB.1.1 le_rfl (hex i).choose_spec.2
    (hub (f i) (Set.mem_range_self i))⟩

end JointFoundations.FND07
