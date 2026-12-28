import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND01.FieldRoots
import Mathlib.Tactic.Linarith

namespace JointFoundations.FND01.FieldRoots

noncomputable abbrev fieldSqrt := @JointFoundations.FND01.fieldSqrt

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

theorem existsUnique_root (hc : HasSuprema F) (x : F) (hx : 0 ≤ x) :
    ∃! y : F, 0 ≤ y ∧ y ^ 2 = x := by
  let S : Set F := {t | 0 ≤ t ∧ t ^ 2 ≤ x}
  have hz : (0 : F) ∈ S := ⟨le_rfl, by simpa using hx⟩
  have hb : BddAbove S := by
    refine ⟨x + 1, ?_⟩
    intro t ht
    by_contra! h
    have ht1 : 1 < t := by linarith
    linarith [ht.2, mul_pos (sub_pos.mpr ht1) (show 0 < t by linarith)]
  obtain ⟨s, hs⟩ := hc S ⟨0, hz⟩ hb
  have hs0 : 0 ≤ s := hs.1 hz
  have he : s ^ 2 = x := by
    rcases lt_trichotomy (s ^ 2) x with h | h | h
    · have hd : 0 < 2 * s + 1 := by linarith
      obtain ⟨d, hd0, hd'⟩ := exists_between
        (lt_min (show (0 : F) < 1 from zero_lt_one) (div_pos (sub_pos.mpr h) hd))
      have hsmall := (lt_div_iff₀ hd).mp (lt_min_iff.mp hd').2
      have hd1 := (lt_min_iff.mp hd').1
      have hm : s + d ∈ S := by
        refine ⟨add_nonneg hs0 hd0.le, ?_⟩
        linarith [mul_lt_mul_of_pos_left hd1 hd0]
      exact False.elim ((not_lt_of_ge (hs.1 hm)) (lt_add_of_pos_right s hd0))
    · exact h
    · have hp : 0 < s := hs0.lt_of_ne (by intro e; rw [← e] at h; linarith)
      have hd : 0 < 2 * s := by linarith
      obtain ⟨d, hd0, hd'⟩ := exists_between (lt_min hp (div_pos (sub_pos.mpr h) hd))
      have hsmall := (lt_div_iff₀ hd).mp (lt_min_iff.mp hd').2
      have hsq : x ≤ (s - d) ^ 2 := by linarith [sq_nonneg d]
      have hub : s - d ∈ upperBounds S := by
        intro t ht
        exact (sq_le_sq₀ ht.1 (sub_nonneg.mpr (lt_min_iff.mp hd').1.le)).mp (ht.2.trans hsq)
      exact False.elim ((not_lt_of_ge (hs.2 hub)) (sub_lt_self s hd0))
  refine ⟨s, ⟨hs0, he⟩, ?_⟩
  intro y hy
  exact le_antisymm ((sq_le_sq₀ hy.1 hs0).mp (hy.2.trans he.symm).le)
    ((sq_le_sq₀ hs0 hy.1).mp (he.trans hy.2.symm).le)

theorem fieldSqrt_spec (hc : HasSuprema F) (x : F) (hx : 0 ≤ x) :
    0 ≤ fieldSqrt x ∧ fieldSqrt x ^ 2 = x := by
  have h := (existsUnique_root hc x hx).exists
  unfold fieldSqrt JointFoundations.FND01.fieldSqrt
  rw [dite_eq_left h]
  exact h.choose_spec

theorem fieldSqrt_zero (hc : HasSuprema F) : fieldSqrt (0 : F) = 0 :=
  (existsUnique_root hc 0 le_rfl).unique (fieldSqrt_spec hc 0 le_rfl) ⟨le_rfl, by simp⟩

end JointFoundations.FND01.FieldRoots
