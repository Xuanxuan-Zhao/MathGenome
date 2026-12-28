import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND01.CutData
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND01.ArchDensity
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND01.CutPositive

universe u

namespace JointFoundations.FND01.CutPositive

variable {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

theorem lowerCut_mul_nonneg (h : NaturalsUnbounded F) {x y : F}
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    lowerCut (x * y) = cutMulNonneg (lowerCut x) (lowerCut y) := by
  ext q
  change (q : F) < x * y ↔ q < 0 ∨
    ∃ a : ℚ, (a : F) < x ∧ ∃ b : ℚ, (b : F) < y ∧ 0 < a ∧ 0 < b ∧ q < a * b
  constructor
  · intro hq
    rcases lt_or_ge q 0 with hn | hp
    · exact Or.inl hn
    right
    have hq0 : 0 ≤ (q : F) := by exact_mod_cast hp
    have hy' : 0 < y := hy.lt_of_ne (by
      intro he
      rw [← he, mul_zero] at hq
      exact hq0.not_gt hq)
    obtain ⟨a, ha, hax⟩ := ArchDensity.rationalDensity h ((div_lt_iff₀ hy').mpr hq)
    have ha0 : 0 < (a : F) := (div_nonneg hq0 hy).trans_lt ha
    obtain ⟨b, hb, hby⟩ := ArchDensity.rationalDensity h
      ((div_lt_iff₀' ha0).mpr ((div_lt_iff₀ hy').mp ha))
    have hb0 : 0 < (b : F) := (div_nonneg hq0 ha0.le).trans_lt hb
    refine ⟨a, hax, b, hby, ?_, ?_, ?_⟩
    · exact_mod_cast ha0
    · exact_mod_cast hb0
    · exact_mod_cast (div_lt_iff₀' ha0).mp hb
  · rintro (hn | ⟨a, hax, b, hby, ha, hb, hab⟩)
    · have hn' : (q : F) < 0 := by exact_mod_cast hn
      exact hn'.trans_le (mul_nonneg hx hy)
    · have ha' : 0 < (a : F) := by exact_mod_cast ha
      have hb' : 0 < (b : F) := by exact_mod_cast hb
      have hab' : (q : F) < (a : F) * (b : F) := by exact_mod_cast hab
      exact hab'.trans ((mul_lt_mul_of_pos_left hby ha').trans
        (mul_lt_mul_of_pos_right hax (hb'.trans hby)))

theorem lowerCut_one_div_pos (h : NaturalsUnbounded F) {x : F} (hx : 0 < x) :
    lowerCut (1 / x) = cutInvPos (lowerCut x) := by
  ext q
  change (q : F) < 1 / x ↔ ∃ r : ℚ, ¬ (r : F) < x ∧ 0 < r ∧ q < 1 / r
  constructor
  · intro hq
    suffices ∃ r : ℚ, x < (r : F) ∧ (q : F) < 1 / (r : F) by
      obtain ⟨r, hr, hqr⟩ := this
      exact ⟨r, hr.not_gt, by exact_mod_cast hx.trans hr, by exact_mod_cast hqr⟩
    rcases lt_or_ge 0 (q : F) with hp | hn
    · obtain ⟨r, hr, hqr⟩ := ArchDensity.rationalDensity h ((lt_one_div hp hx).mp hq)
      exact ⟨r, hr, (lt_one_div hp (hx.trans hr)).mpr hqr⟩
    · obtain ⟨r, hr, _⟩ := ArchDensity.rationalDensity h (lt_add_one x)
      exact ⟨r, hr, hn.trans_lt (one_div_pos.mpr (hx.trans hr))⟩
  · rintro ⟨r, hr, _, hqr⟩
    have hqr' : (q : F) < 1 / (r : F) := by exact_mod_cast hqr
    exact hqr'.trans_le (one_div_le_one_div_of_le hx (le_of_not_gt hr))

end JointFoundations.FND01.CutPositive
