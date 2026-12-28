import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND01.CutData
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND01.ArchDensity
import Mathlib.Data.Rat.Cast.Order

universe u

namespace JointFoundations.FND01.CutSum

variable {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

theorem lowerCut_add (h : NaturalsUnbounded F) (x y : F) :
    lowerCut (x + y) = cutAdd (lowerCut x) (lowerCut y) := by
  ext q
  constructor
  · intro hq
    have hgap : (q : F) - y < x := sub_lt_iff_lt_add.mpr hq
    obtain ⟨a, ha, hax⟩ := ArchDensity.rationalDensity h hgap
    refine ⟨a, hax, q - a, ?_, (add_sub_cancel _ _).symm⟩
    change ((q - a : ℚ) : F) < y
    rw [Rat.cast_sub]
    exact sub_lt_comm.mp ha
  · rintro ⟨a, ha, b, hb, rfl⟩
    change ((a + b : ℚ) : F) < x + y
    rw [Rat.cast_add]
    exact add_lt_add ha hb

theorem lowerCut_neg (h : NaturalsUnbounded F) (x : F) :
    lowerCut (-x) = cutNeg (lowerCut x) := by
  ext q
  constructor
  · intro hq
    have hgap : x < -(q : F) := by
      change (q : F) < -x at hq
      simpa only [neg_neg] using neg_lt_neg hq
    obtain ⟨r, hr, hrq⟩ := ArchDensity.rationalDensity h hgap
    refine ⟨r, not_lt.mpr hr.le, ?_⟩
    apply (Rat.cast_lt (K := F)).mp
    rw [Rat.cast_neg]
    simpa only [neg_neg] using neg_lt_neg hrq
  · rintro ⟨r, hr, hq⟩
    have hxr : x ≤ (r : F) := le_of_not_gt hr
    have ht : (q : F) < ((-r : ℚ) : F) := Rat.cast_lt.mpr hq
    rw [Rat.cast_neg] at ht
    exact ht.trans_le (neg_le_neg hxr)

end JointFoundations.FND01.CutSum
