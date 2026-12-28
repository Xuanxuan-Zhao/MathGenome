import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND01.OrderedField
import Mathlib.Algebra.Order.Archimedean.Basic

universe u

namespace JointFoundations.FND01.ArchDensity

variable {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

theorem rationalDensity (h : NaturalsUnbounded F) {x y : F} (hxy : x < y) :
    ∃ q : ℚ, x < (q : F) ∧ (q : F) < y := by
  let : Archimedean F := archimedean_iff_nat_lt.mpr h
  exact exists_rat_btwn hxy

theorem eventualReciprocals (h : NaturalsUnbounded F) (ε : F) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 0 < 1 / (n : F) ∧ 1 / (n : F) < ε := by
  obtain ⟨N, hN⟩ := h (1 / ε)
  refine ⟨N, fun n hn => ?_⟩
  have ht : 1 / ε < (n : F) := hN.trans_le (Nat.cast_le.mpr hn)
  have hnpos : 0 < (n : F) := (one_div_pos.mpr hε).trans ht
  exact ⟨one_div_pos.mpr hnpos, (one_div_lt hnpos hε).mpr ht⟩

end JointFoundations.FND01.ArchDensity
