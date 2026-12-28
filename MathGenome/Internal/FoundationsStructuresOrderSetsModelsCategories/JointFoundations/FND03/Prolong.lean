import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Values
import Mathlib.RingTheory.Valuation.LocalSubring

namespace JointFoundations.FND03.Valued

universe u v

/-- Any valuation extends along an arbitrary embedding of fields. -/
theorem exists_extension {K : Type u} [Field K] {E : Type v} [Field E]
    (A : ValuationSubring K) (f : K →+* E) :
    ∃ B : ValuationSubring E, Extends A B f := by
  obtain ⟨B, h, hlocal⟩ := IsLocalRing.exists_factor_valuationRing (f.comp A.subtype)
  refine ⟨B, embedding_iff_subrings.mpr ?_⟩
  rw [A.valuationSubring_valuation]
  ext x
  rw [Valuation.mem_valuationSubring_iff]
  change x ∈ A ↔ B.valuation (f x) ≤ 1
  rw [B.valuation_le_one_iff]
  refine ⟨fun hx => h ⟨x, hx⟩, fun hx => ?_⟩
  by_contra hn
  have hx0 : x ≠ 0 := fun e => hn (e.symm ▸ A.zero_mem)
  -- The inverse becomes a unit in B, so locality reflects its unit status to A.
  let a : A := ⟨x⁻¹, (A.mem_or_inv_mem x).resolve_left hn⟩
  have ha : IsUnit a := by
    apply hlocal.map_nonunit
    refine isUnit_iff_exists_inv.mpr ⟨⟨f x, hx⟩, Subtype.ext ?_⟩
    change f (x⁻¹) * f x = 1
    rw [← map_mul, inv_mul_cancel₀ hx0, map_one]
  obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.mp ha
  have he : x⁻¹ * (y : K) = 1 := congrArg A.subtype hy
  have ey : (y : K) = x := by simpa [inv_mul_eq_iff_eq_mul₀ hx0] using he
  exact hn (ey ▸ y.property)

end JointFoundations.FND03.Valued
