import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Values
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Valuation

namespace JointFoundations.FND03.Valued
universe u v w

theorem value_unit {K : Type u} [Field K] (A : ValuationSubring K) :
    ∀ x : Kˣ, value A x = ↑(finiteValue A x) := by
  intro x
  simp [value, x.ne_zero, finiteValue]

theorem value_eq_top_iff {K : Type u} [Field K] (A : ValuationSubring K) :
    ∀ x : K, value A x = ⊤ ↔ x = 0 := by
  intro x
  by_cases h : x = 0 <;> simp [value, h]

theorem zero_divides_iff {K : Type u} [Field K] (A : ValuationSubring K) :
    ∀ x : K, Divides A 0 x ↔ x = 0 := by
  intro x
  rw [divides_iff_value_le, value_zero, top_le_iff, value_eq_top_iff]

theorem value_le_iff {K : Type u} [Field K] (A : ValuationSubring K) :
    ∀ x y : K, value A x ≤ value A y ↔ A.valuation y ≤ A.valuation x := by
  exact fun x y => (divides_iff_value_le A x y).symm

theorem finiteValue_le_iff {K : Type u} [Field K] (A : ValuationSubring K) :
    ∀ x y : Kˣ, finiteValue A x ≤ finiteValue A y ↔ Divides A x y := by
  intro x y
  rfl

theorem value_mul {K : Type u} [Field K] (A : ValuationSubring K) :
    ∀ x y : K, value A (x*y) = value A x + value A y := by
  intro x y
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  let u := Units.mk0 x hx
  let v := Units.mk0 y hy
  change value A ((u*v : Kˣ) : K) = value A u + value A v
  rw [value_unit, value_unit, value_unit, finiteValue_mul, WithTop.coe_add]

theorem value_inv {K : Type u} [Field K] (A : ValuationSubring K) :
    ∀ x : K, value A x⁻¹ = -value A x := by
  intro x
  by_cases hx : x = 0
  · simp [hx]
  let u := Units.mk0 x hx
  change value A ((u⁻¹ : Kˣ) : K) = -value A u
  rw [value_unit, value_unit, ← WithTop.LinearOrderedAddCommGroup.coe_neg, WithTop.coe_eq_coe]
  change Units.map A.valuation.toMonoidHom u⁻¹ = (Units.map A.valuation.toMonoidHom u)⁻¹
  exact map_inv _ _

theorem value_div {K : Type u} [Field K] (A : ValuationSubring K) :
    ∀ x y : K, value A (x/y) = value A x - value A y := by
  intro x y
  rw [div_eq_mul_inv, value_mul, value_inv, sub_eq_add_neg]

theorem value_neg {K : Type u} [Field K] (A : ValuationSubring K) :
    ∀ x : K, value A (-x) = value A x := by
  intro x
  rw [le_antisymm_iff, value_le_iff, value_le_iff, A.valuation.map_neg]
  exact ⟨le_rfl, le_rfl⟩

theorem value_add_ge {K : Type u} [Field K] (A : ValuationSubring K) :
    ∀ x y : K, min (value A x) (value A y) ≤ value A (x+y) := by
  intro x y
  rw [min_le_iff, value_le_iff, value_le_iff, ← le_max_iff]
  exact A.valuation.map_add x y

theorem value_add_eq_min {K : Type u} [Field K] (A : ValuationSubring K) :
    ∀ x y : K, value A x ≠ value A y → value A (x+y) = min (value A x) (value A y) := by
  intro x y h
  have hn : A.valuation x ≠ A.valuation y := by
    intro e
    exact h (le_antisymm ((value_le_iff A x y).mpr e.ge) ((value_le_iff A y x).mpr e.le))
  apply le_antisymm _ (value_add_ge A x y)
  rw [le_min_iff, value_le_iff, value_le_iff, A.valuation.map_add_of_distinct_val hn]
  exact ⟨le_max_left _ _, le_max_right _ _⟩

theorem value_sub_eq_min {K : Type u} [Field K] (A : ValuationSubring K) :
    ∀ x y : K, value A x ≠ value A y → value A (x-y) = min (value A x) (value A y) := by
  intro x y h
  rw [sub_eq_add_neg, value_add_eq_min A x (-y) (by rwa [value_neg]), value_neg]

theorem divides_fractions {K : Type u} [Field K] (A : ValuationSubring K) :
    ∀ a b c d : K, b ≠ 0 → d ≠ 0 → (Divides A (a/b) (c/d) ↔ Divides A (a*d) (c*b)) := by
  intro a b c d hb hd
  rw [Divides, Divides, map_div₀, map_div₀, map_mul, map_mul]
  apply div_le_div_iff₀ <;> rw [zero_lt_iff] <;> simp [hd,hb]

theorem isUnit_iff_value_zero {K : Type u} [Field K] (A : ValuationSubring K) :
    ∀ x : A, IsUnit x ↔ value A x = 0 := by
  intro x
  rw [A.valuation_eq_one_iff, ← value_one A, le_antisymm_iff, le_antisymm_iff (a := value A x), value_le_iff, value_le_iff, map_one, and_comm]

theorem finiteValue_eq_iff {K : Type u} [Field K] (A : ValuationSubring K) :
    ∀ x y : Kˣ, finiteValue A x = finiteValue A y ↔ ∃ u : Aˣ, (u : K) = (x : K) / (y : K) := by
  intro x y
  have aux : finiteValue A x = finiteValue A y ↔ value A ((x : K) / (y : K)) = 0 := by
    rw [value_div, value_unit, value_unit, ← WithTop.LinearOrderedAddCommGroup.coe_sub, ← WithTop.coe_zero,
      WithTop.coe_eq_coe, sub_eq_zero]
  rw [aux]
  constructor
  · intro h
    let z : A := ⟨_, (mem_iff_value_nonneg A _).mpr h.ge⟩
    obtain ⟨u, hu⟩ := (isUnit_iff_value_zero A z).mpr h
    exact ⟨u, congrArg (fun t : A => (t : K)) hu⟩
  · rintro ⟨u, e⟩
    rw [← e]
    exact (isUnit_iff_value_zero A u).mp u.isUnit

theorem residue_integral {K : Type u} [Field K] (A : ValuationSubring K) :
    ∀ x : A, residue A x = IsLocalRing.residue A x := by
  intro x
  simp [residue, x.property]

theorem residue_nonintegral {K : Type u} [Field K] (A : ValuationSubring K) :
    ∀ x : K, x ∉ A → residue A x = 0 := by
  intro x hx
  simp [residue, hx]

theorem residue_surj {K : Type u} [Field K] (A : ValuationSubring K) :
    Function.Surjective (residue A) := by
  intro r
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective r
  exact ⟨x, residue_integral A x⟩

theorem residue_arithmetic {K : Type u} [Field K] (A : ValuationSubring K) :
    residue A 0 = 0 ∧ residue A 1 = 1 ∧ ∀ x y : A,
      residue A ((x : K) + y) = residue A x + residue A y ∧
      residue A ((x : K) * y) = residue A x * residue A y ∧
      residue A (-(x : K)) = -residue A x := by
  refine ⟨(residue_integral A 0).trans (map_zero _), (residue_integral A 1).trans (map_one _), ?_⟩
  intro x y
  change residue A ↑(x+y) = _ ∧ residue A ↑(x*y) = _ ∧ residue A ↑(-x) = _
  simp only [residue_integral, map_add, map_mul, map_neg, and_self]

theorem residue_eq_iff {K : Type u} [Field K] (A : ValuationSubring K) :
    ∀ x y : A, residue A x = residue A y ↔ 0 < value A ((x : K) - y) := by
  intro x y
  rw [residue_integral, residue_integral, ← sub_eq_zero, ← map_sub,
    IsLocalRing.residue_eq_zero_iff, mem_maximalIdeal_iff_value_pos]
  rfl

theorem residue_ne_zero_iff {K : Type u} [Field K] (A : ValuationSubring K) :
    ∀ x : K, residue A x ≠ 0 ↔ value A x = 0 := by
  intro x
  by_cases hx : x ∈ A
  · let z : A := ⟨x,hx⟩
    change residue A z ≠ 0 ↔ value A z = 0
    rw [residue_integral, IsLocalRing.residue_ne_zero_iff_isUnit, isUnit_iff_value_zero]
  rw [residue_nonintegral A x hx]
  exact iff_of_false (not_not.mpr rfl) (fun h => hx ((mem_iff_value_nonneg A x).mpr h.ge))

theorem embedding_iff_subrings {K : Type u} [Field K] {L : Type v} [Field L] {A : ValuationSubring K} {B : ValuationSubring L} {f : K →+* L} :
    IsValuedEmbedding A B f ↔ A.valuation.valuationSubring = (B.valuation.comap f).valuationSubring := by
  rw [← Valuation.isEquiv_iff_valuationSubring]
  exact ⟨fun h x y => h y x, fun h x y => h y x⟩

theorem embedding_id {K : Type u} [Field K] (A : ValuationSubring K) :
    IsValuedEmbedding A A (RingHom.id K) := by
  exact fun _ _ => Iff.rfl

theorem side_id {K : Type u} [Field K] (A : ValuationSubring K) :
    valueMap (A := A) (B := A) (f := RingHom.id K) (fun _ _ => Iff.rfl) = id ∧
    residueMap (A := A) (B := A) (f := RingHom.id K) (fun _ _ => Iff.rfl) = RingHom.id _ := by
  constructor
  · funext t
    obtain ⟨x,rfl⟩ := finiteValue_surjective A t
    exact valueMap_finiteValue (embedding_id A) x
  · apply RingHom.ext
    intro t
    obtain ⟨x,rfl⟩ := residue_surj A t
    exact residueMap_residue (embedding_id A) x

theorem side_embeddings {K : Type u} [Field K] {L : Type v} [Field L] {A : ValuationSubring K} {B : ValuationSubring L} {f : K →+* L} (h : IsValuedEmbedding A B f) :
    Function.Injective (valueMap h) ∧ Function.Injective (residueMap h) ∧
    valueMap h 0 = 0 ∧ (∀ x, valueMap h (-x) = -valueMap h x) ∧
    (∀ x y, valueMap h (x+y) = valueMap h x + valueMap h y) ∧
    (∀ x y, valueMap h x ≤ valueMap h y ↔ x ≤ y) ∧
    (∀ x, WithTop.map (valueMap h) (value A x) = value B (f x)) ∧
    (∀ x, residueMap h (residue A x) = residue B (f x)) := by
  have hz : valueMap h 0 = 0 := by
    simpa using (valueMap_add h 0 0).symm
  refine ⟨?_, (residueMap h).injective, hz, ?_, valueMap_add h, valueMap_le_iff h, ?_, residueMap_residue h⟩
  · intro x y e
    exact le_antisymm ((valueMap_le_iff h x y).mp e.le) ((valueMap_le_iff h y x).mp e.ge)
  · intro x
    apply eq_neg_of_add_eq_zero_left
    rw [← valueMap_add, neg_add_cancel, hz]
  · intro x
    by_cases hx : x = 0
    · simp [hx]
    let u := Units.mk0 x hx
    change WithTop.map (valueMap h) (value A u) = value B ↑(Units.map f.toMonoidHom u)
    rw [value_unit, value_unit, WithTop.map_coe, valueMap_finiteValue]

theorem embedding_comp {K : Type u} [Field K] {L : Type v} [Field L] {A : ValuationSubring K} {B : ValuationSubring L} {f : K →+* L} (h : IsValuedEmbedding A B f) {M : Type w} [Field M] {C : ValuationSubring M} {g : L →+* M} (k : IsValuedEmbedding B C g) :
    IsValuedEmbedding A C (g.comp f) := by
  exact fun x y => (h x y).trans (k _ _)

theorem side_comp {K : Type u} [Field K] {L : Type v} [Field L] {A : ValuationSubring K} {B : ValuationSubring L} {f : K →+* L} (h : IsValuedEmbedding A B f) {M : Type w} [Field M] {C : ValuationSubring M} {g : L →+* M} (k : IsValuedEmbedding B C g) :
    ∀ l : IsValuedEmbedding A C (g.comp f),
      valueMap l = valueMap k ∘ valueMap h ∧ residueMap l = (residueMap k).comp (residueMap h) := by
  intro l
  constructor
  · funext t
    obtain ⟨x,rfl⟩ := finiteValue_surjective A t
    rw [Function.comp_apply, valueMap_finiteValue, valueMap_finiteValue, valueMap_finiteValue]
    rfl
  · apply RingHom.ext
    intro t
    obtain ⟨x,rfl⟩ := residue_surj A t
    rw [RingHom.comp_apply, residueMap_residue, residueMap_residue, residueMap_residue]
    rfl

end JointFoundations.FND03.Valued
