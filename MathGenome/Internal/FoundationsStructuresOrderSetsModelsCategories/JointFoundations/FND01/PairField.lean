import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND01.PairField

namespace JointFoundations.FND01.PairField

abbrev carrier := @Pair
abbrev coords := @Pair.coords
abbrev i := @Pair.i
abbrev conj := @Pair.conj
abbrev field := @Pair.field
abbrev algebra := @PairSpecs.algebra

theorem operations : PairSpecs.operations := by
  intro F _
  refine ⟨rfl, rfl, rfl, fun z w => ⟨rfl, rfl, ?_⟩⟩
  change ((z * w).re, (z * w).im) = _
  simp [sub_eq_add_neg]

theorem embedding : PairSpecs.embedding := by
  intro F _
  exact ⟨QuadraticAlgebra.algebraMap_injective, fun a => rfl⟩

theorem i_sq (F : Type*) [Field F] : Pair.i F ^ 2 = -1 := by
  apply QuadraticAlgebra.ext <;> simp [Pair.i, sq]

theorem compose_coords {F : Type*} [Field F] (a b : F) :
    algebraMap F (Pair F) a + algebraMap F (Pair F) b * Pair.i F = ⟨a, b⟩ := by
  apply QuadraticAlgebra.ext <;> simp [Pair.i]

theorem decomposition : PairSpecs.decomposition := by
  intro F _ z
  refine ⟨(z.re, z.im), (compose_coords z.re z.im).symm, ?_⟩
  rintro ⟨a, b⟩ h
  rw [compose_coords] at h
  exact congrArg (Pair.coords F) h.symm

theorem conjugation : PairSpecs.conjugation := by
  intro F _
  refine ⟨fun z => star_involutive z, fun z => ?_⟩
  change ((star z).re, (star z).im) = _
  simp

theorem mul_conj (F : Type*) [Field F] (z : Pair F) :
    z * Pair.conj F z = algebraMap F (Pair F) (z.re ^ 2 + z.im ^ 2) := by
  change z * star z = _
  rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star]
  simp [QuadraticAlgebra.norm_def, sq]

theorem positive (F : Type*) [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (z : Pair F) (hz : z ≠ 0) : 0 < z.re ^ 2 + z.im ^ 2 := by
  by_cases h : z.re = 0
  · have hi : z.im ≠ 0 := fun e => hz (QuadraticAlgebra.ext h e)
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hi)
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)

theorem inverse : PairSpecs.inverse := by
  intro F _ _ _ z hz
  apply mul_left_cancel₀ hz
  rw [mul_inv_cancel₀ hz, ← mul_div_assoc, mul_conj, div_self]
  exact (map_ne_zero (algebraMap F (Pair F))).mpr (positive F z hz).ne'

theorem no_order : PairSpecs.no_order := by
  intro F _ o h
  have hn := sq_nonneg (Pair.i F)
  rw [i_sq] at hn
  exact (not_lt_of_ge hn) (neg_lt_zero.mpr one_pos)

end JointFoundations.FND01.PairField
