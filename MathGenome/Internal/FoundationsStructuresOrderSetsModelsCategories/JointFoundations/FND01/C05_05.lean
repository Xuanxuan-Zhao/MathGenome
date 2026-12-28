import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND01.C05_05
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND01.PairField
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND01.FieldRoots
import Mathlib.Tactic.Ring

namespace JointFoundations.FND01.C05_05

noncomputable abbrev modulus := @Pair.modulus

theorem algebraic : C05_05Specs.algebraic :=
  ⟨PairField.operations, PairField.embedding, PairField.i_sq, PairField.decomposition,
    PairField.conjugation, PairField.mul_conj, PairField.no_order⟩

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

theorem modulus_spec (hc : HasSuprema F) (z : Pair F) :
    0 ≤ modulus z ∧ modulus z ^ 2 = z.re ^ 2 + z.im ^ 2 :=
  FieldRoots.fieldSqrt_spec hc _ (add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem modulus_mul (hc : HasSuprema F) (z w : Pair F) :
    modulus (z * w) = modulus z * modulus w := by
  apply (FieldRoots.existsUnique_root hc _ (add_nonneg (sq_nonneg _) (sq_nonneg _))).unique
    (modulus_spec hc (z * w))
  refine ⟨mul_nonneg (modulus_spec hc z).1 (modulus_spec hc w).1, ?_⟩
  rw [mul_pow, (modulus_spec hc z).2, (modulus_spec hc w).2]
  apply (PairField.embedding F).1
  rw [map_mul, ← PairField.mul_conj, ← PairField.mul_conj, ← PairField.mul_conj, map_mul]
  ring

theorem modulus_add_le (hc : HasSuprema F) (z w : Pair F) :
    modulus (z + w) ≤ modulus z + modulus w := by
  have bound (v : Pair F) : |v.re| ≤ modulus v := by
    apply (sq_le_sq₀ (abs_nonneg _) (modulus_spec hc v).1).mp
    rw [sq_abs, (modulus_spec hc v).2]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hconj : modulus (Pair.conj F w) = modulus w := by
    change fieldSqrt ((star w).re ^ 2 + (star w).im ^ 2) = fieldSqrt (w.re ^ 2 + w.im ^ 2)
    simp
  have cross := (le_abs_self _).trans (bound (z * Pair.conj F w))
  rw [modulus_mul hc, hconj] at cross
  apply (sq_le_sq₀ (modulus_spec hc _).1
    (add_nonneg (modulus_spec hc z).1 (modulus_spec hc w).1)).mp
  calc
    _ = modulus z ^ 2 + modulus w ^ 2 + 2 * (z * Pair.conj F w).re := by
      rw [(modulus_spec hc _).2, (modulus_spec hc z).2, (modulus_spec hc w).2]
      change _ = _ + 2 * (z * star w).re
      simp
      ring
    _ ≤ modulus z ^ 2 + modulus w ^ 2 + 2 * (modulus z * modulus w) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left cross zero_le_two)
    _ = _ := by ring

theorem laws : C05_05Specs.laws := by
  intro F _ _ _ hc z w
  exact ⟨modulus_spec hc z, modulus_mul hc z w, modulus_add_le hc z w⟩

theorem realModel : C05_05Specs.realModel := by
  let e : Pair ℝ ≃ₐ[ℝ] ℂ := {
    toFun := fun z => ⟨z.re, z.im⟩
    invFun := fun z => ⟨z.re, z.im⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_mul' := by
      intro z w
      have h := ((PairField.operations ℝ).2.2.2 z w).2.2
      exact Complex.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
    commutes' := fun _ => rfl }
  refine ⟨e, fun z => ⟨rfl, rfl, ?_, ?_⟩⟩
  · have h := (PairField.conjugation ℝ).2 z
    exact Complex.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  · have hc : HasSuprema ℝ := fun S hn hb => ⟨sSup S, isLUB_csSup hn hb⟩
    apply (FieldRoots.existsUnique_root hc _ (add_nonneg (sq_nonneg _) (sq_nonneg _))).unique
      (modulus_spec hc z)
    refine ⟨norm_nonneg _, ?_⟩
    rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
    rfl

end JointFoundations.FND01.C05_05
