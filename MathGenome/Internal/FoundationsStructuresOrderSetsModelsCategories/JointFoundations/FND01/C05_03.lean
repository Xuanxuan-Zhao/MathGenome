import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND01.C05_03
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND01.IntegerPairs
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.PositiveFractions

open JointFoundations.FND07.PositiveFractions
open JointFoundations.FND01.IntegerPairs

namespace JointFoundations.FND01.C05_03

universe u

theorem frac_eq_iff : ∀ a b c d, frac a b = frac c d ↔ a * d.val = b.val * c := by
  intro a b c d
  rw [mul_comm b.val c]
  exact Quotient.eq

theorem rational_model :
  ∃ e : Q ≃ ℚ,
    letI : Field Q := e.field
    letI : LinearOrder Q := LinearOrder.lift' e e.injective
    let i : Z →+* Q := (Int.castRingHom Q).comp ringEquivInt.toRingHom
    IsStrictOrderedRing Q ∧
    (∀ a b, e (frac a b) = (a : ℚ) / b.val) ∧
    (∀ a b c d, frac a b + frac c d =
      frac (a * d.val + b.val * c) ⟨b.val * d.val, mul_pos b.property d.property⟩) ∧
    (∀ a b c d, frac a b * frac c d =
      frac (a * c) ⟨b.val * d.val, mul_pos b.property d.property⟩) ∧
    (∀ a b c d, frac a b < frac c d ↔ a * d.val < b.val * c) ∧
    frac 0 ⟨1, one_pos⟩ = 0 ∧ frac 1 ⟨1, one_pos⟩ = 1 ∧
    (∀ a b, -frac a b = frac (-a) b) ∧
    (∀ a b (h : 0 < a), (frac a b)⁻¹ = frac b.val ⟨a, h⟩) ∧
    (∀ a b (h : a < 0), (frac a b)⁻¹ = frac (-b.val) ⟨-a, neg_pos.mpr h⟩) ∧
    (∀ n, j n = pair n 0) ∧ StrictMono j ∧
    (∀ z, i z = frac (ringEquivInt z) ⟨1, one_pos⟩) ∧ StrictMono i ∧
    ∀ (F : Type u) [Field F] [LinearOrder F] [IsStrictOrderedRing F],
      ∃ f : Q →+* F, StrictMono f ∧
        (∀ a b, f (frac a b) = (a : F) / b.val) ∧
        (∀ g : Q →+* F, g = f)
    := by
  have representation : ∃ e : Q ≃ ℚ, ∀ p : Pair ℤ, e (frac p.1 p.2) = evalPair ℚ p :=
    quotient_equiv ℤ ℚ
  obtain ⟨e, he⟩ := representation
  let : Field Q := e.field
  let : LinearOrder Q := LinearOrder.lift' e e.injective
  let E : Q ≃+* ℚ := e.ringEquiv
  have ev (a : ℤ) (b : {z : ℤ // 0 < z}) : E (frac a b) = (a : ℚ) / b.val :=
    he (a, b)
  have ord : IsStrictOrderedRing Q :=
    Function.Injective.isStrictOrderedRing E (map_zero _) (map_one _)
      (map_add _) (map_mul _) .rfl .rfl
  refine ⟨e, ord, ev, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, j_pair, j_strictMono, ?_, ?_, ?_⟩
  · intro a b c d
    apply E.injective
    rw [map_add, ev, ev, ev, mul_comm b.val c]
    exact eval_add ℤ ℚ (fun _ _ => mul_pos) (a, b) (c, d)
  · intro a b c d
    apply E.injective
    rw [map_mul, ev, ev, ev]
    exact eval_mul ℤ ℚ (fun _ _ => mul_pos) (a, b) (c, d)
  · intro a b c d
    change E (frac a b) < E (frac c d) ↔ _
    rw [ev, ev, div_lt_div_iff₀ (Int.cast_pos.mpr b.property) (Int.cast_pos.mpr d.property)]
    norm_cast
    rw [mul_comm c b.val]
  · apply E.injective
    simp [ev]
  · apply E.injective
    simp [ev]
  · intro a b
    apply E.injective
    rw [map_neg, ev, ev]
    exact eval_neg ℤ ℚ (a, b)
  · intro a b h
    apply E.injective
    rw [map_inv₀, ev, ev]
    exact eval_inv_pos ℤ ℚ (a, b) h
  · intro a b h
    apply E.injective
    rw [map_inv₀, ev, ev]
    exact eval_inv_neg ℤ ℚ (a, b) h
  · intro z
    apply E.injective
    change E (ringEquivInt z : Q) = _
    rw [map_intCast, ev]
    simp
  · intro x y h
    change E (ringEquivInt x : Q) < E (ringEquivInt y : Q)
    rw [map_intCast, map_intCast, Int.cast_lt]
    exact h
  · intro F _ _ _
    refine ⟨(Rat.castHom F).comp E.toRingHom, ?_, ?_, ?_⟩
    · intro x y h
      exact Rat.cast_strictMono (K := F) (show E x < E y from h)
    · intro a b
      change (↑(E (frac a b)) : F) = _
      rw [ev, Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast]
    · intro g
      have hg : g.comp E.symm.toRingHom = Rat.castHom F := Subsingleton.elim _ _
      ext x
      change g x = Rat.castHom F (E x)
      rw [← hg]
      exact congrArg g (E.symm_apply_apply x).symm

end JointFoundations.FND01.C05_03
