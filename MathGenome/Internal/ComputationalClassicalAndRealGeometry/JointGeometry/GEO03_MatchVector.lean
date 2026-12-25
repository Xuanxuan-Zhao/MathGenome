import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv
import Mathlib.Algebra.CharP.Invertible
import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace JointGeometry.GEO03

variable {E : Type*} [AddCommGroup E] [Module ℚ E]

local notation "B" => QuadraticMap.associated

private theorem diag (Q : QuadraticForm ℚ E) (x : E) : B Q x x = Q x :=
  QuadraticMap.associated_eq_self_apply ℚ Q x

private theorem pairing_comm (Q : QuadraticForm ℚ E) (x y : E) : B Q x y = B Q y x :=
  QuadraticMap.associated_isSymm ℚ Q x y

/-- Reflection along a vector of nonzero quadratic value, with the source's
normalization of the pairing and the reflecting coefficient. -/
theorem exists_reflection (Q : QuadraticForm ℚ E) (w : E) (hw : Q w ≠ 0) :
    ∃ s : Q.IsometryEquiv Q, ∀ x : E, s x = x - (2 * B Q x w / Q w) • w := by
  let r : E →ₗ[ℚ] E := LinearMap.id - ((2 / Q w) • (B Q).flip w).smulRight w
  have hr (x : E) : r x = x - (2 * B Q x w / Q w) • w := by
    simp only [r, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smulRight_apply,
      LinearMap.smul_apply, LinearMap.flip_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div]
  have hpair (x : E) : B Q (r x) w = -B Q x w := by
    rw [hr, LinearMap.map_sub₂, LinearMap.map_smul₂, diag, smul_eq_mul,
      div_mul_cancel₀ _ hw]
    ring
  have hinv : Function.Involutive r := by
    intro x
    rw [hr (r x), hpair, hr x, mul_neg, neg_div, neg_smul, sub_neg_eq_add,
      sub_add_cancel]
  have hpres (x : E) : Q (r x) = Q x := by
    calc
      Q (r x) = B Q (r x) (r x) := (diag Q _).symm
      _ = B Q (r x) x - (2 * B Q x w / Q w) * B Q (r x) w := by
        rw [hr x, map_sub, map_smul, smul_eq_mul]
      _ = Q x := by
        rw [hpair, pairing_comm Q (r x) x, hr x, map_sub, map_smul, smul_eq_mul, diag]
        ring
  exact ⟨{ __ := LinearEquiv.ofInvolutive r hinv, map_app' := hpres }, hr⟩

private theorem quadratic_add (Q : QuadraticForm ℚ E) (u v : E) :
    Q (u + v) = Q u + Q v + 2 * B Q u v := by
  rw [← diag Q (u + v)]
  simp only [map_add, LinearMap.add_apply, diag, pairing_comm Q v u]
  ring

private theorem quadratic_sub (Q : QuadraticForm ℚ E) (u v : E) :
    Q (u - v) = Q u + Q v - 2 * B Q u v := by
  rw [← diag Q (u - v)]
  simp only [map_sub, LinearMap.sub_apply, diag, pairing_comm Q v u]
  ring

/-- Vectors of equal nonzero quadratic value are matched by a rational
isometry, using the difference reflection or two reflections in the sum case. -/
theorem exists_isometry_apply (Q : QuadraticForm ℚ E) (u v : E)
    (huv : Q u = Q v) (hu : Q u ≠ 0) :
    ∃ s : Q.IsometryEquiv Q, s u = v := by
  by_cases hdiff : Q (u - v) = 0
  · have hsum : Q (u + v) ≠ 0 := by
      have h : Q (u + v) = 4 * Q u := by
        linarith only [quadratic_add Q u v, quadratic_sub Q u v, hdiff, huv]
      exact h ▸ mul_ne_zero (by norm_num) hu
    have hv : Q v ≠ 0 := huv ▸ hu
    obtain ⟨s, hs⟩ := exists_reflection Q (u + v) hsum
    obtain ⟨t, ht⟩ := exists_reflection Q v hv
    have hs_u : s u = -v := by
      have h : 2 * B Q u (u + v) = Q (u + v) := by
        rw [map_add, diag, quadratic_add, ← huv]
        ring
      rw [hs, h, div_self hsum, one_smul, sub_add_eq_sub_sub, sub_self, zero_sub]
    have ht_neg_v : t (-v) = v := by
      rw [ht, LinearMap.map_neg₂, diag]
      have h : 2 * -Q v / Q v = -2 := by field_simp
      rw [h]
      module
    exact ⟨s.trans t, show t (s u) = v by rw [hs_u, ht_neg_v]⟩
  · obtain ⟨s, hs⟩ := exists_reflection Q (u - v) hdiff
    have h : 2 * B Q u (u - v) = Q (u - v) := by
      rw [map_sub, diag, quadratic_sub, ← huv]
      ring
    exact ⟨s, by rw [hs, h, div_self hdiff, one_smul, sub_sub_cancel]⟩

end JointGeometry.GEO03
