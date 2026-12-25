import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_C03_04
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_PositiveProduct
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_BernsteinCoeffs
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_C03_05
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic.Module

namespace JointGeometry.GEO13

open MvPolynomial ContinuousLinearMap
open scoped InnerProductSpace Topology

open private isPositive_mul_of_commute from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_PositiveProduct

private theorem positive_shift
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {T : H →L[ℝ] H} {r : ℝ} (hs : IsSelfAdjoint T) (hn : ‖T‖ ≤ r) :
    (r • (1 : H →L[ℝ] H) + T).IsPositive := by
  refine (ContinuousLinearMap.isPositive_iff' _).2 ⟨?_, ?_⟩
  · change star (r • (1 : H →L[ℝ] H) + T) = _
    rw [star_add, star_smul, star_trivial, star_one, hs.star_eq]
  · intro x
    have hTx : ‖T x‖ ≤ r * ‖x‖ :=
      (T.le_opNorm x).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg x))
    have hinner := (abs_real_inner_le_norm (T x) x).trans
      (mul_le_mul_of_nonneg_right hTx (norm_nonneg x))
    have hlower := neg_le_of_abs_le hinner
    simp only [add_apply, smul_apply, inner_add_left, real_inner_smul_left]
    change 0 ≤ r * ⟪x, x⟫_ℝ + ⟪T x, x⟫_ℝ
    rw [real_inner_self_eq_norm_mul_norm]
    linarith only [hlower, mul_assoc r ‖x‖ ‖x‖]

private theorem positive_tensor
    {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (F : MvPolynomial (Fin n) ℝ →ₐ[ℝ] (H →L[ℝ] H))
    (hX : ∀ i, (F (X i)).IsPositive) (hcompl : ∀ i, (F (1 - X i)).IsPositive)
    (h : MvPolynomial (Fin n) ℝ)
    (hh : ∀ y : Fin n → ℝ, (∀ i, y i ∈ Set.Icc 0 1) → 0 ≤ eval y h)
    (m : ℕ) : (F (JointGeometry.Bernstein.tensor m h)).IsPositive := by
  classical
  have mul_pos (p q : MvPolynomial (Fin n) ℝ) (hp : (F p).IsPositive)
      (hq : (F q).IsPositive) : (F (p * q)).IsPositive := by
    rw [map_mul]
    exact isPositive_mul_of_commute hp hq ((Commute.all p q).map F)
  have pow_pos (p : MvPolynomial (Fin n) ℝ) (hp : (F p).IsPositive) (d : ℕ) :
      (F (p ^ d)).IsPositive := by
    induction d with
    | zero => simp
    | succ d ih => rw [pow_succ]; exact mul_pos _ _ ih hp
  have prod_pos (p : Fin n → MvPolynomial (Fin n) ℝ)
      (hp : ∀ i, (F (p i)).IsPositive) (s : Finset (Fin n)) :
      (F (∏ i ∈ s, p i)).IsPositive := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => rw [Finset.prod_insert hi]; exact mul_pos _ _ (hp i) ih
  rw [JointGeometry.Bernstein.tensor, map_sum]
  apply isPositive_sum
  intro k _
  have hk (i : Fin n) : ((k i : ℕ) : ℝ) ≤ m := by
    exact_mod_cast Nat.le_of_lt_succ (k i).isLt
  have hcoeff := hh (fun i => ((k i : ℕ) : ℝ) / m) fun i =>
    ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      div_le_one_of_le₀ (hk i) (Nat.cast_nonneg _)⟩
  apply mul_pos
  · rw [C_eq_algebraMap, F.commutes, Algebra.algebraMap_eq_smul_one]
    exact isPositive_one.smul_of_nonneg hcoeff
  · apply prod_pos
    intro i
    have hchoose : (F (m.choose (k i) : MvPolynomial (Fin n) ℝ)).IsPositive := by
      rw [map_natCast]
      exact isPositive_natCast
    simpa only [bernsteinPolynomial, map_mul, map_pow, map_sub, map_one, map_natCast,
      Polynomial.aeval_X] using
      mul_pos _ _ (mul_pos _ _ hchoose (pow_pos _ (hX i) (k i)))
        (pow_pos _ (hcompl i) (m - k i))

/-- A normalized positive state under a ball certificate is positive on
polynomials nonnegative on the corresponding box. -/
theorem state_nonneg_on_box : Specs.JointGeometry.GEO13.state_nonneg_on_box := by
  intro n M hM B hB hball L hLone hL a ha
  obtain ⟨H, normed, innerSpace, complete, T, e, F, hFX, _, hT, _, hF⟩ :=
    separating_states_and_coordinate_operators.2 M hM hB hball L hLone hL
  let := normed
  let := innerSpace
  let := complete
  let r := Real.sqrt B
  have hr : 0 < r := Real.sqrt_pos.2 hB
  have h2r : 0 < 2 * r := mul_pos (by norm_num) hr
  let S : MvPolynomial (Fin n) ℝ →ₐ[ℝ] MvPolynomial (Fin n) ℝ :=
    aeval fun i => C (2 * r)⁻¹ * (C r + X i)
  let R : MvPolynomial (Fin n) ℝ →ₐ[ℝ] MvPolynomial (Fin n) ℝ :=
    aeval fun i => C (2 * r) * X i - C r
  let h := R a
  have hcancel : S.comp R = AlgHom.id ℝ _ := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, AlgHom.id_apply]
    change S (aeval (fun j : Fin n => C (2 * r) * X j - C r) (X i)) = X i
    rw [aeval_X, map_sub S, map_mul S]
    simp only [S, aeval_C, aeval_X, ← C_eq_algebraMap]
    have hC : C (2 * r) * C (2 * r)⁻¹ = (1 : MvPolynomial (Fin n) ℝ) := by
      calc
        _ = C ((2 * r) * (2 * r)⁻¹) := (map_mul C _ _).symm
        _ = 1 := by rw [mul_inv_cancel₀ h2r.ne', map_one]
    calc
      _ = (C (2 * r) * C (2 * r)⁻¹) * (C r + X i) - C r :=
        congrArg (fun p => p - C r) (mul_assoc _ _ _).symm
      _ = X i := by rw [hC, one_mul, add_sub_cancel_left]
  have hSh : S h = a := DFunLike.congr_fun hcancel a
  have hh (y : Fin n → ℝ) (hy : ∀ i, y i ∈ Set.Icc 0 1) : 0 ≤ eval y h := by
    change 0 ≤ aeval y (R a)
    rw [show R a = aeval (fun i => C (2 * r) * X i - C r) a from rfl, comp_aeval_apply]
    change 0 ≤ eval _ a
    apply ha
    intro i
    simp only [map_sub, map_mul, aeval_C, aeval_X, Algebra.algebraMap_self_apply]
    exact ⟨by nlinarith [mul_nonneg h2r.le (hy i).1],
      by nlinarith [mul_le_mul_of_nonneg_left (hy i).2 h2r.le]⟩
  have hscaled (i : Fin n) : F (S (X i)) = (2 * r)⁻¹ • (r • (1 : H →L[ℝ] H) + T i) := by
    simp only [S, aeval_X, map_mul, map_add, hFX]
    rw [C_eq_algebraMap, F.commutes, F.commutes]
    simp only [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  have hp (i : Fin n) : ((F.comp S) (X i)).IsPositive := by
    change (F (S (X i))).IsPositive
    rw [hscaled]
    exact (positive_shift (hT i).1 (hT i).2).smul_of_nonneg (inv_nonneg.mpr h2r.le)
  have hq (i : Fin n) : ((F.comp S) (1 - X i)).IsPositive := by
    rw [map_sub, map_one, AlgHom.comp_apply, hscaled]
    have heq : 1 - (2 * r)⁻¹ • (r • (1 : H →L[ℝ] H) + T i) =
        (2 * r)⁻¹ • (r • (1 : H →L[ℝ] H) + -T i) := by
      rw [smul_add, smul_add, smul_neg, ← sub_sub, smul_smul]
      have hscalar : (2 * r)⁻¹ * r = (1 / 2 : ℝ) := by field_simp
      rw [hscalar]
      module
    rw [heq]
    exact (positive_shift (hT i).1.neg (by simpa only [norm_neg] using (hT i).2)).smul_of_nonneg
      (inv_nonneg.mpr h2r.le)
  have hm (m : ℕ) : 0 ≤ (L.comp S.toLinearMap) (JointGeometry.Bernstein.tensor m h) := by
    change 0 ≤ L (S (JointGeometry.Bernstein.tensor m h))
    rw [hF]
    exact (positive_tensor (F.comp S) hp hq h hh m).inner_nonneg_left e
  have hlim := JointGeometry.Bernstein.linearLimit h (L.comp S.toLinearMap)
  have hpos := ge_of_tendsto' hlim hm
  change 0 ≤ L (S h) at hpos
  rwa [hSh] at hpos

end JointGeometry.GEO13
