import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.LensUnit
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Result3_2
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SCharacter
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

noncomputable section
namespace IndexGeometry.TOP08.LensUnit
open KTheoryFoundations
open scoped MonoidAlgebra
universe u

def regularMatrix : Matrix (Fin 5) (Fin 5) ℤ :=
  !![-2, 1, 3, 1, -2;
     -2,-2, 1, 3, 1;
      1,-2,-2, 1, 3;
      3, 1,-2,-2, 1;
      1, 3, 1,-2,-2]

private theorem row {R : Type*} [CommRing R] (x : R) (hx : x^5 = 1) (i : Fin 5) :
    x ^ i.val * polynomial x = ∑ j : Fin 5, regularMatrix i j • x ^ j.val := by
  fin_cases i <;> norm_num [Fin.sum_univ_succ, regularMatrix, polynomial, zsmul_eq_mul]
  · ring
  · linear_combination -2 * hx
  · linear_combination (1-2*x) * hx
  · linear_combination (3+x-2*x^2) * hx
  · linear_combination (1+3*x+x^2-2*x^3) * hx

private theorem inverse {R : Type*} [CommRing R] (x : R) (hx : x^5 = 1) :
    polynomial x * (1+x-2*x^2+3*x^3-2*x^4) = 1 := by
  unfold polynomial
  linear_combination (3+x-8*x^2+4*x^3) * hx

private theorem primitive : IsPrimitiveRoot zeta 5 := by
  simpa [zeta] using Complex.isPrimitiveRoot_exp 5 (by decide)

private theorem geom (z : ℂ) (h : z ^ 5 = 1) (hn : z ≠ 1) :
    1+z+z^2+z^3+z^4 = 0 := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr hn)
  linear_combination h

private theorem value (i : ℕ) (hi : 0 < i) (hi' : i < 5) :
    polynomial (zeta ^ i) = (1+zeta^i)^4 := by
  have h : (zeta ^ i)^5 = 1 := by rw [← pow_mul, mul_comm, pow_mul, primitive.pow_eq_one, one_pow]
  have hn : zeta ^ i ≠ 1 := fun e =>
    hi.ne' (primitive.pow_inj hi' (show 0 < 5 by decide) (e.trans (pow_zero _).symm))
  rw [polynomial, geom _ h hn, mul_zero, sub_zero]

private theorem product : (∏ i : Fin 5, polynomial (zeta ^ i.val)) = 1 := by
  have hn : zeta ≠ 1 := by
    simpa using (show zeta ^ 1 ≠ zeta ^ 0 from fun e =>
      (by decide : (1 : ℕ) ≠ 0) (primitive.pow_inj (by decide) (by decide) e))
  have h : (1+zeta)*(1+zeta^2)*(1+zeta^3)*(1+zeta^4) = 1 := by
    linear_combination (zeta^6+zeta^3+zeta) * geom zeta primitive.pow_eq_one hn
  have h0 : polynomial (zeta ^ 0) = 1 := by norm_num [polynomial]
  simp only [Fin.prod_univ_succ, Fin.val_zero, Fin.val_succ, Finset.univ_eq_empty,
    Finset.prod_empty, mul_one]
  rw [h0, value 1 (by decide) (by decide), value 2 (by decide) (by decide),
    value 3 (by decide) (by decide), value 4 (by decide) (by decide)]
  simpa only [pow_one, mul_pow, one_pow, mul_assoc, one_mul] using congrArg (fun z : ℂ => z ^ (4 : ℕ)) h

theorem regularMatrix_det : regularMatrix.det = 1 := by
  let v : Fin 5 → ℂ := fun i => zeta ^ i.val
  let V := (Matrix.vandermonde v).transpose
  have hv : V.det ≠ 0 := by
    rw [show V = _ from rfl, Matrix.det_transpose, Matrix.det_vandermonde_ne_zero_iff]
    exact fun i j h => Fin.ext (primitive.pow_inj i.isLt j.isLt h)
  have he : regularMatrix.map (fun a => (a : ℂ)) * V =
      V * Matrix.diagonal (fun j => polynomial (v j)) := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.mul_apply]
    have hj : v j ^ 5 = 1 := by
      unfold v
      rw [← pow_mul, mul_comm, pow_mul, primitive.pow_eq_one, one_pow]
    simpa only [V, Matrix.transpose_apply, Matrix.vandermonde_apply, Matrix.map_apply,
      zsmul_eq_mul] using (row (v j) hj i).symm
  have hd := congrArg Matrix.det he
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, show (∏ i, polynomial (v i)) = 1
    from product, mul_one, ← Int.cast_det] at hd
  have hc : (regularMatrix.det : ℂ) = 1 := mul_right_cancel₀ hv (hd.trans (one_mul _).symm)
  exact_mod_cast hc

private theorem large : 1 < ‖1 + zeta‖ ^ 4 := by
  apply one_lt_pow₀ _ (by decide)
  apply lt_of_lt_of_le _ (Complex.re_le_norm _)
  have he : 2 * Real.pi * Complex.I / 5 = ((2 * Real.pi / 5 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [Complex.add_re, Complex.one_re, zeta, he, Complex.exp_ofReal_mul_I_re]
  have hp := Real.pi_pos
  exact lt_add_of_pos_right _ (Real.cos_pos_of_mem_Ioo (by constructor <;> linarith))

theorem resultProof : result.{u} := by
  intro G inst t hc ht x
  letI : IsCyclic G := ⟨t, ht⟩
  letI : CommGroup G := IsCyclic.commGroup
  have hx : x ^ 5 = 1 := by
    have ht5 : t ^ 5 = 1 := by rw [← hc, pow_card_eq_one']
    unfold x
    rw [MonoidAlgebra.single_pow, ht5, one_pow]
    rfl
  let a : (ℤ[G])ˣ := ⟨polynomial x, _, inverse x hx, (mul_comm _ _).trans (inverse x hx)⟩
  obtain ⟨ρ, f, _, χ, hz, hf, _, _, _, hm, _, hu⟩ :=
    JointTopology.Surgery.SCharacter.exists_character t hc ht
  have fx : f x = zeta := by
    rw [show x = MonoidAlgebra.single t (1 : ℤ) from rfl, hf, Int.cast_one, one_mul]
    exact hz
  let w := Wh.ofStable (StableGL.ofUnit ℤ[G] a)
  have det : (χ w.toMul).val = ‖1 + zeta‖ ^ 4 := by
    change (χ (WhiteheadGroup.mk G (KOne.of (StableGL.ofUnit ℤ[G] a)))).val = _
    rw [hu, show a.val = polynomial x from rfl]
    have ev : f (polynomial x) = polynomial zeta := by simp [polynomial, fx, map_ofNat]
    rw [ev, show polynomial zeta = (1+zeta)^4 by simpa using value 1 (by decide) (by decide),
      norm_pow]
  refine ⟨regularMatrix, a, f, χ, row x hx, regularMatrix_det, rfl, fx, ?_, det, large, ?_⟩
  · intro n A
    exact hm A
  · intro he
    change w = 0 at he
    have e : w.toMul = 1 := congrArg Additive.toMul he
    rw [e, map_one] at det
    exact large.ne det

end IndexGeometry.TOP08.LensUnit
