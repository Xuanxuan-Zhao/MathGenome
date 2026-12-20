import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.Clifford
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.CliffordContraction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing

open scoped BigOperators InnerProductSpace

namespace Geo0702.Spin

private theorem sum3_rotate {I A : Type*} [Fintype I] [AddCommMonoid A]
    (f : I → I → I → A) :
    (∑ i, ∑ j, ∑ k, f j k i) = ∑ i, ∑ j, ∑ k, f i j k := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private theorem sum3_rotate' {I A : Type*} [Fintype I] [AddCommMonoid A]
    (f : I → I → I → A) :
    (∑ i, ∑ j, ∑ k, f k i j) = ∑ i, ∑ j, ∑ k, f i j k := by
  exact (sum3_rotate fun i j k => f k i j).symm

private theorem sum3_reverse {I A : Type*} [Fintype I] [AddCommMonoid A]
    (f : I → I → I → A) :
    (∑ i, ∑ j, ∑ k, f k j i) = ∑ i, ∑ j, ∑ k, f i j k := by
  simp_rw [show ∀ i, (∑ j, ∑ k, f k j i) = ∑ k, ∑ j, f k j i from
    fun _ => Finset.sum_comm]
  exact sum3_rotate f

private theorem sum3_clifford {I A : Type*} [DecidableEq I] [Ring A] [Algebra ℝ A]
    (c : I → A)
    (anti : ∀ i j, c i * c j + c j * c i = if i = j then (-2 : ℝ) • (1 : A) else 0)
    (i j a : I) :
    c i * c j * c a + c j * c a * c i + c a * c i * c j =
      (3 : ℝ) • (c i * c j * c a) +
        (2 : ℝ) • (if i = j then c a else 0) +
        (2 : ℝ) • (if a = j then c i else 0) -
        (4 : ℝ) • (if a = i then c j else 0) := by
  have move_left (p q r : I) :
      c p * (c q * c r + c r * c q) = (-2 : ℝ) • (if q = r then c p else 0) := by
    rw [anti]
    split <;> simp
  have move_right (p q r : I) :
      (c p * c q + c q * c p) * c r = (-2 : ℝ) • (if p = q then c r else 0) := by
    rw [anti]
    split <;> simp
  have rotate₁ : c j * c a * c i - c i * c j * c a =
      (-2 : ℝ) • (if a = i then c j else 0) - (-2 : ℝ) • (if i = j then c a else 0) := by
    rw [← move_left, ← move_right]
    noncomm_ring
  have rotate₂ : c a * c i * c j - c i * c j * c a =
      (-2 : ℝ) • (if a = i then c j else 0) - (-2 : ℝ) • (if a = j then c i else 0) := by
    rw [← move_right, ← move_left]
    noncomm_ring
  calc
    _ = (3 : ℝ) • (c i * c j * c a) +
        (c j * c a * c i - c i * c j * c a) +
        (c a * c i * c j - c i * c j * c a) := by module
    _ = _ := by
      rw [rotate₁, rotate₂]
      module

private theorem contraction_sum {I A : Type*} [Fintype I] [DecidableEq I]
    [Ring A] [Algebra ℝ A] (c : I → A)
    (anti : ∀ i j, c i * c j + c j * c i = if i = j then (-2 : ℝ) • (1 : A) else 0)
    (R : I → I → I → I → ℝ)
    (first : ∀ i j a b, R j i a b = -R i j a b)
    (last : ∀ i j a b, R i j b a = -R i j a b)
    (pair : ∀ i j a b, R a b i j = R i j a b)
    (bianchi : ∀ i j a b, R i j a b + R j a i b + R a i j b = 0) :
    (∑ i, ∑ j, ∑ a, ∑ b, R i j a b • (c i * c j * c a * c b)) =
      (2 * ∑ i, ∑ j, R i j j i) • (1 : A) := by
  let T : A := ∑ i, ∑ j, ∑ a, ∑ b, R i j a b • (c i * c j * c a * c b)
  let Q : A := ∑ i, ∑ j, ∑ b, R i j j b • (c i * c b)
  let U : A := ∑ i, ∑ j, ∑ a, ∑ b, R i j a b •
    ((c i * c j * c a + c j * c a * c i + c a * c i * c j) * c b)
  -- Cycle the first three indices so that Bianchi applies to the coefficients.
  have hU : U = 0 := by
    dsimp only [U]
    simp only [add_mul, smul_add, Finset.sum_add_distrib]
    rw [sum3_rotate (fun i j a => ∑ b, R a i j b • (c i * c j * c a * c b)),
      sum3_rotate' (fun i j a => ∑ b, R j a i b • (c i * c j * c a * c b))]
    have bianchi' (i j a b : I) : R i j a b + R a i j b + R j a i b = 0 := by
      rw [add_right_comm, bianchi]
    simp only [← Finset.sum_add_distrib, ← add_smul, bianchi', zero_smul,
      Finset.sum_const_zero]
  have diagonal (i a b : I) : R i i a b = 0 := by
    linarith [first i i a b]
  have hQ₀ (i j a b : I) : R i j a b • ((if i = j then c a else 0) * c b) = 0 := by
    split
    · subst j
      simp [diagonal]
    · simp
  have hQ₁ : (∑ i, ∑ j, ∑ a, ∑ b, R i j a b • ((if a = j then c i else 0) * c b)) = Q := by
    simp only [ite_mul, zero_mul, smul_ite, smul_zero, Finset.sum_ite_irrel,
      Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Q]
  have hQ₂ : (∑ i, ∑ j, ∑ a, ∑ b, R i j a b • ((if a = i then c j else 0) * c b)) = -Q := by
    simp only [ite_mul, zero_mul, smul_ite, smul_zero, Finset.sum_ite_irrel,
      Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Q]
    rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [first i j, neg_smul, Finset.sum_neg_distrib]
  -- The Clifford relations reduce the cyclic sum to the Ricci contraction Q.
  have hU' : U = (3 : ℝ) • T + (6 : ℝ) • Q := by
    simp only [U, sum3_clifford c anti, add_mul, sub_mul, smul_mul_assoc, smul_add, smul_sub,
      Finset.sum_add_distrib, Finset.sum_sub_distrib]
    simp only [show ∀ (r : ℝ) (x : A), r • (3 : ℝ) • x = (3 : ℝ) • r • x from
        fun r x => smul_comm r (3 : ℝ) x,
      show ∀ (r : ℝ) (x : A), r • (2 : ℝ) • x = (2 : ℝ) • r • x from
        fun r x => smul_comm r (2 : ℝ) x,
      show ∀ (r : ℝ) (x : A), r • (4 : ℝ) • x = (4 : ℝ) • r • x from
        fun r x => smul_comm r (4 : ℝ) x,
      ← Finset.smul_sum, hQ₀, Finset.sum_const_zero, smul_zero, add_zero, hQ₁, hQ₂]
    change (3 : ℝ) • T + (2 : ℝ) • Q - (4 : ℝ) • (-Q) = _
    module
  have hT : T = (-2 : ℝ) • Q := by
    have h : (3 : ℝ) • T + (6 : ℝ) • Q = 0 := hU'.symm.trans hU
    calc
      T = T - (1 / 3 : ℝ) • ((3 : ℝ) • T + (6 : ℝ) • Q) := by rw [h, smul_zero, sub_zero]
      _ = (-2 : ℝ) • Q := by module
  have ricci_symm (i j b : I) : R b j j i = R i j j b := by
    rw [pair j i b j, first i j b j, last i j j b, neg_neg]
  have hQsym : (∑ i, ∑ j, ∑ b, R i j j b • (c b * c i)) = Q := by
    dsimp only [Q]
    rw [← sum3_reverse (fun i j b => R i j j b • (c i * c b))]
    simp only [ricci_symm]
  -- Symmetry of the Ricci coefficients lets us use the anticommutator again.
  have hQ : Q = -(∑ i, ∑ j, R i j j i) • (1 : A) := by
    have h : Q + Q = (∑ i, ∑ j, ∑ b, R i j j b •
        (if i = b then (-2 : ℝ) • (1 : A) else 0)) := by
      conv_lhs =>
        arg 2
        rw [← hQsym]
      dsimp only [Q]
      simp only [← Finset.sum_add_distrib, ← smul_add, anti]
    have h' : Q + Q = (∑ i, ∑ j, R i j j i) • ((-2 : ℝ) • (1 : A)) := by
      rw [h]
      simp only [smul_ite, smul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true, Finset.sum_smul]
    calc
      Q = (1 / 2 : ℝ) • (Q + Q) := by module
      _ = _ := by
        rw [h']
        module
  change T = _
  rw [hT, hQ, smul_smul]
  congr 1
  ring

/-- The curvature term in the Schrödinger–Lichnerowicz formula is one quarter
of the scalar curvature times the identity. -/
theorem cliffordContraction : CliffordContractionSpec.cliffordContraction := by
  intro n _hn S _ _ _ C e R first last pair bianchi
  have anti (i j : Fin n) :
      C.c (e i) * C.c (e j) + C.c (e j) * C.c (e i) =
        if i = j then (-2 : ℝ) • (1 : Module.End ℂ S) else 0 := by
    rw [C.clifford, e.inner_eq_ite]
    split <;> simp
  rw [contraction_sum (fun i => C.c (e i)) anti R first last pair bianchi, smul_smul]
  congr 1
  ring

end Geo0702.Spin
