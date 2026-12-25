import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_D03_03_Extrapolate
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.Algebra.Polynomial

namespace JointGeometry

open Polynomial Polynomial.Chebyshev Set

theorem chebyshevCosh (r : ℕ) (u : ℝ) :
    (T ℝ (r : ℤ)).eval (Real.cosh u) = Real.cosh ((r : ℝ) * u) := by
  simpa only [Int.cast_natCast] using T_real_cosh u (r : ℤ)

private theorem chebyshevAtArcosh (r : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    (T ℝ (r : ℤ)).eval x = Real.cosh ((r : ℝ) * Real.arcosh x) := by
  simpa only [Real.cosh_arcosh hx] using chebyshevCosh r (Real.arcosh x)

private theorem chebyshevMonotone (r : ℕ) {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    (T ℝ (r : ℤ)).eval x ≤ (T ℝ (r : ℤ)).eval y := by
  have hy := hx.trans hxy
  have hr : 0 ≤ (r : ℝ) := Nat.cast_nonneg r
  rw [chebyshevAtArcosh r hx, chebyshevAtArcosh r hy, Real.cosh_le_cosh,
    abs_of_nonneg (mul_nonneg hr (Real.arcosh_nonneg hx)),
    abs_of_nonneg (mul_nonneg hr (Real.arcosh_nonneg hy))]
  exact mul_le_mul_of_nonneg_left
    ((Real.arcosh_le_arcosh (by linarith) (by linarith)).2 hxy) hr

private theorem absEvalLeChebyshevRight {p : Polynomial ℝ} {r : ℕ} {x : ℝ}
    (hp : p.natDegree ≤ r) (hb : ∀ z ∈ Icc (-1 : ℝ) 1, |p.eval z| ≤ 1) (hx : 1 ≤ x) :
    |p.eval x| ≤ (T ℝ (r : ℤ)).eval x := by
  have upper : ∀ {q : Polynomial ℝ}, q.natDegree ≤ r →
      (∀ z ∈ Icc (-1 : ℝ) 1, |q.eval z| ≤ 1) → q.eval x ≤ (T ℝ (r : ℤ)).eval x := by
    intro q hq hqb
    -- At derivative order zero the Chebyshev extremal theorem bounds the value itself.
    simpa only [Function.iterate_zero, id_eq] using
      eval_iterate_derivative_le_of_forall_abs_le_one (k := 0) hx (degree_le_of_natDegree_le hq) hqb
  rw [abs_le']
  refine ⟨upper hp hb, ?_⟩
  simpa only [eval_neg] using
    upper (q := -p) (by simpa only [natDegree_neg] using hp)
      (fun z hz => by simpa only [eval_neg, abs_neg] using hb z hz)

private theorem absEvalLeChebyshevUnit {p : Polynomial ℝ} {r : ℕ} {x y : ℝ}
    (hp : p.natDegree ≤ r) (hb : ∀ z ∈ Icc (-1 : ℝ) 1, |p.eval z| ≤ 1)
    (hy : 1 ≤ y) (hxy : |x| ≤ y) :
    |p.eval x| ≤ (T ℝ (r : ℤ)).eval y := by
  by_cases hx : |x| ≤ 1
  · exact (hb x (abs_le.mp hx)).trans
      (by rw [chebyshevAtArcosh r hy]; exact Real.one_le_cosh _)
  have hx' : 1 ≤ |x| := le_of_lt (lt_of_not_ge hx)
  refine le_trans ?_ (chebyshevMonotone r hx' hxy)
  by_cases hnonneg : 0 ≤ x
  · rw [abs_of_nonneg hnonneg] at hx' ⊢
    exact absEvalLeChebyshevRight hp hb hx'
  · rw [abs_of_neg (lt_of_not_ge hnonneg)] at hx' ⊢
    have hdeg : (p.comp (-X)).natDegree ≤ r := by
      apply natDegree_comp_le.trans
      simpa only [natDegree_neg, natDegree_X, mul_one] using hp
    have hbound : ∀ z ∈ Icc (-1 : ℝ) 1, |(p.comp (-X)).eval z| ≤ 1 := by
      intro z hz
      rw [eval_comp, eval_neg, eval_X]
      exact hb (-z) ⟨by simpa using neg_le_neg hz.2, by simpa using neg_le_neg hz.1⟩
    simpa only [eval_comp, eval_neg, eval_X, neg_neg] using
      absEvalLeChebyshevRight hdeg hbound hx'

/-- Extrapolation with any uniform upper bound on the smaller interval. -/
theorem polynomialExtrapolationOfBound {p : Polynomial ℝ} {r : ℕ} {a b t M : ℝ}
    (hp : p.natDegree ≤ r) (ha : 0 < a) (hab : a ≤ b) (ht : |t| ≤ b)
    (hb : ∀ z ∈ Icc (-a) a, |p.eval z| ≤ M) :
    |p.eval t| ≤ (T ℝ (r : ℤ)).eval (b / a) * M := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hb 0 ⟨by linarith, ha.le⟩)
  rcases hM.eq_or_lt with hzero | hpos
  · subst M
    have hpzero : p = 0 := by
      apply eq_zero_of_infinite_isRoot
      apply (Icc_infinite (show -a < a by linarith)).mono
      intro z hz
      exact abs_eq_zero.mp (le_antisymm (hb z hz) (abs_nonneg _))
    simp [hpzero]
  let q := C M⁻¹ * p.comp (C a * X)
  have hdeg : q.natDegree ≤ r := by
    apply (natDegree_C_mul_le _ _).trans (natDegree_comp_le.trans ?_)
    simpa only [natDegree_C_mul_X a ha.ne', mul_one] using hp
  have heval (z : ℝ) : q.eval z = M⁻¹ * p.eval (a * z) := by
    simp only [q, eval_mul, eval_C, eval_comp, eval_X]
  have hbound (z : ℝ) (hz : z ∈ Icc (-1 : ℝ) 1) : |q.eval z| ≤ 1 := by
    have hscaled : |a * z| ≤ a := by
      rw [abs_mul, abs_of_pos ha]
      exact mul_le_of_le_one_right ha.le (abs_le.mpr hz)
    rw [heval, abs_mul, abs_inv, abs_of_pos hpos, ← div_eq_inv_mul]
    exact (div_le_one hpos).2 (hb _ (abs_le.mp hscaled))
  have hratio : 1 ≤ b / a := (le_div_iff₀ ha).2 (by simpa using hab)
  have ht' : |t / a| ≤ b / a := by
    rw [abs_div, abs_of_pos ha]
    exact div_le_div_of_nonneg_right ht ha.le
  have h := absEvalLeChebyshevUnit hdeg hbound hratio ht'
  rw [heval, mul_div_cancel₀ _ ha.ne', abs_mul, abs_inv, abs_of_pos hpos, ← div_eq_inv_mul] at h
  exact (div_le_iff₀ hpos).1 h

theorem polynomialExtrapolation (p : Polynomial ℝ) (r : ℕ) (_hr : 1 ≤ r)
    (hp : p.natDegree ≤ r) (a b t : ℝ) (ha : 0 < a) (hab : a ≤ b) (ht : |t| ≤ b) :
    |p.eval t| ≤ (T ℝ (r : ℤ)).eval (b / a) *
      sSup ((fun z : ℝ => |p.eval z|) '' Icc (-a) a) := by
  have hcompact : IsCompact ((fun z : ℝ => |p.eval z|) '' Icc (-a) a) :=
    isCompact_Icc.image p.continuous.abs
  have hnonempty : ((fun z : ℝ => |p.eval z|) '' Icc (-a) a).Nonempty :=
    ⟨|p.eval 0|, 0, ⟨by linarith, ha.le⟩, rfl⟩
  have hmax := hcompact.isGreatest_sSup hnonempty
  exact polynomialExtrapolationOfBound hp ha hab ht
    (fun z hz => hmax.2 ⟨z, hz, rfl⟩)

end JointGeometry
