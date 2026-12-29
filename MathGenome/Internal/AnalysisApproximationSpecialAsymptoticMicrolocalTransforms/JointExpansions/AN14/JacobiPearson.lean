import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.JacobiDegree
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.JacobiPearson

noncomputable section
open Polynomial MeasureTheory Set JointExpansions.AN13 Specs.JointExpansions.AN14
namespace JointExpansions.AN14

variable (a b : ℝ) (ha : -1 < a) (hb : -1 < b)

private def W (p : ℝ[X]) := ∫ x in (-1 : ℝ)..1, p.eval x * jacobiWeight a b x

include ha hb in
private lemma Wadd (p q : ℝ[X]) : W a b (p+q) = W a b p + W a b q := by
  have hi (r : ℝ[X]) := (jacobiWeight_intervalIntegrable a b ha hb).continuousOn_mul
    (show Continuous (fun x => r.eval x) from
      continuous_iff_continuousAt.mpr fun x => (r.hasDerivAt x).continuousAt).continuousOn
  simp only [W, eval_add, add_mul]
  exact intervalIntegral.integral_add (hi p) (hi q)

private lemma WC (c : ℝ) (p : ℝ[X]) : W a b (C c * p) = c * W a b p := by
  simp only [W, eval_mul, eval_C, mul_assoc, intervalIntegral.integral_const_mul]


private lemma first (x : ℝ) : (jacobi a b 1).eval x =
    -(b-a-(a+b+2)*x)/2 := by
  simp [jacobi, Specs.JointExpansions.AN13.jacobi, Specs.JointExpansions.AN13.realBinom,
    Finset.sum_range_succ, Nat.factorial]
  <;> ring

include ha hb
private lemma pearsonParts (q : ℝ[X]) :
    W a b ((C (b-a) - C (a+b+2) * X) * q) =
      -W a b ((1-X^2) * derivative q) := by
  have h := jacobiParts a b 1 ha hb q
  have he : (∫ x in (-1 : ℝ)..1, q.eval x * (jacobi a b 1).eval x * jacobiWeight a b x) =
      (-1/2:ℝ) * W a b ((C (b-a) - C (a+b+2) * X) * q) := by
    rw [W, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    simp only [first, eval_mul, eval_sub, eval_C, eval_X]
    ring
  have hi : (∫ x in (-1 : ℝ)..1, ((derivative^[1]) q).eval x *
      jacobiRodriguesInput a b 1 x) = W a b ((1-X^2) * derivative q) := by
    apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
    intro x hx
    have hl : 0 < 1-x := by linarith [hx.2]
    have hr : 0 < 1+x := by linarith [hx.1]
    simp only [Function.iterate_one, jacobiRodriguesInput,
      Specs.JointExpansions.AN13.jacobiRodriguesInput, jacobiWeight,
      Specs.JointExpansions.AN13.jacobiWeight, if_pos (show -1 < x ∧ x < 1 from hx),
      Nat.cast_one, Real.rpow_add hl, Real.rpow_add hr, Real.rpow_one,
      eval_mul, eval_sub, eval_one, eval_pow, eval_X]
    ring
  rw [he, hi] at h
  norm_num at h ⊢
  linarith

private lemma green (f g : ℝ[X]) :
    W a b (g * jacobiOp a b f) =
      -W a b ((1-X^2) * derivative f * derivative g) := by
  have h := pearsonParts a b ha hb (derivative f * g)
  rw [derivative_mul, mul_add (1-X^2), Wadd a b ha hb] at h
  unfold jacobiOp
  rw [mul_add g, Wadd a b ha hb]
  simp only [mul_assoc, mul_left_comm, mul_comm] at h ⊢
  linarith

theorem jacobiGreen (f g : ℝ[X]) :
    (∫ x in (-1 : ℝ)..1, g.eval x * (jacobiOp a b f).eval x * jacobiWeight a b x) =
      -(∫ x in (-1 : ℝ)..1, (1-x^2) * (derivative f).eval x *
        (derivative g).eval x * jacobiWeight a b x) := by
  simpa only [W, eval_mul, eval_sub, eval_one, eval_pow, eval_X] using green a b ha hb f g
omit ha hb

private lemma euler (p : ℝ[X]) (k : ℕ) :
    (X * derivative p).coeff k = k * p.coeff k := by
  cases k with
  | zero => simp
  | succ k => rw [coeff_X_mul, coeff_derivative, Nat.cast_succ, mul_comm]

private lemma top (p : ℝ[X]) (k : ℕ) (h : p.degree ≤ k) :
    (jacobiOp a b p).coeff k = -jacobiEigenvalue a b k * p.coeff k := by
  have hz (j : ℕ) (hj : k < j) : p.coeff j = 0 :=
    coeff_eq_zero_of_degree_lt (h.trans_lt (WithBot.coe_lt_coe.mpr hj))
  have he : X^2 * derivative (derivative p) =
      X * derivative (X * derivative p) - X * derivative p := by
    rw [derivative_mul, derivative_X]
    ring
  rw [jacobiOp, sub_mul, one_mul, he, sub_mul, mul_assoc (C _) X]
  simp only [coeff_add, coeff_sub, coeff_C_mul, euler, coeff_derivative,
    hz (k+1) (by omega), hz (k+1+1) (by omega), jacobiEigenvalue]
  ring

private lemma lower (p : ℝ[X]) (n : ℕ) (h : p.degree < n) :
    (jacobiOp a b p).degree < n := by
  rw [degree_lt_iff_coeff_zero]
  intro k hk
  have hl := h.trans_le (WithBot.coe_le_coe.mpr hk)
  rw [top a b p k hl.le, coeff_eq_zero_of_degree_lt hl, mul_zero]

private lemma drop (p : ℝ[X]) (n : ℕ) (h : p.degree ≤ n) :
    (jacobiOp a b p + C (jacobiEigenvalue a b n) * p).degree < n := by
  rw [degree_lt_iff_coeff_zero]
  intro k hk
  rw [coeff_add, coeff_C_mul, top a b p k (h.trans (WithBot.coe_le_coe.mpr hk))]
  rcases hk.eq_or_lt with rfl | lt
  · ring
  rw [coeff_eq_zero_of_degree_lt (h.trans_lt (WithBot.coe_lt_coe.mpr lt))]
  ring

include ha hb in
private lemma ortho (n : ℕ) (q : ℝ[X]) (hq : q.degree < n) :
    W a b (q * jacobi a b n) = 0 := by
  simpa only [W, eval_mul] using jacobiOrthogonal a b n ha hb q hq

include ha hb in
private lemma detect (r : ℝ[X]) (hr : r ≠ 0) :
    W a b (r * jacobi a b r.natDegree) ≠ 0 := by
  let m := r.natDegree
  let s := C r.leadingCoeff * X^m
  have hd : (r-s).degree < m := by
    rw [degree_lt_iff_coeff_zero]
    intro k hk
    simp only [s, coeff_sub, coeff_C_mul, coeff_X_pow]
    rcases hk.eq_or_lt with he | hl
    · rw [← he, if_pos rfl, mul_one, show r.coeff m = r.leadingCoeff from coeff_natDegree,
        sub_self]
    rw [if_neg hl.ne', coeff_eq_zero_of_natDegree_lt hl, mul_zero, sub_self]
  have hp : 0 < W a b (X^m * jacobi a b m) := by
    simpa only [W, eval_mul] using jacobiMoment_pos a b m ha hb
  have eq := Wadd a b ha hb ((r-s)*jacobi a b m) (s*jacobi a b m)
  rw [← add_mul, sub_add_cancel, ortho a b ha hb m _ hd, zero_add] at eq
  change W a b (r * jacobi a b m) ≠ 0
  rw [eq, show s = C r.leadingCoeff * X^m from rfl, mul_assoc, WC]
  exact mul_ne_zero (leadingCoeff_ne_zero.mpr hr) hp.ne'

theorem jacobiPearson (n : ℕ) (ha : -1 < a) (hb : -1 < b) :
    jacobiOp a b (jacobi a b n) + C (jacobiEigenvalue a b n) * jacobi a b n = 0 := by
  let p := jacobi a b n
  let r := jacobiOp a b p + C (jacobiEigenvalue a b n) * p
  have hd : r.degree < n := drop a b p n (jacobiDegree a b n ha hb).le
  change r = 0
  by_contra hr
  apply detect a b ha hb r hr
  let q := jacobi a b r.natDegree
  have hq : q.degree < n := by
    rw [jacobiDegree a b _ ha hb, ← degree_eq_natDegree hr]
    exact hd
  have sym : W a b (q * jacobiOp a b p) = W a b (jacobiOp a b q * p) := by
    rw [mul_comm (jacobiOp a b q), green a b ha hb, green a b ha hb q p,
      mul_right_comm (1-X^2) (derivative p)]
  change W a b (r * q) = 0
  rw [mul_comm r, show r = jacobiOp a b p + C (jacobiEigenvalue a b n) * p from rfl,
    mul_add, Wadd a b ha hb, sym, mul_left_comm q, WC,
    ortho a b ha hb n _ (lower a b q n hq), ortho a b ha hb n _ hq, mul_zero, add_zero]

include ha hb in
theorem jacobiEigenvalue_strictMono : StrictMono (jacobiEigenvalue a b) := by
  apply strictMono_nat_of_lt_succ
  intro k
  unfold jacobiEigenvalue
  push_cast
  nlinarith [Nat.cast_nonneg (α := ℝ) k]

private lemma eigDegree (n : ℕ) (ha : -1 < a) (hb : -1 < b) (p : ℝ[X]) (hp : p ≠ 0)
    (h : jacobiOp a b p + C (jacobiEigenvalue a b n) * p = 0) : p.degree = n := by
  have e := congrArg (fun t : ℝ[X] => t.coeff p.natDegree) h
  rw [coeff_add, coeff_C_mul, top a b p _ (degree_eq_natDegree hp).le,
    coeff_zero, coeff_natDegree] at e
  have he : jacobiEigenvalue a b p.natDegree = jacobiEigenvalue a b n := by
    apply mul_right_cancel₀ (leadingCoeff_ne_zero.mpr hp)
    linarith
  rw [degree_eq_natDegree hp, (jacobiEigenvalue_strictMono a b ha hb).injective he]

theorem jacobiSolutions (n : ℕ) (ha : -1 < a) (hb : -1 < b) (p : ℝ[X]) :
    jacobiOp a b p + C (jacobiEigenvalue a b n) * p = 0 ↔
      ∃ c : ℝ, p = C c * jacobi a b n := by
  let q := jacobi a b n
  let l := C (jacobiEigenvalue a b n)
  have scalar (c : ℝ) : jacobiOp a b (C c * q) + l * (C c * q) = 0 := by
    calc
      _ = C c * (jacobiOp a b q + l * q) := by
        simp only [jacobiOp, derivative_C_mul]
        ring
      _ = 0 := by rw [show jacobiOp a b q + l * q = 0 from jacobiPearson a b n ha hb, mul_zero]
  constructor
  · intro h
    by_cases hp : p = 0
    · exact ⟨0, by simp [hp]⟩
    have dp := eigDegree a b n ha hb p hp h
    have dq : q.degree = n := jacobiDegree a b n ha hb
    have hq : q.coeff n ≠ 0 := by
      intro hz
      have lt : q.degree < n := by
        rw [degree_lt_iff_coeff_zero]
        intro k hk
        rcases hk.eq_or_lt with rfl | hl
        · exact hz
        exact coeff_eq_zero_of_degree_lt (dq.trans_lt (WithBot.coe_lt_coe.mpr hl))
      exact lt.ne dq
    let c := p.coeff n / q.coeff n
    refine ⟨c, sub_eq_zero.mp ?_⟩
    have hd : (p - C c * q).degree < n := by
      rw [degree_lt_iff_coeff_zero]
      intro k hk
      rw [coeff_sub, coeff_C_mul]
      rcases hk.eq_or_lt with he | hl
      · rw [← he, show c = p.coeff n / q.coeff n from rfl, div_mul_cancel₀ _ hq, sub_self]
      rw [coeff_eq_zero_of_degree_lt (dp.trans_lt (WithBot.coe_lt_coe.mpr hl)),
        coeff_eq_zero_of_degree_lt (dq.trans_lt (WithBot.coe_lt_coe.mpr hl)), mul_zero, sub_self]
    by_contra hn
    apply hd.ne (eigDegree a b n ha hb _ hn ?_)
    change jacobiOp a b (p - C c * q) + l * (p - C c * q) = 0
    calc
      _ = (jacobiOp a b p + l * p) - (jacobiOp a b (C c * q) + l * (C c * q)) := by
        simp only [jacobiOp, map_sub]
        ring
      _ = 0 := by rw [scalar, sub_zero]; exact h
  · rintro ⟨c, rfl⟩
    exact scalar c

end JointExpansions.AN14
