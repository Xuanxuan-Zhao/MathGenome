import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.C03_ASSOCIATED_LEGENDRE
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.C03_CLASSICAL_INTERVAL
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.JacobiPearson
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

noncomputable section
open Polynomial Specs.JointExpansions.AN13
namespace JointExpansions.AN14

def associatedLegendre := Specs.JointExpansions.AN14.associatedLegendre

private def V (n m : ℕ) (x : ℝ) := ((derivative^[m]) (legendre n)).eval x

private lemma dV (n m : ℕ) (x : ℝ) : HasDerivAt (V n m) (V n (m+1) x) x := by
  unfold V
  rw [Function.iterate_succ_apply']
  exact Polynomial.hasDerivAt _ _

private lemma contV (n m : ℕ) : Continuous (V n m) :=
  continuous_iff_continuousAt.mpr fun x => (dV n m x).continuousAt

private lemma ordinary (n m : ℕ) :
    iteratedDeriv m (fun t => (legendre n).eval t) = V n m := by
  induction m with
  | zero => rw [iteratedDeriv_zero]; rfl
  | succ m ih =>
    rw [iteratedDeriv_succ, ih]
    exact funext fun x => (dV n m x).deriv

private def E (n m : ℕ) : ℝ := (n:ℝ)*(n+1) - (m:ℝ)*(m+1)

private lemma dp (x : ℝ) : HasDerivAt (fun t : ℝ => 1-t^2) (-2*x) x := by
  convert ((hasDerivAt_id' x).pow 2).const_sub 1 using 1
  norm_num

private lemma diffEq (n m : ℕ) (x : ℝ) :
    (1-x^2)*V n (m+2) x - 2*((m:ℝ)+1)*x*V n (m+1) x + E n m * V n m x = 0 := by
  induction m generalizing x with
  | zero =>
    have h := congrArg (eval x) (jacobiPearson 0 0 n (by norm_num) (by norm_num))
    simp only [Specs.JointExpansions.AN14.jacobiOp, Specs.JointExpansions.AN14.jacobiEigenvalue,
      eval_add, eval_mul, eval_C, eval_sub, eval_pow, eval_one, eval_X, eval_zero] at h
    change (1-x^2)*eval x (derivative (derivative (legendre n))) -
      2*((↑(0:ℕ):ℝ)+1)*x*eval x (derivative (legendre n)) + E n 0 * eval x (legendre n) = 0
    unfold E legendre
    norm_num at h ⊢
    linear_combination h
  | succ m ih =>
    have hd := (((dp x).mul (dV n (m+2) x)).sub
      (((hasDerivAt_id' x).const_mul (2*((m:ℝ)+1))).mul (dV n (m+1) x))).add
        ((dV n m x).const_mul (E n m))
    have hz := hd.unique ((hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall ih))
    unfold E at hz ⊢
    push_cast
    linear_combination hz

private def A (m : ℕ) (x : ℝ) := (-1 : ℝ)^m * (1-x^2)^((m:ℝ)/2)
private def B (n m : ℕ) (x : ℝ) :=
  (1-x^2)*V n (m+1) x - (m:ℝ)*x*V n m x

private lemma assoc_eq (n m : ℕ) :
    associatedLegendre n m = fun x => A m x * V n m x := by
  unfold associatedLegendre Specs.JointExpansions.AN14.associatedLegendre
  rw [ordinary]
  rfl

private lemma posP {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) : 0 < 1-x^2 := by
  nlinarith [mul_pos (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)]

private lemma dA (m : ℕ) {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (A m) (-(m:ℝ)*x*A m x/(1-x^2)) x := by
  have hp := (posP hx).ne'
  convert ((dp x).rpow_const (p := (m:ℝ)/2) (Or.inl hp)).const_mul ((-1:ℝ)^m) using 1 <;> try rfl
  unfold A
  rw [Real.rpow_sub_one hp]
  ring

private lemma dB (n m : ℕ) (x : ℝ) :
    HasDerivAt (B n m) ((m:ℝ)*x*V n (m+1) x - (E n m + m)*V n m x) x := by
  convert ((dp x).mul (dV n (m+1) x)).sub
    (((hasDerivAt_id' x).const_mul (m:ℝ)).mul (dV n m x)) using 1 <;> try rfl
  linear_combination -diffEq n m x

theorem associatedLegendreEquation : Specs.JointExpansions.AN14.associatedLegendreEquation := by
  intro n m _ x hx
  change deriv (fun t => (1-t^2)*deriv (associatedLegendre n m) t) x +
    ((n:ℝ)*(n+1)-(m:ℝ)^2/(1-x^2))*associatedLegendre n m x = 0
  rw [assoc_eq]
  have hd := (dA m hx).mul (dB n m x)
  have he : (fun t => (1-t^2)*deriv (fun y => A m y * V n m y) t) =ᶠ[nhds x]
      (fun t => A m t * B n m t) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
    erw [((dA m ht).mul (dV n m t)).deriv]
    unfold B
    have hp := (posP ht).ne'
    field_simp
    ring
  erw [he.deriv_eq, hd.deriv]
  unfold B E
  have hp := (posP hx).ne'
  field_simp
  ring

private lemma divergence (n m : ℕ) (x : ℝ) :
    HasDerivAt (fun t => (1-t^2)^(m+1)*V n (m+1) t)
      (-E n m * ((1-x^2)^m * V n m x)) x := by
  convert ((dp x).pow (m+1)).mul (dV n (m+1) x) using 1 <;> try rfl
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Pi.pow_apply, pow_succ (1-x^2) m]
  linear_combination -(1-x^2)^m * diffEq n m x

private def prodV (n k m : ℕ) (x : ℝ) := (1-x^2)^m * V n m x * V k m x
private def I (n k m : ℕ) := ∫ x in (-1 : ℝ)..1, prodV n k m x

private lemma stepI (n k m : ℕ) : I n k (m+1) = E n m * I n k m := by
  have hi (j : ℕ) : IntervalIntegrable (prodV n k j) MeasureTheory.volume (-1) 1 :=
    ((((continuous_const (y := (1:ℝ))).sub (continuous_id'.pow 2)).pow j).mul (contV n j) |>.mul
      (contV k j)).intervalIntegrable _ _
  have hd (x : ℝ) : HasDerivAt (fun t => (1-t^2)^(m+1)*V n (m+1) t * V k m t)
      (prodV n k (m+1) x - E n m * prodV n k m x) x := by
    convert (divergence n m x).mul (dV k m x) using 1
    unfold prodV
    ring
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f' := fun x => prodV n k (m+1) x - E n m * prodV n k m x)
    (fun x _ => hd x) ((hi (m+1)).sub ((hi m).const_mul (E n m)))
  rw [intervalIntegral.integral_sub (hi (m+1)) ((hi m).const_mul (E n m)),
    intervalIntegral.integral_const_mul] at he
  apply sub_eq_zero.mp
  exact he.trans (by simp)

private lemma productIntegral (n k m : ℕ) :
    (∫ x in (-1 : ℝ)..1, associatedLegendre n m x * associatedLegendre k m x) = I n k m := by
  rw [assoc_eq, assoc_eq]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [Set.uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at hx
  have hp : 0 ≤ 1-x^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2)]
  have hs : A m x ^ 2 = (1-x^2)^m := by
    unfold A
    rw [mul_pow, pow_right_comm (-1:ℝ) m 2, sq ((1-x^2)^((m:ℝ)/2)),
      ← Real.rpow_add_of_nonneg hp (by positivity) (by positivity), add_halves,
      Real.rpow_natCast]
    norm_num
  change A m x * V n m x * (A m x * V k m x) = (1-x^2)^m * V n m x * V k m x
  rw [← hs]
  ring

private lemma symI (n k m : ℕ) : I n k m = I k n m := by
  apply intervalIntegral.integral_congr
  intro x _
  unfold prodV
  ring

theorem associatedLegendreOrthogonal :
    Specs.JointExpansions.AN14.associatedLegendreOrthogonal := by
  intro n k m _ _ hnk
  refine (productIntegral n k m).trans ?_
  have he : E n m ≠ E k m := by
    unfold E
    rcases lt_or_gt_of_ne (show (n:ℝ) ≠ k by exact_mod_cast hnk) with h | h
    · exact ne_of_lt (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
    · exact ne_of_gt (by nlinarith [Nat.cast_nonneg (α := ℝ) k])
  apply (mul_eq_zero.mp (show (E n m - E k m) * I n k m = 0 by
    rw [sub_mul, ← stepI, symI n k m, ← stepI, symI, sub_self])).resolve_left (sub_ne_zero.mpr he)

private lemma normI (n m : ℕ) (hm : m ≤ n) :
    I n n m = 2 / (2*(n:ℝ)+1) * ((n+m).factorial : ℝ) / (n-m).factorial := by
  induction m with
  | zero =>
    have h : I n n 0 = 2 / (2*(n:ℝ)+1) := by
      refine Eq.trans ?_ (AN13.legendreNorm n)
      apply intervalIntegral.integral_congr
      intro x _
      simp [prodV, V, sq]
      <;> rfl
    rw [h, Nat.add_zero, Nat.sub_zero, mul_div_cancel_right₀ _ (by positivity)]
  | succ m ih =>
    have hs : n-m = (n-(m+1))+1 := by omega
    have he : E n m = ((n+m+1:ℕ):ℝ) * ((n-(m+1)+1:ℕ):ℝ) := by
      rw [← hs, Nat.cast_sub (by omega : m ≤ n)]
      unfold E
      push_cast
      ring
    rw [stepI, ih (by omega), he, hs, Nat.factorial_succ (n-(m+1)),
      ← Nat.add_assoc, Nat.factorial_succ (n+m), Nat.cast_mul, Nat.cast_mul]
    field_simp
    <;> ring

theorem associatedLegendreNorm : Specs.JointExpansions.AN14.associatedLegendreNorm := by
  intro n m hm
  simp only [sq]
  exact (productIntegral n n m).trans (normI n m hm)

end JointExpansions.AN14
