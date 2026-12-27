import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.NoisePair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
namespace JointAnalysis.AN08.NoisePair

def rho := Specs.JointAnalysis.AN08.NoisePair.rho
def noise := Specs.JointAnalysis.AN08.NoisePair.noise

private theorem bound (m j : ℕ) :
    (2*m).choose (2*j) ≤ m.choose j * (2*m-1)^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    apply Nat.le_of_mul_le_mul_right _ (show 0 < (2*j+2)*(2*j+1) by positivity)
    rw [← mul_assoc, show 2*j.succ = 2*j+1+1 by omega, Nat.choose_succ_right_eq,
      mul_right_comm, Nat.choose_succ_right_eq, ← Nat.mul_sub]
    calc
      _ ≤ (m.choose j * (2*m-1)^j) * (2*(m-j)) * ((2*m-1)*(2*j+1)) := by
        apply Nat.mul_le_mul (Nat.mul_le_mul_right _ ih)
        exact le_trans (by omega : 2*m-(2*j+1) ≤ 2*m-1)
          (Nat.le_mul_of_pos_right _ (by omega))
      _ = (m.choose j * (m-j)) * (2*m-1)^j.succ * (2*(2*j+1)) := by
        rw [pow_succ]; ring
      _ = _ := by rw [← Nat.choose_succ_right_eq, pow_succ]; ring

theorem coefficient (m j : ℕ) (hm : 1 ≤ m) (_hj : j ≤ m) :
    ((2*m).choose (2*j) : ℝ) * rho m ^ (2*j) ≤ (m.choose j : ℝ) := by
  have hp : 0 < 2*(m : ℝ)-1 := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  rw [rho, Specs.JointAnalysis.AN08.NoisePair.rho, pow_mul, inv_pow,
    Real.sq_sqrt hp.le, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (pow_pos hp j)]
  have h := bound m j
  have hc : (((2*m-1 : ℕ) : ℝ)) = 2*m-1 := by
    rw [Nat.cast_sub (by omega)]; norm_num
  rw [← hc]
  exact_mod_cast h

private theorem sum_even (g : ℕ → ℝ) (h : ∀ i, g (2*i+1) = 0) (m : ℕ) :
    ∑ i ∈ Finset.range (2*m+1), g i = ∑ i ∈ Finset.range (m+1), g (2*i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ _ (2*m+1),
      h, add_zero, ih, Finset.sum_range_succ _ (m+1), Nat.mul_succ]

theorem expansion (m : ℕ) (a b : ℝ) :
    (|a+b|^(2*m) + |a-b|^(2*m)) / 2 =
      ∑ j ∈ Finset.range (m+1), ((2*m).choose (2*j) : ℝ) * a^(2*(m-j)) * b^(2*j) := by
  have e : Even (2*m) := even_two.mul_right _
  rw [e.pow_abs, e.pow_abs, sub_eq_add_neg, add_comm a b, add_comm a (-b),
    add_pow, add_pow, ← Finset.sum_add_distrib, div_eq_mul_inv, Finset.sum_mul, sum_even]
  · apply Finset.sum_congr rfl
    intro j _
    rw [(even_two.mul_right j).neg_pow, Nat.mul_sub]
    ring
  · intro i
    rw [pow_succ (-b), (even_two.mul_right i).neg_pow, pow_succ b]
    ring

theorem affine_bound (m : ℕ) (hm : 1 ≤ m) (a b : ℝ) :
    (|a+rho m*b|^(2*m) + |a-rho m*b|^(2*m)) / 2 ≤ (a^2+b^2)^m := by
  rw [expansion, add_comm (a^2), add_pow]
  apply Finset.sum_le_sum
  intro j hj
  have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have h := mul_le_mul_of_nonneg_right (coefficient m j hm hj')
    (show 0 ≤ (a^2)^(m-j) * (b^2)^j by positivity)
  rw [mul_pow, pow_mul a, pow_mul b, pow_mul (rho m)]
  rw [pow_mul (rho m)] at h
  linarith only [h]

theorem contraction_power (m : ℕ) (hm : 1 ≤ m) (f : Bool → ℝ) :
    (|noise (rho m) f true|^(2*m) + |noise (rho m) f false|^(2*m)) / 2 ≤
    ((|f true|^2 + |f false|^2) / 2)^m := by
  let a := (f true + f false) / 2
  let b := (f true - f false) / 2
  have ht : noise (rho m) f true = a + rho m*b := by
    simp [noise, Specs.JointAnalysis.AN08.NoisePair.noise, a, b]; ring
  have hf : noise (rho m) f false = a - rho m*b := by
    simp [noise, Specs.JointAnalysis.AN08.NoisePair.noise, a, b]; ring
  rw [ht, hf, sq_abs, sq_abs, show (f true ^ 2 + f false ^ 2) / 2 = a^2+b^2 by
    unfold a b; ring]
  exact affine_bound m hm a b

theorem contraction (m : ℕ) (hm : 1 ≤ m) (f : Bool → ℝ) :
    ((|noise (rho m) f true|^(2*m) + |noise (rho m) f false|^(2*m)) / 2) ^
      (1 / ((2*m : ℕ) : ℝ)) ≤
    ((|f true|^2 + |f false|^2) / 2) ^ (1 / (2 : ℝ)) := by
  refine (Real.rpow_le_rpow (by positivity) (contraction_power m hm f)
    (by positivity : 0 ≤ 1 / ((2*m : ℕ) : ℝ))).trans_eq ?_
  rw [← Real.rpow_natCast_mul (by positivity)]
  have h : (m : ℝ) ≠ 0 := by positivity
  congr 1
  push_cast
  field_simp

end JointAnalysis.AN08.NoisePair
