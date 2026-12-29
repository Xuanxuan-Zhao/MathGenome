import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.Periodic
import MathGenome.Internal.FourierSobolev.P102.Periodic.Localization
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.Harmonic.Bounds

noncomputable section
namespace JointExpansions.AN13.Periodic
open Finset Real

private lemma grid_period (f : ℝ → ℝ) (d : ℝ) (l : ℕ)
    (hf : Function.Periodic f (((l : ℝ) + 1) * d)) :
    Function.Periodic (fun x => ∑ j ∈ range (l+1), f (x - j*d)) d := by
  intro x
  dsimp only
  rw [sum_range_succ', sum_range_succ (fun j : ℕ => f (x - j*d))]
  congr 1
  · apply sum_congr rfl
    intro i _
    push_cast
    ring_nf
  · push_cast
    rw [show x + d - 0*d = x - l*d + (l+1)*d by ring, hf]

private lemma grid_split (f : ℝ → ℝ) (d x : ℝ) (n : ℕ)
    (hf : Function.Periodic f ((2 * (n : ℝ) + 1) * d)) :
    (∑ j ∈ range (2*n+1), f (x - j*d)) =
      (∑ i ∈ range n, f (x - (i+1:ℝ)*d)) +
      (∑ i ∈ range n, f (x + (i+1:ℝ)*d)) + f x := by
  rw [sum_range_succ', two_mul n, sum_range_add]
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_mul, sub_zero]
  congr 2
  rw [← sum_range_reflect (fun i : ℕ => f (x + (i+1:ℝ)*d))]
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  rw [Nat.cast_sub (by omega : i ≤ n - 1), Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  rw [← hf (x - (↑n + ↑i + 1)*d)]
  ring_nf

private lemma kernel_small (n : ℕ) (x : Circle) :
    ‖dirichletKernel n x‖ ≤ 2 * (n : ℝ) + 1 := by
  have hc : (frequencies n).card = 2*n+1 := by
    simp only [frequencies, P102.Periodic.frequencies, Int.card_Icc]
    omega
  refine (norm_sum_le _ _).trans ?_
  change (∑ k ∈ frequencies n, ‖fourier k x‖) ≤ _
  simp only [fourier_apply, Circle.norm_coe, sum_const, nsmul_eq_mul, hc]
  push_cast
  ring_nf
  exact le_rfl

private lemma kernel_away (n : ℕ) (v m k : ℝ) (hm : 0 < m) (hk : 0 < k)
    (h₁ : k * π / m ≤ |v|) (h₂ : |v| ≤ π) :
    ‖dirichletKernel n (v : Circle)‖ / m ≤ k⁻¹ := by
  have hv := lt_of_lt_of_le (by positivity : 0 < k * π / m) h₁
  have hs := Real.mul_abs_le_abs_sin (x := v / 2) (by
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith)
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)] at hs
  have h : k / m ≤ |sin (v / 2)| := by
    calc
      _ = 2 / π * (k * π / m / 2) := by field_simp
      _ ≤ 2 / π * (|v| / 2) := by gcongr
      _ ≤ _ := hs
  rw [dirichletKernel, P102.Periodic.dirichletKernel_sine_quotient n v
    (abs_le.mp h₂).1 (abs_le.mp h₂).2 (abs_pos.mp hv),
    Complex.norm_real, Real.norm_eq_abs, abs_div]
  calc
    _ ≤ 1 / (k / m) / m := by gcongr; exact Real.abs_sin_le_one _
    _ = _ := by field_simp

private lemma grid_side (n : ℕ) (d x : ℝ) (hd : 0 < d)
    (hp : (2 * (n : ℝ) + 1) * d = 2 * π) (hx : |x| ≤ d / 2)
    (v : ℕ → ℝ) (hv : ∀ i, |v i - x| = (i + 1 : ℝ) * d) :
    (∑ i ∈ range n, ‖dirichletKernel n (v i : Circle)‖) / (2 * (n : ℝ) + 1)
      ≤ (harmonic n : ℝ) := by
  rw [Finset.sum_div, harmonic, Rat.cast_sum]
  apply sum_le_sum
  intro i hi
  rw [Rat.cast_inv, Rat.cast_natCast, Nat.cast_add, Nat.cast_one]
  have hi' : (i : ℝ) + 1 ≤ n := by exact_mod_cast mem_range.mp hi
  apply kernel_away n _ _ _ (by positivity) (by positivity)
  · have he : ((i:ℝ)+1) * π / (2 * n + 1) = (i+1:ℝ) * d / 2 := by
      apply (div_eq_iff (by positivity : (2*(n:ℝ)+1) ≠ 0)).mpr
      linear_combination -((i:ℝ)+1)/2 * hp
    rw [he]
    have h := abs_sub (v i) x
    rw [hv] at h
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i) hd.le]
  · have h := abs_add_le (v i - x) x
    rw [sub_add_cancel, hv] at h
    nlinarith [mul_le_mul_of_nonneg_right hi' hd.le]

private lemma centered_bound (n : ℕ) (d x : ℝ) (hd : 0 < d)
    (hp : (2 * (n : ℝ) + 1) * d = 2 * π) (hx : |x| ≤ d / 2) :
    (∑ j ∈ range (2*n+1), ‖dirichletKernel n ((x - j*d : ℝ) : Circle)‖) /
      (2 * (n : ℝ) + 1) ≤ 3 * (1 + log (n+1)) := by
  let f := fun y : ℝ => ‖dirichletKernel n (y : Circle)‖
  have hf : Function.Periodic f ((2 * (n : ℝ) + 1) * d) := by
    rw [hp]
    intro y
    simp only [f, AddCircle.coe_add_period]
  rw [grid_split f d x n hf, add_div, add_div]
  have hl := grid_side n d x hd hp hx (fun i => x - (i+1:ℝ)*d) (by
    intro i
    rw [sub_right_comm, sub_self, zero_sub, abs_neg, abs_of_pos (by positivity)])
  have hr := grid_side n d x hd hp hx (fun i => x + (i+1:ℝ)*d) (by
    intro i
    rw [add_sub_cancel_left, abs_of_pos (by positivity)])
  have hz : f x / (2 * (n : ℝ) + 1) ≤ 1 :=
    (div_le_one (by positivity)).mpr (kernel_small n _)
  refine (add_le_add (add_le_add hl hr) hz).trans ?_
  have hlog : log n ≤ log (n+1) := by
    cases n with
    | zero => simp
    | succ n => exact log_le_log (by positivity) (by linarith)
  linarith [harmonic_le_one_add_log n, log_nonneg (by simp : (1:ℝ) ≤ n+1)]

/-- The normalized absolute cardinal sum on every odd grid, including degree zero. -/
theorem oddGridBound :
  ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (t : Circle),
    let m := 2 * n + 1
    (∑ j ∈ Finset.range m,
      ‖dirichletKernel n (t - ((2 * Real.pi * j / m : ℝ) : Circle))‖) / (m : ℝ)
      ≤ C * (1 + Real.log (n + 1)) := by
  refine ⟨3, by norm_num, ?_⟩
  intro n t
  induction t using QuotientAddGroup.induction_on with
  | _ y =>
    let d := 2 * π / (2 * (n : ℝ) + 1)
    have hd : 0 < d := by unfold d; positivity
    have hp : (2 * (n : ℝ) + 1) * d = 2 * π := by
      unfold d
      field_simp
    let f := fun u : ℝ => ‖dirichletKernel n (u : Circle)‖
    have hf : Function.Periodic f (((↑(2*n : ℕ) : ℝ) + 1) * d) := by
      push_cast
      rw [hp]
      intro u
      simp only [f, AddCircle.coe_add_period]
    let r := round (y / d)
    have hx : |y - r • d| ≤ d / 2 := by
      rw [zsmul_eq_mul, show y - (r : ℝ)*d = (y/d - r)*d by
        rw [sub_mul, div_mul_cancel₀ _ hd.ne'], abs_mul, abs_of_pos hd]
      linarith [mul_le_mul_of_nonneg_right (abs_sub_round (y/d)) hd.le]
    have h := centered_bound n d (y - r • d) hd hp hx
    rw [((grid_period f d (2*n) hf).zsmul r).sub_eq y] at h
    dsimp only
    push_cast
    have he (j : ℕ) : 2 * π * j / (2 * (n : ℝ) + 1) = j*d := by unfold d; ring
    simp_rw [he, ← AddCircle.coe_sub]
    exact h

end JointExpansions.AN13.Periodic
