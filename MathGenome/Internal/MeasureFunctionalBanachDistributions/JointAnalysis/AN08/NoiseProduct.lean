import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.NoiseProduct
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.NoisePair
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.SignLaw
import Mathlib.Analysis.MeanInequalities
import Mathlib.Algebra.BigOperators.Fin

noncomputable section
namespace JointAnalysis.AN08.NoiseProduct
open SignLaw NoisePair
abbrev weight := @Specs.JointAnalysis.AN08.NoiseProduct.weight
abbrev operator := @Specs.JointAnalysis.AN08.NoiseProduct.operator
variable {N : ℕ}

theorem weight_nonneg (m : ℕ) (hm : 1 ≤ m) {N : ℕ} (x y : Fin N → Bool) :
    0 ≤ weight m x y := by
  have h : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hr : rho m ≤ 1 := by
    apply inv_le_one_of_one_le₀
    exact Real.one_le_sqrt.mpr (by linarith)
  have hp : 0 ≤ rho m := by unfold rho Specs.JointAnalysis.AN08.NoisePair.rho; positivity
  unfold weight Specs.JointAnalysis.AN08.NoiseProduct.weight
  apply Finset.prod_nonneg
  intro i _
  split
  · exact div_nonneg (add_nonneg zero_le_one hp) (by norm_num)
  · exact div_nonneg (sub_nonneg.mpr hr) (by norm_num)

theorem positive (m : ℕ) (hm : 1 ≤ m) {N : ℕ} (f : (Fin N → Bool) → ℝ)
    (hf : ∀ y, 0 ≤ f y) (x : Fin N → Bool) : 0 ≤ operator m f x :=
  Finset.sum_nonneg fun y _ => mul_nonneg (weight_nonneg m hm x y) (hf y)

private abbrev joinBit (b : Bool) (x : Fin N → Bool) : Fin (N+1) → Bool :=
  Fin.cons b x

private theorem split_sum (f : (Fin (N+1) → Bool) → ℝ) :
    ∑ x, f x = (∑ x : Fin N → Bool, f (joinBit true x)) +
      ∑ x : Fin N → Bool, f (joinBit false x) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (N+1) => Bool)) f,
    Fintype.sum_prod_type, Fintype.sum_bool]
  rfl

private theorem op_zero (m : ℕ) (f : (Fin 0 → Bool) → ℝ) (x : Fin 0 → Bool) :
    operator m f x = f x := by
  simp [operator, Specs.JointAnalysis.AN08.NoiseProduct.operator,
    Specs.JointAnalysis.AN08.NoiseProduct.weight]
  exact congrArg f (Subsingleton.elim _ _)

private theorem op_step (m : ℕ) (f : (Fin (N+1) → Bool) → ℝ) (b : Bool) (x : Fin N → Bool) :
    operator m f (joinBit b x) =
      noise (rho m) (fun a => operator m (fun y => f (joinBit a y)) x) b := by
  unfold operator Specs.JointAnalysis.AN08.NoiseProduct.operator
  rw [split_sum]
  simp only [Specs.JointAnalysis.AN08.NoiseProduct.weight, Fin.prod_univ_succ,
    joinBit, Fin.cons_zero, Fin.cons_succ, mul_assoc, ← Finset.mul_sum]
  cases b <;> simp [noise, Specs.JointAnalysis.AN08.NoisePair.noise, rho, add_comm]

theorem constant (m : ℕ) (_hm : 1 ≤ m) {N : ℕ} (c : ℝ) (x : Fin N → Bool) :
    operator m (fun _ => c) x = c := by
  induction N with
  | zero => exact op_zero _ _ _
  | succ N ih =>
    rw [← Fin.cons_self_tail x, op_step]
    simp only [ih, noise, Specs.JointAnalysis.AN08.NoisePair.noise]
    ring

theorem eigen (m : ℕ) (hm : 1 ≤ m) {N : ℕ} (i : Fin N) (x : Fin N → Bool) :
    operator m (sign i) x = rho m * sign i x := by
  induction N with
  | zero => exact Fin.elim0 i
  | succ N ih =>
    rw [← Fin.cons_self_tail x, op_step]
    cases i using Fin.cases with
    | zero =>
      simp only [sign, joinBit, Fin.cons_zero, constant m hm, noise,
        Specs.JointAnalysis.AN08.NoisePair.noise]
      cases x 0 <;> simp <;> ring
    | succ j =>
      simp only [sign, joinBit, Fin.cons_succ]
      change noise _ (fun _ => operator m (sign j) (Fin.tail x)) _ = _
      rw [show (fun _ : Bool => operator m (sign j) (Fin.tail x)) =
          (fun _ => rho m * sign j (Fin.tail x)) from funext fun _ => ih _ _]
      simp only [noise, Specs.JointAnalysis.AN08.NoisePair.noise, sign, Fin.tail]
      ring

private theorem avg_nn (f : (Fin N → Bool) → ℝ) (h : ∀ x, 0 ≤ f x) :
    0 ≤ expectation f := by
  rw [expectation_eq]
  exact div_nonneg (Finset.sum_nonneg fun x _ => h x) (by positivity)

private theorem split_avg (f : (Fin (N+1) → Bool) → ℝ) :
    expectation f = (expectation (fun x => f (joinBit true x)) +
      expectation (fun x => f (joinBit false x))) / 2 := by
  simp only [expectation_eq, split_sum (N := N), pow_succ, ← add_div]
  ring

private theorem pair_avg (f : (Fin N → Bool) → ℝ) (g : (Fin N → Bool) → ℝ) :
    (expectation f + expectation g) / 2 = expectation (fun x => (f x + g x) / 2) := by
  simp only [expectation_eq, ← Finset.sum_div, Finset.sum_add_distrib]
  ring

private theorem mixed (m : ℕ) (hm : 1 ≤ m) (f g : (Fin N → Bool) → ℝ)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h₁ : expectation (fun x => f x ^ m) ≤ a ^ m)
    (h₂ : expectation (fun x => g x ^ m) ≤ b ^ m) :
    expectation (fun x => ((f x + g x) / 2) ^ m) ≤ ((a + b) / 2) ^ m := by
  have hn : m ≠ 0 := by omega
  have ht := Real.Lp_add_le_of_nonneg Finset.univ (f := f) (g := g)
    (show (1 : ℝ) ≤ m by exact_mod_cast hm) (fun i _ => hf i) (fun i _ => hg i)
  simp only [Real.rpow_natCast, one_div] at ht
  have ht' : (expectation (fun x => (f x + g x)^m)) ^ (m : ℝ)⁻¹ ≤
      (expectation (fun x => f x ^ m)) ^ (m : ℝ)⁻¹ +
      (expectation (fun x => g x ^ m)) ^ (m : ℝ)⁻¹ := by
    have h := div_le_div_of_nonneg_right ht
      (show 0 ≤ ((2 : ℝ)^N)^((m : ℝ)⁻¹) by positivity)
    rw [add_div] at h
    simp only [expectation_eq]
    rw [Real.div_rpow (Finset.sum_nonneg fun i _ => pow_nonneg (add_nonneg (hf i) (hg i)) m)
      (by positivity), Real.div_rpow (Finset.sum_nonneg fun i _ => pow_nonneg (hf i) m)
      (by positivity), Real.div_rpow (Finset.sum_nonneg fun i _ => pow_nonneg (hg i) m)
      (by positivity)]
    exact h
  have hu := ht'.trans (add_le_add
    (Real.rpow_le_rpow (avg_nn _ fun i => pow_nonneg (hf i) m) h₁ (by positivity))
    (Real.rpow_le_rpow (avg_nn _ fun i => pow_nonneg (hg i) m) h₂ (by positivity)))
  rw [Real.pow_rpow_inv_natCast ha hn, Real.pow_rpow_inv_natCast hb hn] at hu
  have hs := avg_nn (fun x => (f x + g x)^m)
    (fun i => pow_nonneg (add_nonneg (hf i) (hg i)) m)
  have hv := pow_le_pow_left₀ (Real.rpow_nonneg hs _) hu m
  rw [Real.rpow_inv_natCast_pow hs hn] at hv
  simp only [expectation_eq, div_pow, ← Finset.sum_div]
  rw [div_right_comm]
  rw [expectation_eq] at hv
  exact div_le_div_of_nonneg_right hv (by positivity)

theorem contraction_power (m : ℕ) (hm : 1 ≤ m) {N : ℕ} (f : (Fin N → Bool) → ℝ) :
    expectation (fun x => |operator m f x| ^ (2*m)) ≤
      (expectation (fun x => |f x| ^ 2)) ^ m := by
  induction N with
  | zero => simp only [expectation_empty, op_zero, pow_mul, le_refl]
  | succ N ih =>
    let v (b : Bool) (x : Fin N → Bool) := f (joinBit b x)
    let u (b : Bool) := operator m (v b)
    rw [split_avg, split_avg (fun x => |f x| ^ 2), pair_avg]
    calc
      _ ≤ expectation (fun x => ((|u true x|^2 + |u false x|^2) / 2)^m) := by
        rw [expectation_eq, expectation_eq]
        apply div_le_div_of_nonneg_right _ (by positivity)
        apply Finset.sum_le_sum
        intro x _
        rw [op_step, op_step]
        exact NoisePair.contraction_power m hm (fun a => u a x)
      _ ≤ _ := by
        apply mixed m hm (fun x => |u true x|^2) (fun x => |u false x|^2)
          (fun _ => by positivity) (fun _ => by positivity)
          (avg_nn _ (fun _ => by positivity)) (avg_nn _ (fun _ => by positivity))
        · simpa only [pow_mul] using ih (v true)
        · simpa only [pow_mul] using ih (v false)

theorem contraction (m : ℕ) (hm : 1 ≤ m) {N : ℕ} (f : (Fin N → Bool) → ℝ) :
    moment ((2*m : ℕ) : ℝ) (operator m f) ≤ moment 2 f := by
  simp only [moment, Real.norm_eq_abs, Real.rpow_natCast, Real.rpow_two]
  refine (Real.rpow_le_rpow (avg_nn _ (fun _ => by positivity)) (contraction_power m hm f)
    (by positivity : 0 ≤ 1 / ((2*m : ℕ) : ℝ))).trans_eq ?_
  rw [← Real.rpow_natCast_mul (avg_nn _ (fun _ => by positivity))]
  have h : (m : ℝ) ≠ 0 := by positivity
  congr 1
  push_cast
  field_simp

end JointAnalysis.AN08.NoiseProduct
