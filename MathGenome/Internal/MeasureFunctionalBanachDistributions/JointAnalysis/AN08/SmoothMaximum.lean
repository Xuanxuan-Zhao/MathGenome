import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.SmoothMaximum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

noncomputable section
namespace JointAnalysis.AN08.SmoothMaximum
open Finset Real
variable {m : ℕ} [NeZero m] {β : ℝ}

theorem partition_pos (β : ℝ) (z : Fin m → ℝ) : 0 < partition β z :=
  sum_pos (fun _ _ => exp_pos _) univ_nonempty

omit [NeZero m] in
theorem term_le (β : ℝ) (z : Fin m → ℝ) (i : Fin m) :
    exp (β * z i) ≤ partition β z :=
  single_le_sum (f := fun j => exp (β * z j)) (fun _ _ => (exp_pos _).le) (mem_univ i)

theorem approximation (hb : 0 < β) (z : Fin m → ℝ) :
    let M := univ.sup' univ_nonempty z
    M ≤ phi β z ∧ phi β z ≤ M + log m / β := by
  let M := univ.sup' univ_nonempty z
  have hm : 0 < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  constructor
  · obtain ⟨i, _, hi⟩ := exists_mem_eq_sup' (univ_nonempty (α := Fin m)) z
    rw [hi, phi, le_div_iff₀ hb, mul_comm, ← log_exp (β * z i)]
    exact log_le_log (exp_pos _) (term_le β z i)
  · have hu : partition β z ≤ (m : ℝ) * exp (β * M) := by
      calc
        _ ≤ ∑ _i : Fin m, exp (β * M) := sum_le_sum fun i hi =>
          exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_sup' z hi) hb.le)
        _ = _ := by simp
    have h := log_le_log (partition_pos β z) hu
    rw [log_mul hm.ne' (exp_pos _).ne', log_exp] at h
    change log (partition β z) / β ≤ M + log m / β
    rw [div_le_iff₀ hb, add_mul, div_mul_cancel₀ _ hb.ne', mul_comm M, add_comm]
    exact h

private theorem phi_deriv (hb : 0 < β) (z : Fin m → ℝ) :
    HasFDerivAt (phi β) (row (weight β z)) z := by
  have hd : HasFDerivAt (partition β)
      (∑ i : Fin m, exp (β * z i) • (β • (ContinuousLinearMap.proj i :
        (Fin m → ℝ) →L[ℝ] ℝ))) z := by
    unfold partition
    exact HasFDerivAt.fun_sum fun i _ =>
      ((hasFDerivAt_apply (𝕜 := ℝ) i z).const_mul β).exp
  have h := (hd.log (partition_pos β z).ne').const_mul β⁻¹
  unfold phi
  simp only [div_eq_inv_mul]
  convert h using 1
  unfold row weight
  rw [Finset.smul_sum, Finset.smul_sum]
  apply sum_congr rfl
  intro i _
  simp only [smul_smul]
  congr 1
  field_simp

private theorem weight_deriv (hb : 0 < β) (z : Fin m → ℝ) (i : Fin m) :
    HasFDerivAt (fun x => weight β x i) (row (entry β z i)) z := by
  have hw (x : Fin m → ℝ) : exp (β * x i - β * phi β x) = weight β x i := by
    rw [phi, mul_div_cancel₀ _ hb.ne', exp_sub, exp_log (partition_pos β x)]
    rfl
  have h := (((hasFDerivAt_apply (𝕜 := ℝ) i z).const_mul β).sub
    ((phi_deriv hb z).const_mul β)).exp
  simp only [Pi.sub_apply, hw] at h
  convert h using 1
  ext v
  simp only [row, entry, _root_.sum_apply, _root_.smul_apply,
    ContinuousLinearMap.proj_apply, _root_.sub_apply, smul_eq_mul]
  simp only [mul_assoc, sub_mul, ← mul_sum, sum_sub_distrib, ite_mul, zero_mul,
    sum_ite_eq, mem_univ, ite_true]
  ring

theorem derivatives (hb : 0 < β) (z : Fin m → ℝ) :
    HasFDerivAt (phi β) (row (weight β z)) z ∧
    (∑ i, weight β z i) = 1 ∧
    ∀ i, (0 < weight β z i ∧ weight β z i ≤ 1) ∧
      HasFDerivAt (fun x => weight β x i) (row (entry β z i)) z ∧
      ∀ j, |entry β z i j| ≤ β := by
  have hw (i : Fin m) : 0 < weight β z i ∧ weight β z i ≤ 1 :=
    ⟨div_pos (exp_pos _) (partition_pos β z),
      (div_le_one (partition_pos β z)).mpr (term_le β z i)⟩
  refine ⟨phi_deriv hb z, ?_, fun i => ⟨hw i, weight_deriv hb z i, fun j => ?_⟩⟩
  · unfold weight
    simp only [div_eq_mul_inv, ← sum_mul]
    exact mul_inv_cancel₀ (partition_pos β z).ne'
  · rw [entry, abs_mul, abs_of_pos hb]
    apply mul_le_of_le_one_right hb.le
    have hp := mul_nonneg (hw i).1.le (hw j).1.le
    have hq := (mul_le_of_le_one_right (hw i).1.le (hw j).2).trans (hw i).2
    split <;> apply abs_le.mpr <;> constructor <;> linarith [(hw i).1, (hw i).2]

end JointAnalysis.AN08.SmoothMaximum
