import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.QProducts
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Filter Topology
namespace JointExpansions.AN14

namespace Durfee

variable {Q : ℂ}

private lemma factor_ne (hQ : ‖Q‖ < 1) (j : ℕ) : 1 - Q ^ (j+1) ≠ 0 := by
  apply sub_ne_zero.mpr
  intro he
  have h : ‖Q ^ (j+1)‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hQ (Nat.succ_ne_zero _)
  rw [← he, norm_one] at h
  exact lt_irrefl _ h

private lemma step (Q : ℂ) (k : ℕ) :
    qProd Q Q (k+1) = qProd Q Q k * (1 - Q ^ (k+1)) := by
  simp only [qProd, Specs.qProd, Finset.prod_range_succ, pow_succ']

private noncomputable def term (Q : ℂ) (n k : ℕ) :=
  Q ^ (k^2 + n*k) * (qProd Q Q k)⁻¹ * (qProd Q Q (n+k))⁻¹

private lemma diff (hQ : ‖Q‖ < 1) (n k : ℕ) :
    term Q n k - term Q (n+1) k =
      (1 - Q^k) * term Q n k - (1 - Q^(k+1)) * term Q n (k+1) := by
  unfold term
  rw [show n+1+k = n+k+1 by omega, ← Nat.add_assoc n k 1,
    step Q k, step Q (n+k),
    show k^2 + (n+1)*k = k^2 + n*k + k by ring,
    show (k+1)^2 + n*(k+1) = k^2 + n*k + k + (n+k+1) by ring,
    pow_add Q (k^2 + n*k + k), pow_add Q (k^2 + n*k)]
  simp only [mul_inv_rev]
  have h₁ := factor_ne hQ k
  have h₂ := factor_ne hQ (n+k)
  generalize qProd Q Q k = a
  generalize qProd Q Q (n+k) = b
  generalize a⁻¹ = c
  generalize b⁻¹ = d
  field_simp
  ring

private lemma limInv (hQ : ‖Q‖ < 1) :
    Tendsto (fun n => (qProd Q Q n)⁻¹) atTop (𝓝 (qProdInf Q Q)⁻¹) := by
  apply ((qProd_converges hQ).tendsto_at (Set.mem_univ Q)).inv₀
  apply qProdInf_ne_zero hQ
  intro j
  rw [← pow_succ']
  exact factor_ne hQ j

private lemma majorant (hQ : ‖Q‖ < 1) :
    ∃ b : ℕ → ℝ, Summable b ∧ ∀ n k, ‖term Q n k‖ ≤ b k := by
  obtain ⟨C,hC⟩ := (limInv hQ).norm.bddAbove_range
  have hc (k : ℕ) : ‖(qProd Q Q k)⁻¹‖ ≤ C := hC (Set.mem_range_self k)
  refine ⟨_, ((summable_geometric_of_lt_one (norm_nonneg Q) hQ).mul_right C).mul_right C, ?_⟩
  intro n k
  unfold term
  rw [norm_mul, norm_mul, norm_pow]
  refine mul_le_mul (mul_le_mul ?_ (hc k) (norm_nonneg _) (by positivity)) (hc _)
    (norm_nonneg _) (mul_nonneg (by positivity) ((norm_nonneg _).trans (hc k)))
  exact pow_le_pow_of_le_one (norm_nonneg _) hQ.le
    (le_trans (Nat.le_self_pow (by decide : 2 ≠ 0) k) (Nat.le_add_right _ _))

private lemma invariant (hQ : ‖Q‖ < 1) (n : ℕ) :
    ∑' k, term Q n k = ∑' k, term Q (n+1) k := by
  obtain ⟨b,hb,hle⟩ := majorant hQ
  have hs (i : ℕ) : Summable (term Q i) := .of_norm_bounded hb (hle i)
  let A := fun k : ℕ => (1 - Q^k) * term Q n k
  have ha : Summable A := by
    apply Summable.of_norm_bounded (hb.mul_left (1+1))
    intro k
    unfold A
    rw [norm_mul]
    refine mul_le_mul ?_ (hle n k) (norm_nonneg _) (by norm_num)
    apply (norm_sub_le _ _).trans
    rw [norm_one, norm_pow]
    exact add_le_add le_rfl (pow_le_one₀ (norm_nonneg _) hQ.le)
  have ht := (summable_nat_add_iff 1).mpr ha
  apply sub_eq_zero.mp
  rw [← (hs n).tsum_sub (hs (n+1))]
  simp_rw [diff hQ n]
  change ∑' k, (A k - A (k+1)) = 0
  rw [ha.tsum_sub ht, ha.tsum_eq_zero_add]
  simp [A]

private lemma limit (hQ : ‖Q‖ < 1) :
    Tendsto (fun n => ∑' k, term Q n k) atTop (𝓝 (qProdInf Q Q)⁻¹) := by
  obtain ⟨b,hb,hle⟩ := majorant hQ
  let g : ℕ → ℂ := fun k => if k = 0 then (qProdInf Q Q)⁻¹ else 0
  have hg : ∑' k, g k = (qProdInf Q Q)⁻¹ := by simp [g]
  rw [← hg]
  refine tendsto_tsum_of_dominated_convergence (f := term Q) hb ?_
    (Eventually.of_forall hle)
  intro k
  have h := (limInv hQ).comp (tendsto_add_atTop_nat k)
  have hp := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hQ).pow k
  have ht := (((hp.const_mul (Q ^ (k^2))).mul_const (qProd Q Q k)⁻¹).mul h)
  by_cases hk : k = 0
  · subst k
    simpa [term, g, qProd, Specs.qProd, Function.comp_def] using ht
  · simpa [term, g, hk, pow_add, pow_mul, Function.comp_def] using ht

end Durfee

open Durfee in
theorem durfeeIdentity {Q : ℂ} (hQ : ‖Q‖ < 1) :
    HasSum (fun k : ℕ => Q ^ (k ^ 2) / (qProd Q Q k) ^ 2) (1 / qProdInf Q Q) ∧
    Summable (fun k : ℕ => ‖Q ^ (k ^ 2) / (qProd Q Q k) ^ 2‖) := by
  have he (n : ℕ) : ∑' k, term Q n k = ∑' k, term Q 0 k := by
    induction n with
    | zero => rfl
    | succ n ih => exact (invariant hQ n).symm.trans ih
  have hl := limit hQ
  simp_rw [he] at hl
  have hv := tendsto_nhds_unique tendsto_const_nhds hl
  obtain ⟨b,hb,hle⟩ := majorant hQ
  have hs : Summable (term Q 0) := .of_norm_bounded hb (hle 0)
  have hf : (fun k : ℕ => Q ^ (k ^ 2) / (qProd Q Q k) ^ 2) = term Q 0 := by
    funext k
    simp [term, div_eq_mul_inv, sq, mul_assoc]
  rw [hf, one_div, ← hv]
  refine ⟨hs.hasSum, ?_⟩
  rw [← hf] at hs
  exact hs.norm

end JointExpansions.AN14
