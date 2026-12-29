import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.RationalRigidity
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.C02_RATIONAL_PERTURBATION
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.Cardinals
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Linarith

namespace JointExpansions.AN13
open Polynomial Finset

private theorem denom_sign {d : ℕ} {x : Fin (d+2) → ℝ} (hx : StrictMono x)
    (i : Fin (d+2)) :
    0 < (-1 : ℝ) ^ (d+1-i.val) * ∏ j ∈ univ.erase i, (x i - x j) := by
  have hf : ((univ.erase i).filter (fun j => i < j)) = Ioi i := by
    ext j
    simp only [mem_filter, mem_erase, mem_univ, mem_Ioi]
    exact ⟨fun h => h.2, fun h => ⟨⟨h.ne', trivial⟩, h⟩⟩
  have hs : (∏ j ∈ univ.erase i, if i < j then (-1 : ℝ) else 1) =
      (-1 : ℝ) ^ (d+1-i.val) := by
    rw [← prod_filter, hf, prod_const, Fin.card_Ioi, show d + 2 - 1 = d + 1 by omega]
  rw [← hs, ← prod_mul_distrib]
  apply prod_pos
  intro j hj
  rcases lt_or_gt_of_ne (mem_erase.mp hj).1 with h | h
  · rw [ite_eq_right h.not_gt, one_mul]
    exact sub_pos.mpr (hx h)
  · rw [ite_eq_left h, neg_one_mul, neg_sub]
    exact sub_pos.mpr (hx h)

private theorem weak_alternation_zero {d : ℕ} {x : Fin (d+2) → ℝ} (hx : StrictMono x)
    {w : ℝ[X]} (hw : w.natDegree ≤ d) {ε : ℝ} (he : ε ≠ 0)
    (hs : ∀ i, 0 ≤ ε * (-1 : ℝ) ^ i.val * w.eval (x i)) : w = 0 := by
  let B := fun i => ∏ j ∈ univ.erase i, (x i - x j)
  let c := ε * (-1 : ℝ) ^ (d+1)
  have hc : c ≠ 0 := mul_ne_zero he (pow_ne_zero _ (by norm_num))
  have hd : w.degree < ↑(univ : Finset (Fin (d+2))).card := by
    apply lt_of_le_of_lt (degree_le_of_natDegree_le hw)
    rw [card_univ, Fintype.card_fin]
    exact WithBot.coe_lt_coe.mpr (show d < d + 2 by omega)
  have hsum : ∑ i, c * (w.eval (x i) / B i) = 0 := by
    rw [← mul_sum]
    unfold B
    rw [← Lagrange.coeff_eq_sum hx.injective.injOn hd,
      coeff_eq_zero_of_natDegree_lt (by simp; omega), mul_zero]
  have hpos : ∀ i ∈ univ, 0 ≤ c * (w.eval (x i) / B i) := by
    intro i _
    have hi : i.val + (d+1-i.val) = d+1 := by omega
    unfold c
    rw [← hi, pow_add, ← mul_assoc, ← mul_div_assoc, mul_right_comm,
      mul_div_assoc]
    rcases neg_one_pow_eq_or ℝ (d+1-i.val) with h | h
    · have hb : 0 < B i := by simpa [h, B] using denom_sign hx i
      rw [h, one_div]
      exact mul_nonneg (hs i) (inv_pos.mpr hb).le
    · have hb : B i < 0 := by simpa [h, B] using denom_sign hx i
      rw [h]
      exact mul_nonneg (hs i) (div_nonneg_of_nonpos (by norm_num) hb.le)
  apply eq_zero_of_degree_lt_of_eval_index_eq_zero univ hx.injective.injOn hd
  intro i hi
  have hz := (sum_eq_zero_iff_of_nonneg hpos).mp hsum i hi
  have hb : B i ≠ 0 := right_ne_zero_of_mul (denom_sign hx i).ne'
  exact (div_eq_zero_iff.mp ((mul_eq_zero.mp hz).resolve_left hc)).resolve_right hb

theorem rationalRigidity {a b : ℝ} (hab : a < b) {m n : ℕ} {f r : C(Set.Icc a b, ℝ)}
    (hr : r ∈ rationalClass a b m n) (_hE : 0 < ‖f - r‖)
    (x : Fin (m + n - rationalDefect m n r + 2) → Set.Icc a b)
    (hx : StrictMono x) (ε : ℝ) (he : ε = 1 ∨ ε = -1)
    (halt : ∀ j, (f - r) (x j) = ε * (-1 : ℝ) ^ j.val * ‖f - r‖)
    (g : C(Set.Icc a b, ℝ)) (hg : g ∈ rationalClass a b m n)
    (hle : ‖f - g‖ ≤ ‖f - r‖) : g = r := by
  obtain ⟨p, q, hp⟩ := hr
  obtain ⟨u, v, hu⟩ := hg
  let w := u * q - p * v
  have hw : w.natDegree ≤ m + n - rationalDefect m n r := by
    rw [rationalDefectEq hab hp]
    exact (rationalVariationRange hab hp w).mpr ⟨u, v, hu.1, hu.2.1, rfl⟩
  have hdiff (t : Set.Icc a b) :
      g t - r t = w.eval t.val / (v.eval t.val * q.eval t.val) := by
    unfold w
    rw [(hu.2.2.1 t).2, (hp.2.2.1 t).2,
      div_sub_div _ _ (hu.2.2.1 t).1 (hp.2.2.1 t).1,
      eval_sub, eval_mul, eval_mul, mul_comm (v.eval t.val) (p.eval t.val)]
  have hx' : StrictMono (fun i => (x i).val) := fun _ _ h => hx h
  have hε : ε ≠ 0 := by rcases he with h | h <;> simp [h]
  have hz : w = 0 := by
    apply weak_alternation_zero hx' hw hε
    intro i
    have hb := (ContinuousMap.norm_coe_le_norm (f - g) (x i)).trans hle
    rw [Real.norm_eq_abs, ContinuousMap.sub_apply, abs_le] at hb
    have ha := halt i
    rw [ContinuousMap.sub_apply] at ha
    have hsg : 0 ≤ ε * (-1 : ℝ) ^ i.val * (g (x i) - r (x i)) := by
      rcases he with h | h <;> rcases neg_one_pow_eq_or ℝ i.val with k | k <;>
        rw [h, k] at ha ⊢ <;> linarith
    rw [hdiff, ← mul_div_assoc] at hsg
    have hpos := mul_pos (hu.2.2.2.2.1 (x i)) (hp.2.2.2.2.1 (x i))
    rw [le_div_iff₀ hpos, zero_mul] at hsg
    exact hsg
  ext t
  exact sub_eq_zero.mp (by rw [hdiff, hz, eval_zero, zero_div])

end JointExpansions.AN13
