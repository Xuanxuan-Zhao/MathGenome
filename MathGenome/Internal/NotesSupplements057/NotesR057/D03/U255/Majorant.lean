import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D03.U255.Majorant

open SingleVariableAnalysis.Composition
namespace NotesR057.D03.U255

variable {K : Type*} [RCLike K]

/-- R057-D03-255. The zeroed constant term gives precisely the shifted tail. -/
theorem V_eq (a : ℕ → K) (r : ℝ) :
    V a r = ∑' j : ℕ, (‖a (j+1)‖ / ‖a 0‖) * r^(j+1) := by
  unfold V majorant
  rw [← Nat.succ_injective.tsum_eq]
  · apply tsum_congr
    intro j
    simp [positivePart, b, norm_mul, div_eq_mul_inv, mul_comm]
  · intro j hj
    cases j with
    | zero => simp [Function.mem_support, positivePart] at hj
    | succ j => exact ⟨j, rfl⟩

/-- R057-D03-255. Sum the absolute coefficient bounds at the given radius. -/
theorem q_bound (a : ℕ → K) (_h0 : a 0 ≠ 0) (r : ℝ) (hr : 0 < r)
    (ha : Summable (fun j => ‖a j‖ * r^j)) (hv : V a r < 1) :
    Summable (fun k => ‖q a k‖ * r^k) ∧
    (∑' k, ‖q a k‖ * r^k) ≤ 1 / (‖a 0‖ * (1 - V a r)) := by
  have hb : Summable (fun j => ‖b a j‖ * r^j) := by
    simpa only [b, norm_mul, norm_neg, mul_assoc] using ha.mul_left ‖(a 0)⁻¹‖
  have hg := hasSum_geometric_of_lt_one (majorant_nonneg (b a) hr.le) hv
  obtain ⟨hd, he⟩ := double_majorant (fun _ => (1 : K)) (b a) hr.le
    (majorant_summable _ hr.le le_rfl hb) (by simpa only [norm_one, one_mul] using hg.summable)
  simp only [norm_one, one_mul] at hd he
  let d := fun m k => powerCoefficient (fun j => ‖b a j‖) m k * r^k
  have hcols : Summable (fun k => ∑' m, d m k) := hd.prod_symm.prod
  have htotal : (∑' k, ∑' m, d m k) = (1 - V a r)⁻¹ := by
    exact (Summable.tsum_comm (f := d) hd).trans
      (hd.tsum_prod.symm.trans (he.trans hg.tsum_eq))
  have hle (k : ℕ) : ‖q a k‖ * r^k ≤ ‖a 0‖⁻¹ * (∑' m, d m k) := by
    rw [q, norm_mul, norm_inv, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simp only [coefficient, one_mul]
    refine le_trans ?_ ((hd.prod_symm.prod_factor k).sum_le_tsum (Finset.range (k+1))
      (fun m _ => mul_nonneg (powerCoefficient_nonneg _ (fun j => norm_nonneg _) m k)
        (pow_nonneg hr.le k)))
    refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pow_nonneg hr.le k)).trans ?_
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun m _ =>
      mul_le_mul_of_nonneg_right (powerCoefficient_norm (b a) m k) (pow_nonneg hr.le k)
  have hs := hcols.mul_left ‖a 0‖⁻¹
  have hq := hs.of_nonneg_of_le (fun k => mul_nonneg (norm_nonneg _) (pow_nonneg hr.le k)) hle
  refine ⟨hq, (hq.tsum_le_tsum hle hs).trans_eq ?_⟩
  rw [tsum_mul_left, htotal, one_div, mul_inv]

end NotesR057.D03.U255
