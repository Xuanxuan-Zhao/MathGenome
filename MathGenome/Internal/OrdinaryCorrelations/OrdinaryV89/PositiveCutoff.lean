import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.PositiveCutoff
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.FormsDefs

open scoped BigOperators

namespace OrdinaryV89

namespace PositiveCutoff

abbrev affineCutoff := @OrdinaryV89.affineCutoff

end PositiveCutoff

/-- A positive integer slope gives a lower bound of (n-|c_i|) on the tail. -/
theorem affine_eval_pos_of_cutoff : PositiveCutoffSpec.affineEvalPosStatement := by
  intro k L n hn i
  have hc : (L i).c.natAbs ≤ Finset.univ.sup (fun j => (L j).c.natAbs) :=
    Finset.le_sup (f := fun j => (L j).c.natAbs) (Finset.mem_univ i)
  have hc' : ((L i).c.natAbs : ℤ) < n := by
    unfold affineCutoff at hn
    omega
  have ha : (1 : ℤ) ≤ (L i).a := by exact_mod_cast (L i).a_pos
  have hmul : n ≤ ((L i).a : ℤ) * n := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right ha (by omega : 0 ≤ n)
  unfold AffineForm.eval
  omega

/-- Deleting the initial segment changes the average by at most its length
times the weight bound, divided by the original normalization. -/
theorem positiveAffinePrefixAverage_cutoff_error :
    PositiveCutoffSpec.affineCutoffErrorStatement := by
  intro k L f hf ψ M hψ X hX
  let u : ℕ → ℂ := fun n => ψ n * affineProduct L f n
  let keep := (prefixIndices X).filter (fun n => affineCutoff L ≤ n)
  let removed := (prefixIndices X).filter (fun n => ¬ affineCutoff L ≤ n)
  have htail :
      (∑ n ∈ keep, ψ n * ∏ i, f i ((L i).eval n).toNat) = ∑ n ∈ keep, u n := by
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn' : (affineCutoff L : ℤ) ≤ (n : ℤ) := by
      exact_mod_cast (Finset.mem_filter.mp hn).2
    change _ = ψ n * ∏ i, zeroExtend (f i) ((L i).eval n)
    simp_rw [zeroExtend_positive _ _ (affine_eval_pos_of_cutoff L n hn' _)]
  have hsplit : (∑ n ∈ keep, u n) + (∑ n ∈ removed, u n) = ∑ n ∈ prefixIndices X, u n :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  have hcard : removed.card ≤ affineCutoff L - 1 := by
    rw [← Nat.card_Ico (a := 1) (b := affineCutoff L)]
    apply Finset.card_le_card
    intro n hn
    obtain ⟨hn, hlt⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_Ico.mpr ⟨(mem_prefixIndices X n |>.mp hn).1, lt_of_not_ge hlt⟩
  have hbound : ∀ n ∈ removed, ‖u n‖ ≤ M := by
    intro n hn
    have hn' := (mem_prefixIndices X n).mp (Finset.mem_filter.mp hn).1
    have hprod : ‖affineProduct L f n‖ ≤ 1 := by
      rw [affineProduct, Complex.norm_prod]
      exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
        (fun i _ => zeroExtend_mem_K (f i) (hf i) _)
    change ‖ψ n * affineProduct L f n‖ ≤ M
    rw [norm_mul]
    calc
      _ ≤ ‖ψ n‖ * 1 := mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
      _ = ‖ψ n‖ := mul_one _
      _ ≤ M := hψ n hn'.1
  have hM : 0 ≤ M := (norm_nonneg _).trans (hψ 1 Nat.one_pos)
  have hsum : ‖∑ n ∈ removed, u n‖ ≤ ((affineCutoff L - 1 : ℕ) : ℝ) * M := by
    calc
      _ ≤ ∑ n ∈ removed, ‖u n‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ removed, M := Finset.sum_le_sum hbound
      _ = (removed.card : ℝ) * M := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hM
  change ‖positiveAffinePrefixAverage X L f ψ -
    (∑ n ∈ keep, ψ n * ∏ i, f i ((L i).eval n).toNat) / (X : ℂ)‖ ≤ _
  rw [positiveAffinePrefixAverage_eq, htail]
  change ‖(∑ n ∈ prefixIndices X, u n) / (X : ℂ) -
    (∑ n ∈ keep, u n) / (X : ℂ)‖ ≤ _
  rw [← sub_div, ← hsplit, add_sub_cancel_left, norm_div, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hX]
  exact div_le_div_of_nonneg_right hsum hX.le

/-- A positive affine argument stays positive when divided by an exact
positive integer divisor, so the positive-input identity applies. -/
theorem affine_divisor_expansion : PositiveCutoffSpec.affineDivisorExpansionStatement := by
  intro L b h v hexpand n m q hL hq heq
  have hprod : 0 < (q : ℤ) * m := heq.symm ▸ hL
  have hq' : 0 < (q : ℤ) := by exact_mod_cast hq
  have hm : 0 < m := pos_of_mul_pos_right hprod hq'.le
  refine ⟨hm, ?_⟩
  rw [zeroExtend_positive b m hm]
  exact hexpand m.toNat (by omega)

end OrdinaryV89
