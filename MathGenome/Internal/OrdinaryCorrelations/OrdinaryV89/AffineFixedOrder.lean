import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineFixedOrder
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineUnitForms
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineRadialLoss
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineForward
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineLocalTransfer
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineTruncate

import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineUnitForms
open Filter
open scoped BigOperators Topology

namespace OrdinaryV89.AffineFixedOrder

open AffineConvolutionsSpec (forwardCoefficient unitPhase)

private theorem weighted_tendsto_iff_nat {k : ℕ} (L : Fin k → AffineForm)
    (b : Fin k → ArithmeticSequence) (ψ : ArithmeticSequence) :
    Tendsto (fun X : ℝ => positiveAffinePrefixAverage X L b ψ) atTop (𝓝 0) ↔
    Tendsto (fun N : ℕ => positiveAffinePrefixAverage (N : ℝ) L b ψ) atTop (𝓝 0) := by
  have he (X : ℝ) := positiveAffinePrefixAverage_eq X L b ψ
  simp_rw [he]
  exact prefixAverage_tendsto_iff_nat (fun n => ψ n * affineProduct L b n)

private theorem cancel_of_radial_loss {k : ℕ} (L : Fin k → AffineForm)
    (b : Fin k → ArithmeticSequence) (hb : ∀ i, OneBounded (b i)) (i : Fin k)
    (hm : Multiplicative (b i)) (hd : ¬ Summable (radialPrimeLoss (b i))) :
    WeightedAffineCancellation L b := by
  intro ψ hψ
  obtain ⟨M, hM, h_bound⟩ := hψ.1
  apply (weighted_tendsto_iff_nat L b ψ).mpr
  have hlim := (AffineRadialLoss.affineAbsoluteMean (b i) (hb i) hm hd (L i)).const_mul M
  rw [mul_zero] at hlim
  refine squeeze_zero_norm ?_ hlim
  intro N
  rw [positiveAffinePrefixAverage_eq, prefixAverage, norm_div, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg N)]
  simp only [prefixIndices, Nat.floor_natCast, radialPrefixAverage]
  rw [← mul_div_assoc, Finset.mul_sum]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
  have hnpos : 0 < n := Nat.zero_lt_of_lt (Finset.mem_Icc.mp hn).1
  rw [norm_mul, affineProduct, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), norm_mul,
    Complex.norm_prod]
  have hrest : (∏ j ∈ Finset.univ.erase i, ‖zeroExtend (b j) ((L j).eval n)‖) ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun j _ => zeroExtend_mem_K (b j) (hb j) _)
  have hprod := mul_le_of_le_one_right (norm_nonneg (zeroExtend (b i) ((L i).eval n))) hrest
  exact mul_le_mul (h_bound n hnpos) hprod (by positivity) hM

private theorem weighted_prefix_difference_le {k : ℕ} (L : Fin k → AffineForm)
    (b v : Fin k → ArithmeticSequence) (ψ φ : ArithmeticSequence) (N : ℕ) :
    ‖positiveAffinePrefixAverage (N : ℝ) L b ψ -
      positiveAffinePrefixAverage (N : ℝ) L v φ‖ ≤
      (∑ n ∈ (prefixIndices (N : ℝ)).filter (fun n : ℕ => ∀ i, 0 < (L i).eval (n : ℤ)),
        ‖ψ n * (∏ i, b i ((L i).eval n).toNat) -
          φ n * (∏ i, v i ((L i).eval n).toNat)‖) / (N : ℝ) := by
  unfold positiveAffinePrefixAverage
  rw [← sub_div, ← Finset.sum_sub_distrib, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Nat.cast_nonneg N)]
  exact div_le_div_of_nonneg_right (norm_sum_le _ _) (Nat.cast_nonneg N)

private theorem prime_loss_summable (b : ArithmeticSequence)
    (h : Summable (radialPrimeLoss b)) :
    Summable (fun p : Nat.Primes => (1 - ‖b (p : ℕ)‖) / ((p : ℕ) : ℝ)) := by
  have hs : Summable (fun p : Nat.Primes => radialPrimeLoss b p) :=
    h.comp_injective Nat.Primes.coe_nat_injective
  apply hs.congr
  intro p
  exact ite_eq_left p.property

/-- The fixed-order theorem conditional on the unit-modulus affine theorem. -/
theorem fixedOrder_conditional (unitForms : AffineUnitFormsSpec.unitFormsStatement) :
    AffineFixedOrderSpec.fixedOrderStatement := by
  intro k hk b hb hcop hC L hdistinct
  classical
  by_cases hz : ∃ i, ZeroOnPositive (b i)
  · obtain ⟨i, hi⟩ := hz
    intro ψ _
    have hp (n : ℤ) : affineProduct L b n = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (zeroExtend_of_zeroOnPositive (b i) hi _)
    have he (X : ℝ) := positiveAffinePrefixAverage_eq X L b ψ
    simp only [he, hp, mul_zero, prefixAverage, Finset.sum_const_zero, zero_div, tendsto_const_nhds]
  have hm (i : Fin k) : Multiplicative (b i) :=
    ((multiplicative_dichotomy (b i)).mp (hcop i)).resolve_right (fun hi => hz ⟨i, hi⟩)
  by_cases hd : ∃ i, ¬ Summable (radialPrimeLoss (b i))
  · obtain ⟨i, hi⟩ := hd
    exact cancel_of_radial_loss L b hb i (hm i) hi
  have hprime (i : Fin k) := prime_loss_summable (b i) (by
    by_contra hi
    exact hd ⟨i, hi⟩)
  let v : AffineRecords.Factors k :=
    ⟨hk, fun i => unitPhase (b i),
      fun i => AffineUnitPhase.unitPhase_completelyMultiplicative (b i) (hb i) (hm i),
      fun i => AffineUnitPhase.norm_unitPhase (b i) (hb i) (hm i)⟩
  let h : Fin k → ArithmeticSequence := fun i => forwardCoefficient (b i)
  have hf (i : Fin k) := AffineForward.forward_convolution (b i) (hb i) (hm i) (hprime i)
  have hex (i : Fin k) (n : ℕ) (hn : 0 < n) :
      b i n = ∑ d ∈ n.divisors, h i d * v.seq i (n / d) :=
    ((hf i).2.1 n hn).trans (AffineConvolutions.convolution_divisors (h i) (v.seq i) n hn)
  have hs (i : Fin k) : Summable (fun d : ℕ => ‖h i d‖ / (d : ℝ)) := by
    apply (summable_nat_add_iff 1).mp
    simpa only [Nat.cast_add, Nat.cast_one, h] using (hf i).2.2.2.2
  have hvC : C_s k (v.seq (AffineLogBridgeSpec.first v)) :=
    AffineLocalTransfer.affine_local_transfer k hk _ (hb _) (hm _) (hprime _) hC
  have hvCancel := unitForms v hvC L hdistinct
  intro ψ hψ
  apply (weighted_tendsto_iff_nat L b ψ).mpr
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨D, _, hD, herr⟩ := weighted_affine_truncation L b h v.seq hb
    v.completelyMultiplicative v.unit hex hs ψ hψ (ε / 2) (by positivity)
  let ψD : ArithmeticSequence := fun n =>
    ψ n * ∏ i, truncatedAffineCoefficient (L i) (h i) (v.seq i) (D i) n
  have hlim := (weighted_tendsto_iff_nat L v.seq ψD).mp (hvCancel ψD hD)
  filter_upwards [Metric.tendsto_nhds.mp hlim (ε / 2) (by positivity),
    eventually_ge_atTop (1 : ℕ)] with N hN hNpos
  have hdiff := (weighted_prefix_difference_le L b v.seq ψ ψD N).trans
    (herr N (Nat.zero_lt_of_lt hNpos))
  rw [dist_eq_norm] at hN ⊢
  calc
    _ ≤ ‖positiveAffinePrefixAverage (N : ℝ) L b ψ -
          positiveAffinePrefixAverage (N : ℝ) L v.seq ψD‖ +
        ‖positiveAffinePrefixAverage (N : ℝ) L v.seq ψD - 0‖ := norm_sub_le_norm_sub_add_norm_sub ..
    _ < ε := by linarith

end OrdinaryV89.AffineFixedOrder

theorem _root_.«OrdinaryV89».«AffineFixedOrder».«fixedOrder» : _root_.«OrdinaryV89».«AffineFixedOrderSpec».«fixedOrderStatement» :=
  @_root_.«OrdinaryV89».«AffineFixedOrder».«fixedOrder_conditional» (@_root_.«OrdinaryV89».«AffineUnitForms».«unitForms»)
