import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Coding.Radial
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineRadialLoss

open scoped BigOperators Topology
open Filter OrdinaryV89

namespace ShiftLimits.Coding.Radial

theorem majorant_bound_periodic : RadialSpec.majorantBoundPeriodic :=
  AffineRadialLoss.majorant_bound_periodic

theorem periodicMean : RadialSpec.periodicMean :=
  AffineRadialLoss.periodicMean

theorem meanVanishes : RadialSpec.meanVanishes :=
  AffineRadialLoss.meanVanishes

theorem absoluteMean : RadialSpec.absoluteMean :=
  AffineRadialLoss.absoluteMean

theorem affineAbsoluteMean : RadialSpec.affineAbsoluteMean :=
  AffineRadialLoss.affineAbsoluteMean

private theorem norm_affineProduct_le_factor {k : ℕ} (L : Fin k → AffineForm)
    (f : Fin k → ArithmeticSequence) (hf : ∀ i, OneBounded (f i)) (j : Fin k) (n : ℤ) :
    ‖affineProduct L f n‖ ≤ ‖zeroExtend (f j) ((L j).eval n)‖ := by
  let g (i : Fin k) := zeroExtend (f i) ((L i).eval n)
  change ‖∏ i, g i‖ ≤ ‖g j‖
  rw [← Finset.prod_erase_mul Finset.univ g (Finset.mem_univ j), norm_mul]
  have hg : ‖∏ i ∈ Finset.univ.erase j, g i‖ ≤ 1 :=
    (Finset.norm_prod_le _ _).trans <|
      Finset.prod_le_one₀ (fun i _ => norm_nonneg (g i))
        (fun i _ => zeroExtend_mem_K (f i) (hf i) ((L i).eval n))
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hg (norm_nonneg (g j))

theorem weightedAffineCancellation : RadialSpec.weightedAffineCancellation := by
  intro k L f j hf hm hd ψ C hC hψ
  let u : ArithmeticSequence := fun n => ψ n * affineProduct L f n
  have havg (X : ℝ) : positiveAffinePrefixAverage X L f ψ = prefixAverage X u :=
    positiveAffinePrefixAverage_eq X L f ψ
  simp_rw [havg]
  apply (prefixAverage_tendsto_iff_nat u).2
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hlim := (affineAbsoluteMean (f j) (hf j) hm hd (L j)).const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [mul_zero] using hlim) (fun _ => norm_nonneg _) ?_
  intro N
  simp only [prefixAverage, prefixIndices, Nat.floor_natCast, Complex.ofReal_natCast, norm_div,
    Complex.norm_natCast, radialPrefixAverage]
  rw [← mul_div_assoc, Finset.mul_sum]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
  have hn_pos : 0 < n := (Finset.mem_Icc.mp hn).1
  rw [show u n = ψ n * affineProduct L f n from rfl, norm_mul]
  exact mul_le_mul (hψ n hn_pos) (norm_affineProduct_le_factor L f hf j n)
    (norm_nonneg _) hC

theorem boundedPeriodicAffineCancellation : RadialSpec.boundedPeriodicAffineCancellation := by
  intro k L f j hf hm hd ψ hψ
  obtain ⟨C, hC, hbound⟩ := hψ.1
  exact weightedAffineCancellation L f j hf hm hd ψ C hC hbound

end ShiftLimits.Coding.Radial
