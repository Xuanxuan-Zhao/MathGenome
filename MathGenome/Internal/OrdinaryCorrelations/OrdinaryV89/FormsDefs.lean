import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.FormsDefs
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ArithDefs

open scoped BigOperators Topology
open Filter

namespace OrdinaryV89

namespace FormsDefs

noncomputable section

abbrev AffineForm := OrdinaryV89.AffineForm
abbrev AffineForm.eval := OrdinaryV89.AffineForm.eval
abbrev AffineForm.ratio := OrdinaryV89.AffineForm.ratio
abbrev affineProduct := @OrdinaryV89.affineProduct
abbrev MixedAffineFamily := OrdinaryV89.MixedAffineFamily
abbrev E := OrdinaryV89.E
abbrev positiveAffinePrefixAverage := @OrdinaryV89.positiveAffinePrefixAverage
abbrev WeightedAffineCancellation := @OrdinaryV89.WeightedAffineCancellation

end
end FormsDefs

theorem affineProduct_eq_zero_of_nonpositive : FormsDefsSpec.affineProductNonpositiveStatement := by
  intro k L f n i hi
  exact Finset.prod_eq_zero (Finset.mem_univ i) (zeroExtend_nonpositive _ _ hi)

theorem positiveAffinePrefixAverage_eq : FormsDefsSpec.positiveAffinePrefixAverageEqStatement := by
  intro k X L f ψ
  classical
  unfold positiveAffinePrefixAverage prefixAverage
  rw [Finset.sum_filter]
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  by_cases h : ∀ i, 0 < (L i).eval (n : ℤ)
  · rw [ite_eq_left h]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    exact (zeroExtend_positive _ _ (h i)).symm
  · obtain ⟨i, hi⟩ := not_forall.mp h
    rw [ite_eq_right h]
    change 0 = ψ n * affineProduct L f n
    rw [affineProduct_eq_zero_of_nonpositive L f _ i (le_of_not_gt hi), mul_zero]

/-- Ordinary prefix convergence is unchanged by allowing a real cutoff. -/
theorem prefixAverage_tendsto_iff_nat : FormsDefsSpec.prefixAverageTendstoIffNatStatement := by
  intro u
  constructor
  · intro h
    exact h.comp tendsto_natCast_atTop_atTop
  · intro h
    have hratio : Tendsto (fun X : ℝ => (⌊X⌋₊ : ℝ) / X) atTop (𝓝 (1 : ℝ)) :=
      tendsto_nat_floor_div_atTop
    have hcast := Complex.continuous_ofReal.continuousAt.tendsto.comp hratio
    rw [Complex.ofReal_one] at hcast
    have hmul := (h.comp (tendsto_nat_floor_atTop (α := ℝ))).mul hcast
    rw [zero_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
    change prefixAverage (⌊X⌋₊ : ℝ) u * (((⌊X⌋₊ : ℝ) / X : ℝ) : ℂ) =
      prefixAverage X u
    simp only [Complex.ofReal_div, prefixAverage, prefixIndices, Nat.floor_natCast]
    have hpos : 0 < ⌊X⌋₊ := Nat.floor_pos.mpr hX
    have hfloor : ((⌊X⌋₊ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
    rw [div_mul_div_comm, mul_comm _ (↑(⌊X⌋₊ : ℝ) : ℂ), mul_div_mul_left _ _ hfloor]

end OrdinaryV89
