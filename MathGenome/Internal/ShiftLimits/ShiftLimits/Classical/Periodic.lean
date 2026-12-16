import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Classical.Periodic
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.PeriodicDerivative

open scoped BigOperators

namespace ShiftLimits.Classical.Periodic

open Specs.ShiftLimits.Classical.Periodic
open Specs.OrdinaryV89.FirstDifference

private theorem mem_integerSamples {Y : ℝ} {J : Set ℝ}
    (hJ : J ⊆ Set.Icc (Y / 2) (3 * Y)) (n : ℤ) :
    n ∈ integerSamples Y J ↔ (n : ℝ) ∈ J := by
  classical
  simp only [integerSamples, Finset.mem_filter, Finset.mem_Icc, Int.ceil_le, Int.le_floor]
  exact ⟨And.right, fun hn => ⟨hJ hn, hn⟩⟩

open _root_.Classical in
private theorem finsum_eq_sum_integerSamples {Y : ℝ} {J : Set ℝ}
    (hJ : J ⊆ Set.Icc (Y / 2) (3 * Y)) (f : ℤ → ℂ) :
    (∑ᶠ n : ℤ, if (n : ℝ) ∈ J then f n else 0) = ∑ n ∈ integerSamples Y J, f n := by
  rw [finsum_eq_sum_of_support_subset (s := integerSamples Y J)]
  · exact Finset.sum_congr rfl fun n hn => ite_eq_left ((mem_integerSamples hJ n).mp hn)
  · intro n hn
    apply (mem_integerSamples hJ n).mpr
    by_contra h
    exact hn (ite_eq_right h)

/-- The periodic exponential sum bound of Corollary 33.2. -/
theorem periodicWeights : PeriodicWeights := by
  classical
  intro B₀ α hB₀ hα hα₁
  obtain ⟨δ, K, hδ, hK, hbound⟩ :=
    OrdinaryV89.PeriodicDerivative.periodicDerivativeEstimate B₀ α hB₀ hα hα₁
  refine ⟨δ, K, hδ, hK, ?_⟩
  intro Y v r ξ J _ hr hrY hvlo hvhi hperiod hξ hJ hsub
  have h := hbound Y v r ξ J hr hrY hvlo hvhi hperiod hξ hJ.convex hsub
  rw [finsum_eq_sum_integerSamples hsub] at h
  simpa only [phase] using h

/-- Corollary 33.2 with an extra weight controlled by its supremum and variation. -/
theorem periodicWeightsWithVariation : PeriodicWeightsWithVariation := by
  classical
  intro B₀ α hB₀ hα hα₁
  obtain ⟨δ, K, hδ, hK, hbound⟩ :=
    OrdinaryV89.PeriodicDerivative.weightedPeriodicDerivativeEstimate B₀ α hB₀ hα hα₁
  refine ⟨δ, K, hδ, hK, ?_⟩
  intro Y v r ξ w J S V _ hr hrY hvlo hvhi hperiod hξ hJ hsub hS hV hw hvar
  have h := hbound Y v r ξ w J S V hr hrY hvlo hvhi hperiod hξ hJ.convex hsub hS hV hw hvar
  rw [finsum_eq_sum_integerSamples hsub] at h
  simpa only [phase] using h

end ShiftLimits.Classical.Periodic
