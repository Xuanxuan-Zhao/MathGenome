import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.IndicatorRange
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.UnitVolume
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.PartIV.VectorRnFailure

open MeasureTheory Set
open ExpandedFA.PartIV.VectorRnFailureSpec ExpandedFA.PartIV.VectorRnFailure
open scoped symmDiff

namespace JointAnalysis.AN03.IndicatorRange
open UnitVolume

theorem borel : Specs.JointAnalysis.AN03.IndicatorRange.borel := by
  intro 𝕜 _
  obtain ⟨m, hm, hv, ha, hnc, _⟩ := counterexample 𝕜
  obtain ⟨hD, hs⟩ := dyadic_separation 𝕜
  refine ⟨m, indicator_apply 𝕜 m hm, ?_, hv, ha, ?_, hD, ?_, hnc⟩
  · intro A hA hd
    exact (m.m_iUnion hA hd).tendsto_sum_nat
  · intro A B hA hB
    rw [hm A, hm B]
    exact indicatorClass_distance (𝕜 := 𝕜) borelVolume A B hA hB
  · intro i j hij
    rw [hm, hm]
    exact hs i j hij

theorem completed : Specs.JointAnalysis.AN03.IndicatorRange.completed := by
  intro 𝕜 _
  let m := indicatorVectorMeasure (𝕜 := 𝕜) lebesgueVolume
  let D : ℕ → Set Completed := DyadicHalf
  have hD (n) : MeasurableSet (D n) :=
    extends_borel.1 _ (measurable_dyadicHalf n)
  have hd (A B : Set Completed) (hA : MeasurableSet A) (hB : MeasurableSet B) :
      dist (m A) (m B) = lebesgueVolume.real (A ∆ B) :=
    indicatorClass_distance (𝕜 := 𝕜) lebesgueVolume A B hA hB
  -- Completion preserves the mass of the original symmetric differences.
  have hs (i j : ℕ) (hij : i ≠ j) : dist (m (D i)) (m (D j)) = 1 / 2 := by
    rw [hd _ _ (hD i) (hD j)]
    exact real_dyadicHalf_symmDiff i j hij
  refine ⟨m, ?_, ?_, indicatorVectorMeasure_variation (𝕜 := 𝕜) lebesgueVolume,
    ?_, hd, fun n => ⟨hD n, volume_dyadicHalf n⟩, hs, ?_⟩
  · intro A hA
    simp only [m, indicatorVectorMeasure_apply, indicatorClass, dite_eq_left hA]
    exact indicatorConstLp_coeFn
  · intro A hA hdis
    exact (m.m_iUnion hA hdis).tendsto_sum_nat
  · intro A hA hz
    exact enorm_eq_zero.mp ((indicatorClass_enorm (𝕜 := 𝕜) lebesgueVolume A hA).trans hz)
  · intro hc
    obtain ⟨y, _, φ, hφ, hy⟩ := hc.tendsto_subseq
      (x := fun n => m (D n)) (fun n => subset_closure (mem_range_self (D n)))
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.mp hy.cauchySeq (1 / 2) (by norm_num)
    exact (hs _ _ (hφ (Nat.lt_succ_self N)).ne').not_lt (hN (N+1) (Nat.le_succ N))

end JointAnalysis.AN03.IndicatorRange
