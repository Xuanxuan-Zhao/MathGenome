import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.ResidualMeans
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.MixedResidual
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

open Filter MeasureTheory
open scoped Topology

namespace ComplexShiftLimits.MixedResidual

open MixedResidualSpec

/-- The mixed form of (L) with fixed signed powers at distinct sites. -/
theorem factorizationPowers : factorizationPowersStatement :=
  residualPathMeanPowers

/-- The unpowered mixed form of (L). -/
theorem factorization : factorizationStatement := by
  intro k N a h hpos hN hdistinct hprime hdist
  simpa only [zpow_one] using
    factorizationPowers N a h (fun _ => 1) hpos hN hdistinct hprime hdist

/-- The scalar form of (L). -/
theorem shiftLimitIid : shiftLimitIidStatement :=
  residualShiftLimitIid

/-- A site-zero limit identifies every cluster point of the scalar path laws. -/
theorem shiftLimitOfMarginal : shiftLimitOfMarginalStatement := by
  intro a N ν hN hprime hdist hν
  refine ⟨hN, tendsto_nhds_of_unique_mapClusterPt ?_⟩
  intro μ hμ
  obtain ⟨s, hs, hsub⟩ := hμ.tendsto_subseq
  have hsTop : Tendsto s atTop atTop := hs.tendsto_atTop
  have hlim : ShiftSpec.IsShiftLimitAlong
      (fun j => ShiftSpec.extend (fun n => a (s j) (n : ℕ))) (N ∘ s) μ :=
    ⟨hN.comp hsTop, hsub⟩
  have hprime' : ShiftLimits.Phase.PrimeConvergence (a ∘ s) :=
    fun p hp => (hprime p hp).comp hsTop
  obtain ⟨C, hC⟩ := hdist
  have hdist' : ShiftLimits.Phase.BoundedPrimeDistance
      (fun j => (N (s j) : ℕ)) (a ∘ s) :=
    ⟨C, fun j => hC (s j)⟩
  have hμ₀ := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hsub
    (continuous_apply (0 : ℤ))
  have hmarginal : ShiftLimits.ProcessSpec.marginal 0 μ = ν :=
    tendsto_nhds_unique hμ₀ (hν.comp hsTop)
  rw [shiftLimitIid (a ∘ s) (N ∘ s) μ hprime' hdist' hlim, hmarginal]

end ComplexShiftLimits.MixedResidual
