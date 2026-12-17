import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Shift
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.ResidualMeans
import MathGenome.Internal.ShiftLimits.ShiftLimits.Mixing.MixedIid

open Filter
open scoped BigOperators Topology

namespace ComplexShiftLimits

open ResidualMeansSpec
open ShiftLimits ShiftLimits.Mixing

/-- Factorization of the mixed residual means at distinct fixed shifts. -/
theorem residualMeanFactorization : residualMeanFactorizationStatement := by
  intro k N a h hpos hN hdistinct hprime hdist
  have hmix := (show MixedMeanSpec.mixedMean from MixedIid.mixedShiftIndependence.1)
  simpa only [ExcessSpec.excess, ShiftLimits.Phase.mixedShiftAverage,
    ShiftLimits.Phase.mean, ShiftLimits.Phase.toArithmeticSequence] using
    hmix N a h hpos hN hdistinct hprime hdist

/-- Factorization still holds when fixed signed powers are taken at each site. -/
theorem residualMeanPowers : residualMeanPowersStatement := by
  intro k N a h e hpos hN hdistinct hprime hdist
  have hmix := (show MixedMeanSpec.mixedMeanPowers from MixedIid.mixedShiftIndependence.2.1)
  simpa only [ExcessSpec.excess, ShiftLimits.Phase.mixedShiftAverage,
    ShiftLimits.Phase.mean, ShiftLimits.Phase.toArithmeticSequence] using
    hmix N a h e hpos hN hdistinct hprime hdist

/-- The endpoint discrepancy from the path convention tends to zero. -/
theorem residualPathMeanPowers : residualPathMeanPowersStatement := by
  intro k N a h e hpos hN hdistinct hprime hdist
  refine (residualMeanPowers N a h e hpos hN hdistinct hprime hdist).congr_dist ?_
  have hbound : Tendsto (fun j => (2 * ((∑ i, (-h i).toNat : ℕ) : ℝ)) / (N j : ℝ))
      atTop (𝓝 0) := (tendsto_const_div_atTop_nhds_zero_nat _).comp hN
  refine squeeze_zero (fun _ => dist_nonneg) (fun j => ?_) hbound
  rw [dist_eq_norm, sub_sub_sub_cancel_right]
  simpa only [
    ShiftEndpoints.centeredAverage_zero, ShiftEndpointSpec.pathAverage,
    ShiftEndpointSpec.signedMean, ShiftLimits.Phase.mixedShiftAverage,
    ShiftLimits.Phase.mean, sub_zero, norm_zero, add_zero, Finset.prod_const_one,
    mul_one] using
    ShiftEndpoints.norm_centeredAverage_sub_pathAverage_le (N j) (a j) h e (fun _ => 0)

/-- Any weak shift limit of a single residual row sequence is iid with its
own one-site law. -/
theorem residualShiftLimitIid : residualShiftLimitIidStatement := by
  intro a N μ hprime hdist hlim
  have hext : (fun j => ShiftSpec.extend (fun n => a j (n : ℕ))) =
      (fun j => (a j).circleExtend) := funext fun j => phaseExtension (a j)
  rw [hext] at hlim
  exact (show MixedIidSpec.iidShiftLimit from MixedIid.mixedShiftIndependence.2.2)
    a N μ hprime hdist hlim

end ComplexShiftLimits
