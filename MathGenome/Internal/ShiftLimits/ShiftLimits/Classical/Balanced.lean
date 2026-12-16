import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Classical.Balanced
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.BalancedCycle

open OrdinaryV89

namespace ShiftLimits.Classical
namespace Balanced

theorem balanced_tests : BalancedSpec.balancedTestsStatement := by
  intro b hb hmul
  obtain ⟨eBalanced, balancedB, _, _, _⟩ := BalancedCycle.balancedCycle b hb hmul
  exact ⟨eBalanced.trans balancedB, eBalanced,
    fun hreal => eBalanced.trans (balancedCorrelations_iff_evenOrder_of_real b hreal)⟩

theorem cube_prefix_bound : BalancedSpec.cubePrefixBoundStatement :=
  OrdinaryV89.cube_prefix_bound

theorem local_cube_subdivision : BalancedSpec.localCubeSubdivisionStatement := by
  intro s hs
  obtain ⟨C, hC, hsub⟩ := OrdinaryV89.local_cube_subdivision s hs
  refine ⟨C, hC, fun b hb m H n hm hmH hn => ?_⟩
  simpa only [mul_add, mul_one, add_comm] using hsub b hb m H n hm hmH hn

theorem dyadic_cube_power_limsup : BalancedSpec.dyadicCubePowerLimsupStatement :=
  OrdinaryV89.dyadic_cube_power_limsup

theorem b_to_u : BalancedSpec.balancedImpliesOrdinaryStatement :=
  OrdinaryV89.b_to_u

end Balanced
end ShiftLimits.Classical
