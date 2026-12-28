import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.C02_03
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.CycleDefs
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch08.SphereResidueSum

namespace FourVolumeAnalysis.AN04.C02_03
open D12Complex

theorem cycleResidueFormula : Specs.FourVolumeAnalysis.AN04.C02_03.cycleResidueFormula := by
  intro Ω A f Γ hΩ hsub hclosed hdisc hf htrace hindex
  obtain ⟨s, hs, hint⟩ := ResidueCycle.residue_theorem Ω A f Γ hΩ hsub hclosed hdisc hf
    (fun _ hx => (htrace hx).1) (Set.disjoint_left.mpr fun _ hx => (htrace hx).2) hindex
  refine ⟨s, hs, ?_, ?_⟩
  · intro a ha hout
    have hz : Γ.index a = 0 := by
      by_contra h
      exact hout ((hs a).mpr ⟨ha, h⟩)
    rw [hz, zero_mul]
  · have hne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    rw [hint, inv_mul_cancel_left₀ hne]

theorem sphereResidueSum : Specs.FourVolumeAnalysis.AN04.C02_03.sphereResidueSum := by
  intro f hf
  obtain ⟨s, hs, hsum⟩ := SphereResidueSum.total_residue_zero f hf
  exact ⟨s, hs, fun p hp => SphereResidueSum.residue_zero_off_poles f hf p
    (fun h => hp ((hs p).mpr h)), hsum⟩

end FourVolumeAnalysis.AN04.C02_03
