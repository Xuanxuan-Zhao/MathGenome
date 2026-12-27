import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.D04_04
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.PartIV.PeriodicDistributions

open ExpandedFA.PartIV.Periodic

namespace JointAnalysis.AN07.D04_04

theorem smoothTopology : D04_04Spec.smoothTopology := by
  intro a
  obtain ⟨_, hm, hc, ha, hs, hl⟩ := smooth_topology_properties ℂ a
  refine ⟨⟨⟨ha, hs, hm, ?_⟩, hl⟩, fun _ _ h => smoothPartialSeminorm_mono h,
    smooth_partial_topology ℂ a⟩
  unfold ExpandedFA.P1.TranslationComplete
  rw [IsUniformAddGroup.rightUniformSpace_eq]
  exact hc

theorem fourierExpansion : D04_04Spec.fourierExpansion := by
  intro a h
  refine ⟨testFourierCoeff_eq_native h, ?_⟩
  apply (Equiv.neg (Lattice a)).hasSum_iff.mp
  refine smooth_expansion_of_weighted ?_ h
  intro φ N
  obtain ⟨_, _, he⟩ := weighted_estimate a N
  exact (he φ).1

theorem torusDual : D04_04Spec.torusDual := by
  intro a c hc
  obtain ⟨u, ⟨hu, hsum⟩, _⟩ := converse a c hc
  refine ⟨u, hu, ?_, hsum⟩
  intro v hv
  exact uniqueness a v u (funext fun n => (hv n).trans (hu n).symm)

end JointAnalysis.AN07.D04_04
