import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.TVS
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.P1.TvsDefinitions
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.P1.TvsMetrization

open ExpandedFA.P1

namespace JointAnalysis.AN07.TVS

abbrev tvs : TVSSpec.tvsType := @ExpandedFA.P1.TVS
abbrev lcs : TVSSpec.lcsType := @LCS
abbrev balanced : TVSSpec.balancedType := fun 𝕜 _ _ _ _ => Balanced 𝕜
abbrev absolutelyConvex : TVSSpec.absoluteType := @AbsolutelyConvex
abbrev absorbing : TVSSpec.absorbingType := @Absorbing
abbrev bounded : TVSSpec.boundedType := @Bounded
abbrev cauchyNet : TVSSpec.cauchyNetType := @CauchyNet
abbrev translationComplete : TVSSpec.completeType := @TranslationComplete
abbrev fSpace : TVSSpec.fSpaceType := @FSpace
abbrev frechetSpace : TVSSpec.frechetSpaceType := @FrechetSpace

noncomputable abbrev minkowskiGauge : TVSSpec.gaugeType := @gauge
abbrev scalarSeminorm : TVSSpec.seminormType := fun 𝕜 E _ _ _ => Seminorm 𝕜 E
abbrev definingFamily : TVSSpec.definingType := fun {_ _ _} _ _ _ _ p => WithSeminorms p

theorem jointContinuity : TVSSpec.JointContinuity := tvs_iff_joint_continuity
theorem localConvexity : TVSSpec.LocalConvexity := lcs_iff_convex_zero_basis
theorem translationUniformity : TVSSpec.TranslationUniformity := translation_uniformity
theorem cauchyNets : TVSSpec.CauchyNets := cauchy_net_iff_differences
theorem completeNets : TVSSpec.CompleteNets := complete_cauchy_nets_converge
theorem completeNetsIff : TVSSpec.CompleteNetsIff := complete_iff_cauchy_nets

theorem linearContinuity : TVSSpec.LinearContinuity := by
  intro 𝕜 E F _ _ _ _ _ _ _ hE hF f hf
  let := hE.1
  let := hF.1
  exact continuous_of_continuousAt_zero f hf

theorem invariantMetric : TVSSpec.InvariantMetric := by
  intro 𝕜 E _ _ _ t _ _ h
  let := h.1
  obtain ⟨m, ht, hd, _⟩ := tvs_exists_balanced_invariant_metric 𝕜 E h inferInstance
  let : MetricSpace E := m.replaceTopology ht.symm
  let : NormedAddCommGroup E :=
    { ‹AddCommGroup E›, ‹MetricSpace E› with
      norm := fun x => dist x 0
      dist_eq := by
        intro x y
        change dist x y = dist (-x + y) 0
        rw [← hd x y (-x), add_neg_cancel, add_comm y, dist_comm] }
  exact ⟨‹MetricSpace E›, IsUniformAddGroup.rightUniformSpace_eq.symm, hd⟩

end JointAnalysis.AN07.TVS
