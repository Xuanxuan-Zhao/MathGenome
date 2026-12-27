import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.C05_01
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.TVS
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.P1.C07Baire

open ExpandedFA.P1.C07Baire

namespace JointAnalysis.AN07.C05_01

theorem denseIntersection : C05_01Spec.DenseIntersection := by
  intro X _ _ ι _ G ho hd
  let := baireSpace_of_completeMetric X
  exact dense_iInter_of_isOpen ho hd

theorem closedCover : C05_01Spec.ClosedCover :=
  @exists_nonempty_interior_of_closed_cover

theorem fSpaceBaire : C05_01Spec.FSpaceBaire := by
  intro 𝕜 E _ _ _ t h
  obtain ⟨ha, hs, hm, hc⟩ := h
  obtain ⟨m, hu, _⟩ := TVS.invariantMetric 𝕜 E ⟨ha, hs⟩
  -- The metric and the translation uniformity give the same completeness
  -- predicate and induce the same topology.
  have hcomplete : @CompleteSpace E m.toUniformSpace := by
    rw [hu]
    exact hc
  have hb := @baireSpace_of_completeMetric E m hcomplete
  change @BaireSpace E m.toUniformSpace.toTopologicalSpace at hb
  rw [hu] at hb
  exact hb

end JointAnalysis.AN07.C05_01
