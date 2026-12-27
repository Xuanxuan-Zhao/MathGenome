import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.C05_03
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.P1.FspaceOpenGraph

open ExpandedFA.P1

namespace JointAnalysis.AN07.C05_03

theorem general : C05_03Spec.General := by
  intro 𝕜 E F _ _ _ _ _ _ _ hE hF T
  have hop := FspaceOpenMapping.open_mapping 𝕜 E F hE hF T
  refine ⟨hop, ?_, ?_, FspaceOpenGraph.closed_graph 𝕜 E F hE hF T⟩
  · intro hc hb
    let e := LinearEquiv.ofBijective T hb
    exact (e.toEquiv.toHomeomorphOfContinuousOpen hc (hop hc hb.2)).symm.continuous
  · intro hc
    obtain ⟨_, _, hm, _⟩ := hF
    let := hm
    exact isClosed_eq continuous_snd (hc.comp continuous_fst)

theorem frechet : C05_03Spec.Frechet := by
  intro 𝕜 E F _ _ _ _ _ _ _ _ _ _ _ hE hF
  exact general 𝕜 E F hE.1 hF.1

private theorem banachFSpace (𝕜 E : Type*) [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [CompleteSpace E] : FSpace 𝕜 E := by
  refine ⟨inferInstance, inferInstance, inferInstance, ?_⟩
  unfold TranslationComplete
  rw [IsUniformAddGroup.rightUniformSpace_eq]
  infer_instance

theorem banach : C05_03Spec.Banach := by
  intro 𝕜 E F _ _ _ _ _ _ _
  exact general 𝕜 E F (banachFSpace 𝕜 E) (banachFSpace 𝕜 F)

end JointAnalysis.AN07.C05_03
