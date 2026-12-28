import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DOpenEmbed
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DOpenImmerse
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.C5_9

namespace JointTopology.GeneralPosition
open SmoothManifolds ModelData Topology Filter
universe u

theorem openStrongBounds_conditional
    (emb : openEmbeddingType.{u}) (imm : Contracts.openImmerseType.{u}) :
    openStrongBoundsType.{u} := by
  intro m a M _ _ S hb hm hnc
  refine ⟨?_, imm S hb hm hnc⟩
  obtain ⟨g, hg, hlocal⟩ := emb S hb hm hnc
  let e : (ℝ × SmoothManifolds.Euclidean (2*m-1)) ≃L[ℝ] SmoothManifolds.Euclidean (2*m) :=
    ContinuousLinearEquiv.ofFinrankEq (by
      simp [SmoothManifolds.Euclidean, ModelData.Euclidean, Module.finrank_prod]
      omega)
  refine ⟨e ∘ g, e.toHomeomorph.isEmbedding.comp hg, ?_⟩
  intro x
  obtain ⟨c, F, hx, hF, heq, hinj⟩ := hlocal x
  refine ⟨c, e ∘ F, hx, e.contDiff.contDiffAt.comp _ hF, ?_, ?_⟩
  · exact heq.mono fun y hy => congrArg e hy
  · have hd := (hF.differentiableAt (by simp)).hasFDerivAt
    rw [(e.hasFDerivAt.comp (c.val x).val hd).fderiv]
    exact e.injective.comp hinj

end JointTopology.GeneralPosition

section
universe manual_level0
theorem _root_.«JointTopology».«GeneralPosition».«openStrongBounds» : _root_.«JointTopology».«GeneralPosition».«openStrongBoundsType».{manual_level0} :=
  @_root_.«JointTopology».«GeneralPosition».«openStrongBounds_conditional».{manual_level0} (@_root_.«JointTopology».«GeneralPosition».«openEmbedding».{manual_level0}) (@_root_.«JointTopology».«Contracts».«openImmerse».{manual_level0})
end
