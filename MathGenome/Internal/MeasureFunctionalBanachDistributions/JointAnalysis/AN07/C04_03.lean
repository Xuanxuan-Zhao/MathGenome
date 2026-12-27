import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.C04_03
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.WeakModels
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.P1.C12InitialProperties

namespace JointAnalysis.AN07.C04_03

open ExpandedFA.P1.C12InitialProperties Filter
open scoped Topology
universe u v w z

private theorem side (𝕜 : Type u) (E : Type v) (F : Type w) [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]
    (B : F →ₗ[𝕜] E →ₗ[𝕜] 𝕜) (hF : B.SeparatingLeft) (hE : B.SeparatingRight) :
    Spec.Side.{u,v,w,z} 𝕜 E F B := by
  obtain ⟨ht, hc, ha, hs, hd⟩ := pairing_initial_properties 𝕜 E F B hE
  refine ⟨ht, hc, ha, hs, WeakModels.finiteBasis 𝕜 E F B, ?_, ?_⟩
  · intro g
    have hinj := LinearMap.ker_eq_bot.mp (LinearMap.separatingLeft_iff_ker_eq_bot.mp hF)
    rw [hd g]
    change g ∈ Submodule.span 𝕜 (LinearMap.range B : Set (E →ₗ[𝕜] 𝕜)) ↔ _
    rw [Submodule.span_eq]
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨y, hy, fun y' hy' => hinj (hy'.trans hy.symm)⟩
    · rintro ⟨y, hy, _⟩
      exact ⟨y, hy⟩
  · intro ι l a x
    have hinj := LinearMap.ker_eq_bot.mp (LinearMap.separatingRight_iff_flip_ker_eq_bot.mp hE)
    change Tendsto a l (@nhds (WeakBilin B.flip) (TopologicalSpace.induced id
      (WeakBilin.instTopologicalSpace B.flip)) x) ↔ _
    rw [induced_id]
    exact WeakBilin.tendsto_iff_forall_eval_tendsto B.flip (l := l) (f := a) (x := x) hinj

theorem weakDualPair : Spec.weakDualPair.{u,v,w,z} := by
  intro 𝕜 E F _ _ _ _ _ B hF hE
  exact ⟨side 𝕜 E F B hF hE, side 𝕜 F E B.flip hE hF⟩

end JointAnalysis.AN07.C04_03
