import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.Mackey
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.WeakModels

namespace JointAnalysis.AN07.Mackey

open ExpandedFA.P1.C12DualPairSpec
noncomputable section
universe u v w

variable {𝕜 : Type u} {E : Type v} {F : Type w} [RCLike 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]

abbrev Disk (B : F →ₗ[𝕜] E →ₗ[𝕜] 𝕜) := Spec.DiskValue B

def family (B : F →ₗ[𝕜] E →ₗ[𝕜] 𝕜) : SeminormFamily 𝕜 E (Disk B) :=
  Spec.familyValue B

@[instance_reducible] def tau (B : F →ₗ[𝕜] E →ₗ[𝕜] 𝕜) : TopologicalSpace E :=
  Spec.tauValue B

theorem bounded (B : F →ₗ[𝕜] E →ₗ[𝕜] 𝕜) (K : Disk B) (x : E) :
    BddAbove (Set.range fun f : K.val => ‖B f.val x‖) := by
  let : TopologicalSpace F := DualPairTopologyValue 𝕜 F E B.flip
  have hc : Continuous (fun f : F => B f x) := by
    apply continuous_iff_le_induced.mpr
    exact (WeakModels.initial 𝕜 F E B.flip).le.trans (iInf_le _ x)
  have hk : IsCompact K.val := K.property.2.2.2
  simpa only [Set.image_eq_range] using hk.bddAbove_image hc.norm.continuousOn

/-- Pointwise boundedness makes the supremum in bundled seminorms
agree with the real supremum at every vector. -/
theorem family_apply (B : F →ₗ[𝕜] E →ₗ[𝕜] 𝕜) (K : Disk B) (x : E) :
    family B K x = ⨆ f : K.val, ‖B f.val x‖ := by
  let p : K.val → Seminorm 𝕜 E := fun f => (normSeminorm 𝕜 𝕜).comp (B f.val)
  have hp : BddAbove (Set.range p) :=
    Seminorm.bddAbove_range_iff.mpr (fun y => bounded B K y)
  exact Seminorm.iSup_apply hp

theorem generated (B : F →ₗ[𝕜] E →ₗ[𝕜] 𝕜) :
    letI := tau B
    WithSeminorms (family B) := by
  let : TopologicalSpace E := tau B
  exact ⟨rfl⟩

end
end JointAnalysis.AN07.Mackey
