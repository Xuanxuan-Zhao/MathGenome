import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.DiagonalLCS
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.Links
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.C02_01

noncomputable section
namespace JointAnalysis.AN07.DiagonalLCS
open ExpandedFA.P1 Links Topology TopologicalSpace

variable (𝕜 E : Type*) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [t : TopologicalSpace E] [T2Space E]

def diag := LinearMap.pi (fun p : {p : Seminorm 𝕜 E // Continuous p} => j p.val)

theorem embedding (h : LCS 𝕜 E) : IsEmbedding (diag 𝕜 E) := by
  apply IsInducing.isEmbedding
  constructor
  let I := {p : Seminorm 𝕜 E // Continuous p}
  let F := fun p : I => B p.val
  change t = induced (diag 𝕜 E) (⨅ p : I, induced (fun y : ∀ i, F i => y p) inferInstance)
  refine (C02_01.converse 𝕜 E h).1.topologicalSpace_eq_iInf.trans ?_
  rw [induced_iInf]
  refine iInf_congr fun p => ?_
  rw [induced_compose]
  have hj := (j p.val).withSeminorms_induced (norm_withSeminorms 𝕜 (B p.val))
  have he : (SeminormFamily.comp (fun _ : Unit => normSeminorm 𝕜 (B p.val)) (j p.val)) =
      (fun _ : Unit => p.val) := by
    ext i x
    exact norm_j p.val x
  rw [he] at hj
  have ht := WithSeminorms.topologicalSpace_eq_iInf (t := induced (j p.val) inferInstance) hj
  rw [iInf_const] at ht
  exact ht.symm

theorem closed_range (h : LCS 𝕜 E) :
    letI := h.1.1
    TranslationComplete E → IsClosed (Set.range (diag 𝕜 E)) := by
  let := h.1.1
  let := IsTopologicalAddGroup.rightUniformSpace E
  let : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  intro hc
  let : CompleteSpace E := hc
  exact (AddMonoidHom.isUniformInducing_of_isInducing
    (embedding 𝕜 E h).isInducing).isComplete_range.isClosed

theorem diagonal : Spec.Diagonal := by
  intro K X _ _ _ _ _ _ _ h
  exact ⟨fun p => NullQuotient.existsNormedCopy p, embedding K X h, closed_range K X h⟩

end JointAnalysis.AN07.DiagonalLCS
