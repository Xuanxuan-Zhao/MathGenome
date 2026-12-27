import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.D02_01
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.C03_02
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.C03_03

namespace JointAnalysis.AN07.D02_01

open D02_01Spec

theorem projectiveLimit : ProjectiveLimit := by
  intro 𝕜 _ I _ _ _ E _ _ _ _ _ _ _ _ _ a _ _
  have closed : IsClosed (limit a : Set (∀ i, E i)) := by
    have eq : (limit a : Set (∀ i, E i)) =
        ⋂ i, ⋂ j, ⋂ h : i ≤ j, {x : ∀ k, E k | a i j h (x j) = x i} := by
      ext x
      simp only [Set.mem_iInter]
      rfl
    rw [eq]
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun h =>
      isClosed_eq ((a i j h).continuous.comp (continuous_apply j)) (continuous_apply i)
  refine ⟨closed, inferInstance, ⟨⟨inferInstance, inferInstance⟩, ?_⟩, ?_, ?_⟩
  · exact LocallyConvexSpace.induced ((limit a).subtype.restrictScalars ℝ)
  · intro hc
    exact C03_02.closedSubspaceComplete 𝕜 _ (limit a) closed
      (C03_03.productComplete 𝕜 I E hc)
  · intro F _ _ _ _ _ _ g hg
    have mem (x : F) : ContinuousLinearMap.pi g x ∈ limit a := by
      intro i j h
      exact DFunLike.congr_fun (hg i j h) x
    refine ⟨(ContinuousLinearMap.pi g).codRestrict (limit a) mem, fun i => ?_, ?_⟩
    · exact ContinuousLinearMap.ext fun _ => rfl
    · intro f hf
      apply ContinuousLinearMap.ext
      intro x
      apply Subtype.ext
      funext i
      exact DFunLike.congr_fun (hf i) x

end JointAnalysis.AN07.D02_01
