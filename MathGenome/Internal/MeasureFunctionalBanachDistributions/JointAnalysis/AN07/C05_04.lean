import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.C05_04
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.C05_03
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.C01_03

namespace JointAnalysis.AN07.C05_04

private theorem continuous_inverse {𝕜 E F : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
    (T : E →ₗ[𝕜] F) (hc : Continuous T) (hs : Function.Surjective T)
    (ho : IsOpenMap T) : Continuous (T.quotKerEquivOfSurjective hs).symm := by
  have hq : IsOpenQuotientMap T := ⟨hs, hc, ho⟩
  apply hq.continuous_comp_iff.mp
  have he : (T.quotKerEquivOfSurjective hs).symm ∘ T = (LinearMap.ker T).mkQ :=
    funext (T.quotKerEquivOfSurjective_symm_apply hs)
  rw [he]
  exact (LinearMap.ker T).continuous_mkQ

theorem quotient_homeomorphism : Spec.QuotientHomeomorphism := by
  intro 𝕜 E F _ _ _ _ _ _ _ hE hF T hc hs
  refine ⟨(LinearMap.ker T).isQuotientMap_mkQ.continuous_iff.mpr ?_,
    continuous_inverse T hc hs ((C05_03.general 𝕜 E F hE hF T).1 hc hs)⟩
  exact hc

theorem quotient_estimate : Spec.QuotientEstimate := by
  intro 𝕜 E F _ _ _ _ _ _ _ T hc hs
  let M := LinearMap.ker T
  let S : E →L[𝕜] F := ⟨T, hc⟩
  have : IsClosed (M : Set E) := S.isClosed_ker
  let U : F →L[𝕜] (E ⧸ M) :=
    ⟨(T.quotKerEquivOfSurjective hs).symm.toLinearMap,
      continuous_inverse T hc hs ((C05_03.banach 𝕜 E F T).1 hc hs)⟩
  obtain ⟨C, hC, hb⟩ := U.bound
  refine ⟨C, hC, fun x => ?_⟩
  have him : (fun z : E => ‖x + z‖) '' (M : Set E) =
      (fun z : E => ‖x - z‖) '' (M : Set E) := by
    ext r
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨-z, M.neg_mem hz, by simp⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨-z, M.neg_mem hz, by simp [sub_eq_add_neg]⟩
  have hu : U (T x) = M.mkQ x := T.quotKerEquivOfSurjective_symm_apply hs x
  rw [him, ← (C01_03.quotient_norm 𝕜 E M).1 x, ← hu]
  exact hb (T x)

end JointAnalysis.AN07.C05_04
