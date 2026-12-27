import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.BilinearCompletion
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.C01_02

namespace JointAnalysis.AN07.BilinearCompletion

theorem extension : Spec.Extension := by
  intro 𝕜 V W X Y _ _ _ _ _ _ _ _ _ i j hi hj B hB
  have h : ∀ v w, ‖B v w‖ ≤ 1 * ‖v‖ * ‖w‖ := by
    simpa only [one_mul] using hB
  -- Each dual is complete even if the space on which it acts is not.
  obtain ⟨S, hS, nS, _⟩ := C01_02.extension 𝕜 V X (W →L[𝕜] 𝕜) i hi (B.mkContinuous₂ 1 h)
  obtain ⟨T, hT, nT, _⟩ := C01_02.extension 𝕜 W Y (X →L[𝕜] 𝕜) j hj S.flip
  refine ⟨T.flip, ?_, ?_⟩
  · intro v w
    calc
      T.flip (i v) (j w) = (T.comp j.toContinuousLinearMap) w (i v) := rfl
      _ = (S.comp i.toContinuousLinearMap) v w := by rw [hT]; rfl
      _ = B v w := by rw [hS]; rfl
  · intro x y
    have hn : ‖T.flip‖ ≤ 1 := by
      rw [ContinuousLinearMap.opNorm_flip, nT, ContinuousLinearMap.opNorm_flip, nS]
      exact B.mkContinuous₂_norm_le zero_le_one h
    exact (T.flip.le_opNorm₂ x y).trans
      (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hn (norm_nonneg x)).trans_eq
        (one_mul ‖x‖)) (norm_nonneg y))

end JointAnalysis.AN07.BilinearCompletion
