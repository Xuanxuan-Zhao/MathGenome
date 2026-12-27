import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.C01_01
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.P1.C03OperatorNorm

namespace JointAnalysis.AN07.C01_01

/-- Boundedness of a linear map in AN07-C01-01. -/
def Bounded : Spec.BoundedType :=
  fun _ _ _ _ _ _ _ _ T => ∃ C : ℝ, ∀ x, ‖T x‖ ≤ C * ‖x‖

theorem norm_laws : Spec.NormLaws := by
  intro 𝕜 E _ _ _ x y a
  exact ⟨norm_nonneg x, norm_add_le x y, norm_smul a x, norm_eq_zero, dist_eq_norm x y⟩

theorem banach_criterion : Spec.BanachCriterion := by
  intro 𝕜 E _ _ _
  exact completeSpace_iff_isComplete_univ

theorem bounded_criterion : Spec.BoundedCriterion := by
  intro 𝕜 E F _ _ _ _ _ T
  change (Bounded 𝕜 E F T ↔ Continuous T) ∧ _
  refine ⟨⟨?_, ?_⟩, ⟨?_, fun h => h.continuousAt⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨C, hC⟩
    exact (T.mkContinuous C hC).continuous
  · intro h
    let S : E →L[𝕜] F := ⟨T, h⟩
    exact ⟨‖S‖, S.le_opNorm⟩
  · exact continuous_of_continuousAt_zero T
  · exact fun h => ⟨⟨T, h⟩, rfl⟩
  · rintro ⟨S, rfl⟩
    exact S.continuous

theorem operator_norm : Spec.OperatorNorm := by
  intro 𝕜 E F _ _ _ _ _ T
  exact ⟨T.lipschitzWith, ExpandedFA.P1.C03OperatorNorm.operator_norm_supremum 𝕜 E F T⟩

end JointAnalysis.AN07.C01_01
