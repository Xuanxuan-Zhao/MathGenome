import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.C04_01
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.P1.C05NormExtension
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.P1.C05RealHahnBanach
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.P1.HahnBanach

open ExpandedFA.P1

namespace JointAnalysis.AN07.C04_01

theorem realExtension : C04_01Spec.RealExtension := by
  intro E _ _ M p hadd hhom
  refine real_hahn_banach M p ⟨hadd, ?_⟩
  intro t ht x
  rcases ht.eq_or_lt with h | h
  · subst t
    have hzero := hhom 2 (by norm_num) (0 : E)
    rw [smul_zero, two_mul] at hzero
    rw [zero_smul, zero_mul]
    exact (add_left_cancel (show p 0 + p 0 = p 0 + 0 by rw [← hzero, add_zero]))
  · exact hhom t h x

theorem seminormExtension : C04_01Spec.SeminormExtension := seminorm_hahn_banach

theorem normExtension : C04_01Spec.NormExtension :=
  C05NormExtension.norm_preserving_extension

theorem continuousExtension : C04_01Spec.ContinuousExtension := continuous_hahn_banach

theorem separatesPoints : C04_01Spec.SeparatesPoints := continuous_dual_separates_points

theorem normingTest : C04_01Spec.NormingTest := by
  intro 𝕜 E _ _ _ _ _ p hp x
  by_cases hx : x = 0
  · subst x
    exact ⟨0, by simp, fun y => by simp⟩
  let M := Submodule.span 𝕜 ({x} : Set E)
  let c := LinearEquiv.coord 𝕜 E x hx
  let f : M →ₗ[𝕜] 𝕜 := (p x : 𝕜) • c.toLinearMap
  have hf (m : M) : ‖f m‖ ≤ p m := by
    change ‖(p x : 𝕜) * c m‖ ≤ p (m : E)
    rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (show 0 ≤ p x by simp), mul_comm,
      ← map_smul_eq_mul, LinearEquiv.coord_apply_smul]
  obtain ⟨F, hext, hbound⟩ := seminormExtension 𝕜 E p M f hf
  have hcont : Continuous F := by
    refine continuous_of_continuousAt_zero F ?_
    rw [ContinuousAt, map_zero, tendsto_zero_iff_norm_tendsto_zero]
    have h := Seminorm.continuous_of_le (p := (normSeminorm 𝕜 𝕜).comp F) hp hbound
    simpa using! h.continuousAt (x := 0) |>.tendsto
  refine ⟨⟨F, hcont⟩, ?_, hbound⟩
  let m : M := ⟨x, Submodule.mem_span_singleton_self x⟩
  change F (m : E) = _
  rw [hext]
  change (p x : 𝕜) * c m = _
  rw [LinearEquiv.coord_self, mul_one]

end JointAnalysis.AN07.C04_01
