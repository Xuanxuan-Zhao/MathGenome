import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.KadecUnits
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.C01_01
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.C01_05
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.LpModuli
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.P1.C14MilmanPettis
import Mathlib.MeasureTheory.Measure.SeparableMeasure

open MeasureTheory Filter Topology TopologicalSpace ExpandedFA.P1
open scoped unitInterval

namespace JointAnalysis.AN08.Kadec

private theorem dual_separable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [SeparableSpace E]
    (h : Moduli.Spec.UniformlyConvexValue ℝ E) : SeparableSpace (E →L[ℝ] ℝ) := by
  have hr := C14MilmanPettis.milman_pettis ℝ E h
  have hc := (C01_01.goldstine_and_reflexive_ball.2.1 ℝ E).mp hr
  apply (C01_05.ball ℝ E).mp
  apply C01_05.compact ℝ E (Metric.closedBall (0 : E) 1)
  simpa only [Metric.closedBall, dist_zero_right] using hc

private theorem unit_kernel {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Y : Submodule ℝ E) (hi : ¬ FiniteDimensional ℝ Y)
    (d : ℕ → E →L[ℝ] ℝ) (n : ℕ) :
    ∃ x : E, x ∈ Y ∧ ‖x‖ = 1 ∧ ∀ j < n, d j x = 0 := by
  let T : Y →ₗ[ℝ] (Fin n → ℝ) :=
    LinearMap.pi fun j => (d j).toLinearMap.comp Y.subtype
  have hn : ¬ Function.Injective T := fun h => hi (FiniteDimensional.of_injective T h)
  rw [injective_iff_map_eq_zero] at hn
  push Not at hn
  obtain ⟨x, hx, hne⟩ := hn
  have hx' : (x : E) ≠ 0 := fun e => hne (Subtype.ext e)
  refine ⟨‖(x : E)‖⁻¹ • (x : E), Y.smul_mem _ x.property, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx')]
  · intro j hj
    have hz : d j x = 0 := congrFun hx ⟨j,hj⟩
    rw [map_smul, hz, smul_zero]

theorem weaklyNullUnits : Spec.weaklyNullUnits := by
  intro p hp E Y _ hi
  have : Fact (1 ≤ ENNReal.ofReal p) :=
    ⟨by simpa using ENNReal.ofReal_le_ofReal (show 1 ≤ p by linarith)⟩
  have : Fact (ENNReal.ofReal p ≠ ⊤) := ⟨ENNReal.ofReal_ne_top⟩
  have : SeparableSpace (E →L[ℝ] ℝ) :=
    dual_separable E (Moduli.lp_moduli ℝ (volume : Measure I) p (by linarith)).1
  let d := denseSeq (E →L[ℝ] ℝ)
  choose f hf hu hk using unit_kernel Y hi d
  refine ⟨f, hf, hu, fun φ => Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  obtain ⟨j,hj⟩ := Metric.denseRange_iff.mp (denseRange_denseSeq (E →L[ℝ] ℝ)) φ ε hε
  filter_upwards [eventually_gt_atTop j] with n hn
  have he := (φ - d j).le_opNorm (f n)
  rw [sub_apply, hk n j hn, sub_zero, hu, mul_one] at he
  rw [dist_zero_right]
  exact he.trans_lt (by rwa [dist_eq_norm] at hj)

end JointAnalysis.AN08.Kadec
