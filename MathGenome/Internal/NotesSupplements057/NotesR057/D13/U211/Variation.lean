import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D13.U211.Variation
import MathGenome.Internal.ODEDynamics.D13Unified.Ch06.StateDerivative
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open D13Unified D13Unified.Ch06.StateDerivative
open Specs.D13Unified.Ch01.AutonomousParameters
open Set Filter NormedSpace
open scoped Topology

namespace NotesR057.D13.U211
universe u

/-- R057-D13-211. Differentiate the partial flow estimate at the equilibrium. -/
theorem variation : Specs.NotesR057.D13.U211.variationType.{u} := by
  intro E _ _ _ F hF h0 _ C α δ hC _ hδ hbound t ht
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨hforward, hzero⟩ := hbound 0 h0 (by simpa using hδ)
  have horbit (s : ℝ) (hs : 0 ≤ s) : flow F s 0 = 0 := by
    apply norm_le_zero_iff.mp
    simpa using hzero s hs
  let A := fderiv ℝ (autonomousEvalValue F) 0
  let Y := fun s : ℝ => exp (s • A)
  have hd (s : ℝ) : HasDerivAt Y (A * Y s) s :=
    hasDerivAt_exp_smul_const' A s
  have hc : Continuous Y := continuous_iff_continuousAt.mpr fun s => (hd s).continuousAt
  have hvar : IsVariation F 0 0 t Y := by
    refine ⟨hc.continuousOn, ?_⟩
    intro s hs
    have hEq : EqOn (fun r => (coefficient F 0 r).comp (Y r))
        (fun r => A * Y r) (uIcc 0 s) := by
      rw [uIcc_of_le hs.1]
      intro r hr
      simp only [coefficient, horbit r hr.1]
      rfl
    rw [intervalIntegral.integral_congr hEq,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r)
        ((continuous_const.mul hc).intervalIntegrable _ _)]
    have hinit : Y 0 = ContinuousLinearMap.id ℝ E := by
      simp only [Y, zero_smul, exp_zero]
      rfl
    rw [← hinit, add_sub_cancel]
  have hJ : Icc 0 t ⊆ (flowInterval F 0).carrier :=
    fun s hs => (hforward s hs.1).2
  have hder : HasFDerivAt (flow F t) (Y t) 0 :=
    state_derivative F hF 0 h0 0 t ⟨le_rfl, ht⟩ hJ Y hvar t ⟨ht, le_rfl⟩
  refine ⟨hder, fun v => ?_⟩
  have hop : ‖Y t‖ ≤ C * Real.exp (-α * t) := by
    apply hder.le_of_lip' (mul_nonneg hC.le (Real.exp_pos _).le)
    filter_upwards [F.isOpen_domain.mem_nhds h0, Metric.ball_mem_nhds (0 : E) hδ] with x hx hball
    rw [horbit t ht, sub_zero, sub_zero]
    exact (hbound x hx (by simpa [Metric.mem_ball] using hball)).2 t ht
  exact ((Y t).le_opNorm v).trans (mul_le_mul_of_nonneg_right hop (norm_nonneg v))

end NotesR057.D13.U211
