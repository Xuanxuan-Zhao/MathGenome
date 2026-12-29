import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.PeriodicFrame
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.RealSquareLog
import MathGenome.Internal.ODEDynamics.D13Unified.Ch08.Floquet
import MathGenome.Internal.ODEDynamics.D13Unified.Ch08.RealFloquetCounterexample

open D13Unified.Ch07 D13Unified.Ch07.EvolutionMatrix
open D13Unified.Ch08 D13Unified.Ch08.Monodromy
open scoped Matrix.Norms.Operator

namespace FourVolumes.EQ02.PeriodicFrame

theorem transport : Specs.FourVolumes.EQ02.PeriodicFrame.transport := by
  intro 𝕂 _ n A T hA hT hp
  exact ⟨evolution_periodic A hA T hp, fun s =>
    ⟨(principal_properties 𝕂 n A hA).2 s, conjugacy 𝕂 n A T hA hT hp s⟩⟩

theorem complexFrame : Specs.FourVolumes.EQ02.PeriodicFrame.complexFrame := by
  intro n A T hA hT hp
  obtain ⟨B, P, hc, hu, hper, _, he, _⟩ := Floquet.representation n A T hA hT hp
  exact ⟨B, P, hc, hu, hper, he⟩

theorem realFrame : Specs.FourVolumes.EQ02.PeriodicFrame.realFrame := by
  intro n A T hA hT hp
  have hu : ∀ t, IsUnit (principalMatrix A t) := (principal_properties ℝ n A hA).2
  obtain ⟨L, hL⟩ := exists_real_log_sq (principalMatrix A T) (hu T)
  let B := (2 * T)⁻¹ • L
  have hB : matrixExp B (2 * T) = monodromy A (2 * T) := by
    have hs : (2 * T) • B = L := by
      unfold B
      exact smul_inv_smul₀ (by positivity) L
    rw [matrixExp, hs, hL, sq]
    change principalMatrix A T * monodromy A T = principalMatrix A (2 * T)
    rw [two_mul, principal_period A hA T hp T]
  have hp2 : Function.Periodic A (2 * T) := by
    rw [two_mul]
    exact hp.add_period hp
  let P := fun t => principalMatrix A t * matrixExp B (-t)
  have hX : ContDiff ℝ 1 (principalMatrix A) :=
    contDiffOn_univ.mp (contDiffOn_U wholeTime A 0 (wholeTime_mem 0) hA.continuousOn)
  have hE : ContDiff ℝ 1 (matrixExp B) := (matrixExp_smooth B).of_le (by simp)
  have cancel (t : ℝ) : matrixExp B (-t) * matrixExp B t = 1 := by
    rw [← matrixExp_add_time, neg_add_cancel, matrixExp_zero]
  refine ⟨B, P, hX.mul (hE.comp contDiff_neg), ?_, ?_, ?_⟩
  · intro t
    apply (hu t).mul
    exact ⟨⟨_, matrixExp B t, cancel t, by simpa using cancel (-t)⟩, rfl⟩
  · intro t
    unfold P
    rw [principal_period A hA _ hp2 t, ← hB, neg_add_rev,
      mul_assoc, ← matrixExp_add_time, add_neg_cancel_left]
  · intro t
    change principalMatrix A t = (principalMatrix A t * matrixExp B (-t)) * matrixExp B t
    rw [mul_assoc, cancel, mul_one]

open RealFloquetCounterexample in
theorem obstruction : Specs.FourVolumes.EQ02.PeriodicFrame.obstruction := by
  have h := RealFloquetCounterexample.counterexample
  obtain ⟨hc, hp, hi, hd, hu, hm, _⟩ := h
  have he : ∀ t, X t = principalMatrix A t := by
    intro t
    exact solution_unique wholeTime A X (fun r => U wholeTime A r 0) 0
      (wholeTime_mem 0) hc.continuousOn (fun r _ => (hd r).continuousAt.continuousWithinAt)
      (continuous_U A hc 0).continuousOn
      (hi.trans (principal_properties ℝ 2 A hc).1.symm)
      (fun r _ => (hd r).hasDerivWithinAt)
      (fun r _ => (hasDerivAt_U A hc 0 r).hasDerivWithinAt) (wholeTime_mem t)
  refine ⟨RealFloquetCounterexample.counterexample, he, ?_, ?_⟩
  · intro t
    rw [he, principal_period A hc 1 hp, he, ← hm, he]
    rfl
  · intro t
    refine (congrArg (fun Z : Mat => Z * (X t)⁻¹) (hd t).deriv).trans ?_
    exact Matrix.mul_nonsing_inv_cancel_right _ _ ((X t).isUnit_iff_isUnit_det.mp (hu t))

end FourVolumes.EQ02.PeriodicFrame
