import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Classical.InverseMap
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApInverse
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApInverseCounterexample
import Batteries.Tactic.OpenPrivate

namespace ShiftLimits.Classical.InverseMap

open Specs.ShiftLimits.Classical.InverseMap
open Set

private theorem order_ne_zero {m : ℕ} (hm : 1 ≤ m) : (m : WithTop ℕ∞) ≠ 0 := by
  exact_mod_cast (Nat.ne_of_gt hm)

theorem localInverse : LocalInverse := by
  intro d m U f x₀ A hU hx hm hf hA
  obtain ⟨e, he, hx₀, hSource, hSmooth, hDeriv, K, L, hF, hG⟩ :=
    OrdinaryV89.ApInverse.localInverse hU hx (order_ne_zero hm) hf hA
  refine ⟨e, he, hx₀, hSource, hSmooth, hDeriv, K, L, fun x hx z hz => ⟨?_, ?_⟩⟩
  · exact hF.dist_le_mul x hx z hz
  · have h := hG.dist_le_mul (e x) (e.map_source hx) (e z) (e.map_source hz)
    rw [e.left_inv hx, e.left_inv hz, he] at h
    exact h

theorem normalizedRadius : NormalizedRadius := by
  intro d U f hU h₀ hf hf₀ hId
  exact OrdinaryV89.ApInverse.normalizedRadius hU h₀ hf hf₀ hId

set_option maxHeartbeats 400000 in
theorem normalizedIteration : NormalizedIteration := by
  intro d m U f r hU hm hf hf₀ hId hr hball hBound
  obtain ⟨hStep, g, hLip, hSmooth, hSolve⟩ :=
    OrdinaryV89.ApInverse.normalizedIteration hU (order_ne_zero hm) hf hf₀ hId hr hball hBound
  refine ⟨hStep, g, hLip, hSmooth, ?_, hSolve⟩
  dsimp only
  have hDomain : Metric.closedBall 0 r ∩ f ⁻¹' Metric.ball 0 (r / 2) =
      Metric.ball 0 r ∩ f ⁻¹' Metric.ball 0 (r / 2) := by
    apply Subset.antisymm
    · intro x hx
      have hy := hSolve (f x) hx.2
      exact ⟨hy.2.2.1 x hx.1 rfl ▸ hy.1, hx.2⟩
    · exact inter_subset_inter_left _ Metric.ball_subset_closedBall
  refine ⟨?_, fun _ hx => hx.2, ?_, ?_, fun y hy => (hSolve y hy).2.1⟩
  · rw [hDomain]
    exact (hf.continuousOn.mono (Metric.ball_subset_closedBall.trans hball)).isOpen_inter_preimage
      Metric.isOpen_ball Metric.isOpen_ball
  · intro y hy
    obtain ⟨hgy, heq, _⟩ := hSolve y hy
    exact ⟨Metric.ball_subset_closedBall hgy, Set.mem_preimage.mpr (heq.symm ▸ hy)⟩
  · intro x hx
    exact ((hSolve (f x) hx.2).2.2.1 x hx.1 rfl).symm

theorem implicitFunction : ImplicitFunction := by
  intro a b m U f p D B hU hp hm hf hD hB
  exact OrdinaryV89.ApInverse.implicitFunction hU hp (order_ne_zero hm) hf hD hB

noncomputable def counterexampleMap : ℝ → ℝ :=
  OrdinaryV89.ApInverseCounterexample.exampleMap

open private derivative_at_inverse_sqrt from
  MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApInverseCounterexample

theorem inverseCounterexample : Counterexample := by
  have ⟨hContinuous, hZero, hSigns, hNoninjective⟩ :=
    OrdinaryV89.ApInverseCounterexample.inverse_counterexample
  refine ⟨hContinuous, hZero, ?_, hSigns, hNoninjective⟩
  intro n hn
  have hnπ : 0 < (n : ℝ) * Real.pi :=
    mul_pos (Nat.cast_pos.mpr hn) Real.pi_pos
  change deriv counterexampleMap (Real.sqrt (n * Real.pi))⁻¹ =
    1 - 2 * (-1 : ℝ)^n * Real.sqrt (n * Real.pi)
  rw [counterexampleMap, derivative_at_inverse_sqrt n hnπ, div_inv_eq_mul, mul_right_comm]

end ShiftLimits.Classical.InverseMap
