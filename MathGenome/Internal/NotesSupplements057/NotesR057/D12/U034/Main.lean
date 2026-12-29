import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D12.U034.Main
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch04.DiskCauchyDerivatives
import Mathlib.Analysis.Complex.Liouville
import Batteries.Tactic.OpenPrivate

open Metric D12Complex D12Complex.DiskCauchyDerivatives
open scoped Topology

namespace NotesR057.D12.U034

open private hasDerivAt_kernel_integral from MathGenome.Internal.ComplexAnalysis.D12Complex.Ch04.DiskCauchyDerivatives
open private continuousOn_kernel from MathGenome.Internal.ComplexAnalysis.D12Complex.Ch04.DiskCauchyDerivatives

/-- R057-D12-034. Differentiate the value formula locally, keeping the
original boundary fixed even when the function is singular there. -/
theorem diskDerivatives : Specs.NotesR057.D12.U034.diskDerivatives_type := by
  intro a r f hr hc hf
  have hs := hc.mono (sphere_subset_closedBall (x := a) (ε := r))
  have hd : DiffContOnCl ℂ f (ball a r) :=
    ⟨fun z hz => (hf.2 z hz).differentiableWithinAt, hc.mono closure_ball_subset_closedBall⟩
  have bound := fun (M : ℝ) (hM : ∀ w ∈ sphere a r, ‖f w‖ ≤ M) (n : ℕ) =>
    Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr hd hM
  refine ⟨?_, ?_, bound, ?_⟩
  · intro n
    obtain ⟨hn, hn'⟩ := holomorphicOn_iteratedDeriv _ _ hf n
    exact ⟨hn, continuousOn_iteratedDeriv _ _ hf n, hn'⟩
  · intro z hz n
    induction n generalizing z with
    | zero =>
      simpa only [iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, one_div,
        zero_add, pow_one] using
        DiskCauchyFormula.cauchy_formula_of_continuous_differentiable a z r f hr hz hc hf.2
    | succ n ih =>
      have bridge (x : ℂ) (hx : ‖x - a‖ < r) (k : ℕ) :=
        DiskCauchyFormula.integral_eq_circleIntegral a r _ hr.le
          (continuousOn_kernel a x r f hx hs k)
      have localFormula : iteratedDeriv n f =ᶠ[𝓝 z] fun x =>
          (n.factorial : ℂ) / (2 * Real.pi * Complex.I) *
            circleIntegral (fun w => f w / (w - x) ^ (n + 1)) a r := by
        filter_upwards [isOpen_ball.mem_nhds (mem_ball_iff_norm.mpr hz)] with x hx
        have hx' := mem_ball_iff_norm.mp hx
        rw [ih x hx', bridge x hx' n]
      have h := (hasDerivAt_kernel_integral a z r f hr hz hs n).const_mul
        ((n.factorial : ℂ) / (2 * Real.pi * Complex.I))
      rw [iteratedDeriv_succ, (h.congr_of_eventuallyEq localFormula).deriv,
        bridge z hz (n + 1), Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      ring
  · obtain ⟨b, hb, hmax⟩ := (isCompact_sphere a r).exists_isMaxOn
      ⟨circleMap a r 0, circleMap_mem_sphere a hr.le 0⟩ hs.norm
    exact ⟨b, hb, hmax, bound _ hmax⟩

/-- R057-D12-034 under the historical neighborhood hypotheses. -/
theorem neighborhoodDerivatives : Specs.NotesR057.D12.U034.neighborhoodDerivatives_type := by
  intro a r U f hr hf hU
  apply diskDerivatives a r f hr
  · exact fun z hz => (hf.2 z (hU hz)).continuousAt.continuousWithinAt
  · exact ⟨isOpen_ball, fun z hz => hf.2 z (hU (ball_subset_closedBall hz))⟩

end NotesR057.D12.U034
