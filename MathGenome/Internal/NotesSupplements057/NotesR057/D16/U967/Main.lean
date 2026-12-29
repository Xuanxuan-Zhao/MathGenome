import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D16.U967.Main
import MathGenome.Internal.NotesSupplements057.NotesR057.D16.U967.Projection

/-! R057-D16-967. Parseval applied to the constant function one. -/
open MeasureTheory ExpandedFA.IntegralOperators.VolterraTraceCounterexample.Spec

namespace NotesR057.D16.U967

local notation "e₁" => Lp.const 2 intervalMeasure (1 : ℝ)

theorem volterra_diagonal_nonneg (f : Space ℝ) : 0 ≤ inner ℝ f (VolterraValue ℝ f) := by
  have h := volterra_diagonal f
  linarith [sq_nonneg |inner ℝ e₁ f|]

theorem volterra_real_diagonal_sum (ι : Type*) (b : HilbertBasis ι ℝ (Space ℝ)) :
    HasSum (fun i => inner ℝ (b i) (VolterraValue ℝ (b i))) (1 / 2) := by
  have h := (b.hasSum_inner_mul_inner e₁ e₁).div_const 2
  rw [real_inner_self_eq_norm_sq, unitConstant_norm, one_pow] at h
  refine HasSum.congr_fun h (fun i => ?_)
  rw [real_inner_comm e₁ (b i), ← sq, ← sq_abs, ← volterra_diagonal]
  ring

end NotesR057.D16.U967
