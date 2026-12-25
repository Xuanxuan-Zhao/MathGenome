import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_AlgebraicDefs

namespace JointGeometry

open Polynomial

abbrev RealAlgebraic := Specs.RealAlgebraic

abbrev IsolatesRoot := Specs.IsolatesRoot

abbrev AlgebraicCode := Specs.AlgebraicCode

abbrev Denotes := Specs.Denotes

abbrev IsCompleteIsolation := Specs.IsCompleteIsolation

theorem AlgebraicCode.existsUnique_denotes (code : AlgebraicCode) :
    ∃! x : RealAlgebraic, Denotes code x := by
  obtain ⟨r, hr, hunique⟩ := code.isolates.2.2.2
  have hpoly : code.polynomial ≠ 0 := by
    intro hzero
    simpa [hzero] using code.positive_degree
  have hroot : code.polynomial.eval₂ (algebraMap ℚ ℝ) r = 0 := by
    rw [Polynomial.eval₂_eq_eval_map]
    exact hr.2.2
  have halgebraic : r ∈ algebraicClosure ℚ ℝ :=
    mem_algebraicClosure_iff.mpr ⟨code.polynomial, hpoly, hroot⟩
  refine ⟨⟨r, halgebraic⟩, ⟨hr.1, hr.2.1, hroot⟩, ?_⟩
  intro x hx
  apply Subtype.ext
  apply hunique (x : ℝ)
  simpa only [Denotes, Specs.Denotes, Polynomial.eval₂_eq_eval_map] using hx

end JointGeometry
