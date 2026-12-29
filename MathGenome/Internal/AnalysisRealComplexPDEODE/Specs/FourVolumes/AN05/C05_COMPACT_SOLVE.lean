import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Coordinates
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Topology.Algebra.Support

open scoped ContDiff
namespace FourVolumes.AN05.Expected

/-- In the basis dbar z_j, the coefficient of dbar z_i ∧ dbar z_j for i < j
in the differential is ∂bar_i a_j - ∂bar_j a_i. The index set is finite,
so compact support of every coefficient gives common compact support. -/
def compactSolve : Prop :=
  ∀ {n : ℕ}, 2 ≤ n → ∀ a : Fin n → Cn n → ℂ,
    (∀ j, ContDiff ℝ ∞ (a j)) → (∀ j, HasCompactSupport (a j)) →
    (∀ i j, partialZBar i (a j) = partialZBar j (a i)) →
    ∃! u : Cn n → ℂ, ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧
      ∀ j, partialZBar j u = a j

end FourVolumes.AN05.Expected
