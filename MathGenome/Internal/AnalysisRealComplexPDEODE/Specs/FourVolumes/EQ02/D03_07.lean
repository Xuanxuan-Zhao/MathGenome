import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Linear
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod

noncomputable section
open scoped Matrix Matrix.Norms.Operator ContDiff
open Real
namespace FourVolumes.EQ02.D03_07

def rotation (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![cos t, -sin t; sin t, cos t]

def rotatingField (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  rotation t * !![-1, -4; 0, -1] * (rotation t)ᵀ

def stableGrowingStatement : Prop :=
  ContDiff ℝ ∞ rotatingField ∧ Bornology.IsBounded (Set.range rotatingField) ∧
  (∀ t, spectrum ℂ (complexMatrix (rotatingField t)) = {-1}) ∧
  0 < √3 - 1 ∧
  ∃ x : ℝ → Fin 2 → ℝ,
    HomogeneousSolution ⟨Set.univ, Set.univ_nonempty, Set.ordConnected_univ⟩ rotatingField x ∧
    ∀ t, ‖(WithLp.toLp 2 (x t) : EuclideanSpace ℝ (Fin 2))‖ =
      2 * exp ((√3 - 1) * t)

end FourVolumes.EQ02.D03_07
