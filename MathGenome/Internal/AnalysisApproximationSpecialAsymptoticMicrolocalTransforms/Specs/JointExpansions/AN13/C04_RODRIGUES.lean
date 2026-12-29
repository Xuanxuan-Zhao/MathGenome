import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.JacobiDegree
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.LegendreNorm
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.C04_FINITE_MEASURE_DENSITY
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

open MeasureTheory Polynomial Set JointExpansions.AN13
namespace Specs.JointExpansions.AN13

def jacobiComplete : Prop :=
  ∀ (α β : ℝ), -1 < α → -1 < β →
    let I := Icc (-1 : ℝ) 1
    ∃ (μ : Measure I) (_ : IsFiniteMeasure μ),
      μ.map Subtype.val = jacobiMeasure α β ∧
      ∃ (p : ℕ → ℝ[X]) (c : ℕ → ℝ),
        (∀ n, 0 < c n ∧ jacobi α β n = c n • p n) ∧
        IsOrthogonalFamily (jacobiMeasure α β) p ∧
        CompletePolynomialSystem μ (fun n =>
          aeval (⟨Subtype.val, continuous_subtype_val⟩ : C(I, ℝ)) (p n)) ∧
        CompletePolynomialSystem μ (fun n =>
          aeval (⟨fun x => (x.val : ℂ), Complex.continuous_ofReal.comp continuous_subtype_val⟩ :
            C(I, ℂ)) ((p n).map Complex.ofRealHom))

def jacobiChebyshev : Prop :=
  ∀ n : ℕ, (∃ c : ℝ, c ≠ 0 ∧ jacobi (-1/2) (-1/2) n = c • Chebyshev.T ℝ n) ∧
    ∀ θ : ℝ, (Chebyshev.T ℝ n).eval (Real.cos θ) = Real.cos (n * θ)

def rodrigues : Prop :=
  jacobiRodriguesType ∧ jacobiDegreeType ∧ jacobiOrthogonalType ∧ jacobiComplete ∧
  legendreAtOneType ∧ legendreAtNegOneType ∧ legendreNormType ∧ jacobiChebyshev

end Specs.JointExpansions.AN13
