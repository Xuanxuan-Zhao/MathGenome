import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.C02_LEBESGUE
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.CosineSpace

namespace JointExpansions.AN13.Expected

def faberProjection : Prop :=
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (P : C(CosInterval, ℝ) →L[ℝ] C(CosInterval, ℝ)),
      LinearMap.IsProj (intervalPoly ℝ (-1) 1 n) P →
      c * Real.log ((n : ℝ) + 1) ≤ 2 * ‖P‖ + 1

def faberInterpolation : Prop :=
    ∀ x : (n : ℕ) → Fin (n+1) → CosInterval, (∀ n, Function.Injective (x n)) →
      ∃ f : C(CosInterval, ℝ), ∀ M : ℝ, ∃ n : ℕ, M < ‖intervalInterpolant ℝ (x n) f‖

end JointExpansions.AN13.Expected
