import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.D01_BASIC
import Mathlib.Data.Fin.VecNotation

namespace JointExpansions.AN14.Specs

def qChu : Prop :=
  ∀ {q : ℂ}, 0 < ‖q‖ → ‖q‖ < 1 → ∀ (m : ℕ) (b c : ℂ),
    (∀ j : ℕ, c ≠ (q^j)⁻¹) →
    basicPhi ![(q^m)⁻¹, b] ![c] q q =
      (∏ j ∈ Finset.range m, (b - c*q^j)) / qProd c q m ∧
    (b ≠ 0 → (∏ j ∈ Finset.range m, (b - c*q^j)) = b^m * qProd (c/b) q m)

end JointExpansions.AN14.Specs
