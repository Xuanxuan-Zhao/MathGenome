import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.Energies

noncomputable section
namespace JointExpansions.AN14.Painleve.EnergyRow

def primitiveI (_x y : ℂ) : ℂ := -1 / (2 * y^2)

/-- The reciprocal chart covers the whole sphere minus the reference 0.
Its second coordinate is w = 1/y, with w = 0 at infinity. -/
def Spec.energyI : Prop :=
  ∀ p : Parameters,
    (∀ x y : ℂ, y ≠ 0 →
      deriv (I.m x) y + 2 * A I.equation x y * I.m x y = 0 ∧
      I.PrimitiveAt p primitiveI x y) ∧
    ∃ P L' J' : ℂ × ℂ → ℂ,
      (∀ a, AnalyticAt ℂ P a ∧ AnalyticAt ℂ L' a ∧ AnalyticAt ℂ J' a) ∧
      ∀ x y : ℂ, y ≠ 0 →
        P (x, y⁻¹) = primitiveI x y ∧
        L' (x, y⁻¹) = I.L x y ∧
        J' (x, y⁻¹) = I.J p primitiveI x y

end JointExpansions.AN14.Painleve.EnergyRow
