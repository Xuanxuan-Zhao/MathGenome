import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.Energies

namespace JointExpansions.AN14.Painleve.EnergyRow.Spec

/-- The chart w = 1/y covers the sphere minus the reference point 0.
The extension at w = 0 is required to be jointly analytic with x. -/
def extendsII (f : ℂ → ℂ → ℂ) : Prop :=
  (∀ x y : ℂ, y ≠ 0 → AnalyticAt ℂ (Function.uncurry f) (x, y)) ∧
  ∃ g : ℂ × ℂ → ℂ, (∀ a, AnalyticAt ℂ g a) ∧
    ∀ x y : ℂ, y ≠ 0 → g (x, y⁻¹) = f x y

def energyII : Prop :=
  (∀ x y : ℂ, HasDerivAt (II.m x) (-2 * A II.equation x y * II.m x y) y) ∧
  ∀ p : Parameters, ∃ P : ℂ → ℂ → ℂ,
    (∀ x y : ℂ, y ≠ 0 → II.PrimitiveAt p P x y) ∧
    extendsII P ∧ extendsII II.L ∧ extendsII (II.J p P)

end JointExpansions.AN14.Painleve.EnergyRow.Spec
