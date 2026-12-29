import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.RadonData
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.FourierScale

open MeasureTheory JointExpansions.AN16
namespace JointExpansions.AN19.D04_01.Expected

def slice : Prop :=
  ∀ {n : ℕ}, 2 ≤ n → ∀ (f : SchwartzMap (E n) ℂ) (θ : Direction n) (η : perp θ),
    (∫ y : perp θ, Complex.exp (-Complex.I * (dot y.val η.val : ℂ)) * X f θ y
      ∂subspaceVolume (perp θ)) = fourier f η.val

def uniqueness : Prop :=
  ∀ {n : ℕ}, 2 ≤ n → ∀ (f g : SchwartzMap (E n) ℂ),
    (∀ (θ : Direction n) (y : perp θ), X f θ y = X g θ y) → f = g

end JointExpansions.AN19.D04_01.Expected
