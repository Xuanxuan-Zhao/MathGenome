import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.C05_01

noncomputable section
open JointExpansions.AN19 MeasureTheory
namespace JointExpansions.AN16.C05_02.Expected

def slice : Prop :=
  ∀ {n : ℕ} (_ : 2 ≤ n) (f : SchwartzMap (E n) ℂ) (ω : Direction n) (σ : ℝ),
    (∫ s : ℝ, Complex.exp (-Complex.I * ((s * σ : ℝ) : ℂ)) * R f ω s ∂offsetVolume) =
      fourier f (σ • ω.val)

def injectivity : Prop :=
  ∀ {n : ℕ} (_ : 2 ≤ n), Function.Injective (fun f : SchwartzMap (E n) ℂ => R f)

end JointExpansions.AN16.C05_02.Expected
