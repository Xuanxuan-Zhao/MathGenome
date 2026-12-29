import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.BorelExtension

open Set MeasureTheory
open scoped Real
namespace JointExpansions.AN15.InverseSpec
open Watson SectorSpec GevreySpec

/-- Invert the transform supplied by borelExtension on any one of its patches. -/
def borelInversionType : Prop :=
  ∀ {η r₀ β : ℝ} {F B : ℂ → ℂ} {a : ℕ → ℂ},
    0 < η → η < π / 2 → 0 < r₀ →
    (∀ z ∈ openSector (Iio r₀) 0 (angle η), DifferentiableAt ℂ F z) →
    (∀ δ : ℝ, 0 < δ → δ < angle η →
      UniformGevreyOne (closedSector (Iio r₀) 0 δ) F a) →
    0 < β → β < η →
    (∃ R : ℝ, 1 / r₀ < R ∧ ∀ L ≥ R, ∀ s ∈ openSector univ 0 β,
      HasIntegral β L (kernel F s) (integral β L (kernel F s)) ∧
      B s = transform F β L s) →
    ∃ R : ℝ, 1 / r₀ < R ∧ ∀ L ≥ R, ∀ W : ℝ, L < W →
      let G₁ := fun w : ℂ => reciprocal F w - a 0 / w
      HasIntegral β L (fun w => G₁ w / (W - w)) (2 * π * Complex.I * G₁ W) ∧
      (∫ s in Ioi (0 : ℝ), Complex.exp (-(W : ℂ) * s) * (B s - a 0)) = G₁ W ∧
      DirectionalSumConverges B 0 (1 / (W : ℂ)) ∧
      directionalSum B 0 (1 / (W : ℂ)) = F (1 / (W : ℂ))

end JointExpansions.AN15.InverseSpec
