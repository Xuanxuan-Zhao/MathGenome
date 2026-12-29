import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.InverseContour

open Set
open scoped Real
namespace JointExpansions.AN15.InverseSpec
open Watson SectorSpec GevreySpec

def borelExtensionType : Prop :=
  ∀ {η r₀ : ℝ} {F : ℂ → ℂ} {a : ℕ → ℂ},
    0 < η → η < π / 2 → 0 < r₀ →
    (∀ z ∈ openSector (Iio r₀) 0 (angle η), DifferentiableAt ℂ F z) →
    (∀ δ : ℝ, 0 < δ → δ < angle η →
      UniformGevreyOne (closedSector (Iio r₀) 0 δ) F a) →
    ∃ B : ℂ → ℂ, HasBorelGerm a B ∧
      (∀ s ∈ openSector univ 0 η, DifferentiableAt ℂ B s) ∧
      (∀ γ : ℝ, 0 ≤ γ → γ < η → ∃ C K : ℝ, 0 < C ∧ 0 ≤ K ∧
        ∀ s ∈ closedSector univ 0 γ, ‖B s‖ ≤ C * Real.exp (K * ‖s‖)) ∧
      ∀ β : ℝ, 0 < β → β < η → ∃ R : ℝ, 1 / r₀ < R ∧
        ∀ L ≥ R, ∀ s ∈ openSector univ 0 β,
          HasIntegral β L (kernel F s) (integral β L (kernel F s)) ∧
          B s = transform F β L s

end JointExpansions.AN15.InverseSpec
