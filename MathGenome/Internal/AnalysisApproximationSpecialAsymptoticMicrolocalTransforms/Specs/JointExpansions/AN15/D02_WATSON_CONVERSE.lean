import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.BorelInversion

open Set
open scoped Real
namespace JointExpansions.AN15.InverseSpec
open Watson SectorSpec GevreySpec

def watsonConverseType : Prop :=
  ∀ {η r₀ : ℝ} {F : ℂ → ℂ} {a : ℕ → ℂ},
    0 < η → η < π / 2 → 0 < r₀ →
    (∀ z ∈ openSector (Iio r₀) 0 (angle η), DifferentiableAt ℂ F z) →
    (∀ δ : ℝ, 0 < δ → δ < angle η →
      UniformGevreyOne (closedSector (Iio r₀) 0 δ) F a) →
    (∃ B : ℂ → ℂ, HasBorelGerm a B ∧
      (∀ s ∈ openSector univ 0 η, DifferentiableAt ℂ B s) ∧
      (∀ γ : ℝ, 0 ≤ γ → γ < η → ∃ C K : ℝ, 0 < C ∧ 0 ≤ K ∧
        ∀ s ∈ closedSector univ 0 γ, ‖B s‖ ≤ C * Real.exp (K * ‖s‖)) ∧
      ∀ θ : ℝ, |θ| < η → ∃ r δ : ℝ, 0 < r ∧ r ≤ r₀ ∧ 0 < δ ∧
        |θ| + δ < angle η ∧ ∀ z ∈ openSector (Iio r) θ δ,
          DirectionalSumConverges B θ z ∧ directionalSum B θ z = F z) ∧
    ∀ G : ℂ → ℂ,
      (∀ z ∈ openSector (Iio r₀) 0 (angle η), DifferentiableAt ℂ G z) →
      (∀ δ : ℝ, 0 < δ → δ < angle η →
        UniformGevreyOne (closedSector (Iio r₀) 0 δ) G a) →
      EqOn F G (openSector (Iio r₀) 0 (angle η))

end JointExpansions.AN15.InverseSpec
