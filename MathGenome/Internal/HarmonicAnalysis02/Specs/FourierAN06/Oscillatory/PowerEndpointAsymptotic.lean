import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

open Set MeasureTheory
open scoped ContDiff

namespace FourierAN06.Oscillatory

/-- Smooth up to zero, with compact support on the closed positive half-line. -/
def IsEndpointAmplitude (b : ℝ → ℂ) : Prop :=
  ContDiffOn ℝ ∞ b (Ici 0) ∧ ∃ L : ℝ, ∀ u > L, b u = 0

noncomputable def powerEndpointIntegral (β : ℝ) (b : ℝ → ℂ) (R : ℝ) : ℂ :=
  ∫ u in Ioi (0 : ℝ), Complex.exp (-(R : ℂ) * Complex.I * (u : ℂ)) *
    ((u ^ β : ℝ) : ℂ) * b u

namespace PowerEndpointSpec

def decay : Prop :=
  ∀ (γ : ℝ) (b : ℝ → ℂ), 0 ≤ γ → IsEndpointAmplitude b →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 ≤ R →
      ‖powerEndpointIntegral γ b R‖ ≤ C * (1 + R) ^ (-γ - 1)

def laplace : Prop :=
  ∀ (β : ℝ) (z : ℂ), 0 ≤ β → 0 < z.re →
    (∫ u in Ioi (0 : ℝ), ((u ^ β : ℝ) : ℂ) * Complex.exp (-z * (u : ℂ))) =
      (Real.Gamma (β + 1) : ℂ) * z ^ ((-β - 1 : ℝ) : ℂ)

def asymptotic : Prop :=
  ∀ (β : ℝ) (b : ℝ → ℂ), 0 ≤ β → IsEndpointAmplitude b →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R →
      ‖powerEndpointIntegral β b R -
        b 0 * (Real.Gamma (β + 1) : ℂ) *
          Complex.exp (-((Real.pi * (β + 1) / 2 : ℝ) : ℂ) * Complex.I) *
          ((R ^ (-β - 1) : ℝ) : ℂ)‖ ≤ C * R ^ (-β - 2)

end PowerEndpointSpec
end FourierAN06.Oscillatory
