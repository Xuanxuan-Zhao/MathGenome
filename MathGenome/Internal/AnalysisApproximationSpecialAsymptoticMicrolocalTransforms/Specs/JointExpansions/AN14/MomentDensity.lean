import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

open MeasureTheory Filter
open scoped FourierTransform
namespace JointExpansions.AN14

noncomputable def momentIntegral (μ : Measure ℝ) (f : ℝ → ℂ) (n : ℕ) (z : ℂ) :=
  ∫ x, (x : ℂ)^n * Complex.exp (z * x) * f x ∂μ

def MomentDensityStatement : Prop :=
  ∀ (w : ℝ → ℝ), Measurable w → (∀ x, 0 ≤ w x) →
  ∀ a : ℝ, 0 < a →
  let μ := volume.withDensity (fun x => ENNReal.ofReal (w x))
  Integrable (fun x => Real.exp (2*a*|x|)) μ →
  ∃ p : ℕ → Lp ℂ 2 μ, (∀ n, ⇑(p n) =ᵐ[μ] fun x => (x : ℂ)^n) ∧
    Dense (↑(Submodule.span ℂ (Set.range p)) : Set (Lp ℂ 2 μ)) ∧
    ∀ f : Lp ℂ 2 μ,
      let S := {z : ℂ | |z.re| < a}
      let F := momentIntegral μ f 0
      DifferentiableOn ℂ F S ∧
      (∀ z ∈ S, ∀ n : ℕ, Integrable (fun x : ℝ => (x : ℂ)^n * Complex.exp (z * x) * f x) μ ∧
        iteratedDeriv n F z = momentIntegral μ f n z) ∧
      ((∀ n, inner ℂ (p n) f = 0) →
        let g := fun x => (w x : ℂ) * f x
        Set.EqOn F 0 S ∧ Integrable g ∧
        (∀ ξ : ℝ, 𝓕 g ξ = F (-2 * Real.pi * ξ * Complex.I)) ∧
        𝓕 g = 0 ∧ g =ᵐ[volume] 0 ∧ f = 0)
end JointExpansions.AN14
