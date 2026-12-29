import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.HalfSpace
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.WeakSobolev

noncomputable section
open MeasureTheory P102.Specs.U3.TemperedFourier
open scoped FourierTransform
namespace JointExpansions.AN19.HalfResolvent
open Flat SobolevCore

def symbol {d : ℕ} (ξ : E d) : ℂ := ((rho ξ : ℂ)^2)⁻¹

def kernel {n : ℕ} (η : E n) (v : ℝ) : ℂ :=
  Complex.exp (-(kappa η : ℂ) * |v|) / (2 * kappa η)

/-- Normal kernel identified by Fourier transformation in the difference
variable and by its action on arbitrary integrable normal data. -/
def Expected.normal : Prop := ∀ {n : ℕ} (η : E n),
  Integrable (kernel η) ∧ ∀ τ : ℝ,
  𝓕 (kernel η) (τ / (2 * Real.pi)) = symbol (point η τ) ∧
  ∀ g : ℝ → ℂ, Integrable g →
    𝓕 (fun t : ℝ => ∫ s, kernel η (t-s) * g s) (τ / (2 * Real.pi)) =
      symbol (point η τ) * 𝓕 g (τ / (2 * Real.pi))

def Expected.resolvent : Prop := ∀ n : ℕ,
  ∃ (Q : Hilbert (n+1) →L[ℂ] Hilbert (n+1))
    (r : Hilbert (n+1) →L[ℂ] Flat.L2 n)
    (e : Flat.L2 n →L[ℂ] Hilbert (n+1))
    (q : Flat.L2 n → H2 n),
    (∀ f, ‖Q f‖ ≤ ‖f‖ ∧ memSobolev 2 (regularLp_value (Q f)) ∧
      (∀ᵐ ξ ∂volume, (𝓕 (Q f)) (frequencyScale (n+1) ξ) =
        symbol ξ * (𝓕 f) (frequencyScale (n+1) ξ))) ∧
    (∀ f, ‖r f‖ ≤ ‖f‖ ∧ ⇑(r f) =ᵐ[volumeX n] ⇑f) ∧
    (∀ f, ‖e f‖ ≤ ‖f‖ ∧ ⇑(e f) =ᵐ[volume] (X n).indicator ⇑f) ∧
    (∀ f, (q f).val.1.val.1 = r (Q (e f)) ∧ ‖(q f).val.1.val.1‖ ≤ ‖f‖ ∧
      weakL (q f) = f)

end JointExpansions.AN19.HalfResolvent
