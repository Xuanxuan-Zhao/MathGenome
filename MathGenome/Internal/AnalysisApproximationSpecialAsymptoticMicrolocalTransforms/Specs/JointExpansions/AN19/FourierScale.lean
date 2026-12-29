import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.FourierData
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Fourier.Euclidean

open MeasureTheory Filter Complex
open scoped Topology
namespace JointExpansions.AN19.FourierScale.Expected
open Specs.AN06.Fourier (integralFourier integralFourierInv L2 Schwartz)

def scaling : Prop := ∀ {n : ℕ} (f : E n → ℂ) (x : E n),
  fourier f x = integralFourier f ((2 * Real.pi)⁻¹ • x) ∧
  inverseFourier f x = integralFourierInv (fun y => f ((2 * Real.pi) • y)) x

def zeroDim : Prop := (volume : Measure (E 0)) = Measure.dirac 0 ∧
  ∀ (f : E 0 → ℂ) (x : E 0), fourier f x = f 0 ∧ inverseFourier f x = f 0

def l1 : Prop := ∀ {n : ℕ} (f : E n → ℂ), Integrable f →
  Continuous (fourier f) ∧ (∀ x, ‖fourier f x‖ ≤ ∫ y, ‖f y‖) ∧
  Tendsto (fourier f) (cocompact (E n)) (𝓝 0) ∧
  (Integrable (fourier f) → (f =ᵐ[volume] inverseFourier (fourier f)) ∧
    ∀ x, ContinuousAt f x → f x = inverseFourier (fourier f) x)

def schwartz : Prop := ∀ {n : ℕ} (f : Schwartz n),
  (∃ g : Schwartz n, ⇑g = fourier f) ∧
  (∃ g : Schwartz n, ⇑g = inverseFourier f) ∧
  inverseFourier (fourier f) = ⇑f ∧ fourier (inverseFourier f) = ⇑f ∧
  (∀ j ξ, fourier (D j f) ξ = (ξ j : ℂ) * fourier f ξ) ∧
  (∀ j ξ, fourier (fun x : E n => (x j : ℂ) * f x) ξ = -D j (fourier f) ξ) ∧
  ∀ (g : Schwartz n) ξ, fourier (fun x => ∫ y, f y * g (x - y)) ξ =
    fourier f ξ * fourier g ξ

def plancherel : Prop := ∀ n, ∃ T : L2 n ≃L[ℂ] L2 n,
  (∀ (f : E n → ℂ) (hf : MemLp f 2 volume), Integrable f →
    (⇑(T hf.toLp) =ᵐ[volume] fourier f) ∧
    (⇑(T.symm hf.toLp) =ᵐ[volume] inverseFourier f)) ∧
  ∀ f g, hermitian f g = ((2 * (Real.pi : ℂ)) ^ n)⁻¹ * hermitian (T f) (T g)

def realCoordinates : Prop := ∀ (f : ℝ → ℂ) (ξ : E 1),
  fourier (fun x => f (x 0)) ξ = (∫ x : ℝ, exp (-I * ↑(x * ξ 0)) * f x) ∧
  inverseFourier (fun x => f (x 0)) ξ =
    (2 * (Real.pi : ℂ))⁻¹ * ∫ x : ℝ, exp (I * ↑(x * ξ 0)) * f x

def productCoordinates : Prop := ∀ m n, ∃ e : E (m+n) ≃ᵐ (E m × E n),
  MeasurePreserving e ∧
  (∀ x y, dot x y = dot (e x).1 (e y).1 + dot (e x).2 (e y).2) ∧
  ∀ (f : E m × E n → ℂ) ξ,
    fourier (f ∘ e) ξ =
      (∫ x : E m × E n, exp (-I * ↑(dot x.1 (e ξ).1 + dot x.2 (e ξ).2)) * f x) ∧
    inverseFourier (f ∘ e) ξ = ((2 * (Real.pi : ℂ)) ^ (m+n))⁻¹ *
      ∫ x : E m × E n, exp (I * ↑(dot x.1 (e ξ).1 + dot x.2 (e ξ).2)) * f x

end JointExpansions.AN19.FourierScale.Expected
