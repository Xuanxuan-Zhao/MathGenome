import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.DistributionData
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.C03_01

open MeasureTheory Complex
open scoped FourierTransform
open P102.Specs.U3.TemperedFourier
namespace JointExpansions.AN19.TemperedTransform.Expected

def dual : Prop := ∀ n : ℕ,
  Continuous (@fourierDual n) ∧ Continuous (@inverseFourierDual n) ∧
  ∀ u : Tempered n, inverseFourierDual (fourierDual u) = u ∧
    fourierDual (inverseFourierDual u) = u

def scaling : Prop := ∀ {n : ℕ} (u : Tempered n) (φ ψ : SchwartzTests n),
  (∀ x, ψ x = φ ((2 * Real.pi) • x)) →
  fourierDual u φ = (2 * (Real.pi : ℂ)) ^ n * fourierStrong_value n u ψ ∧
  inverseFourierDual u φ = checkStrong_value n u ψ

def l1 : Prop := ∀ {n : ℕ} (f : E n → ℂ) (hf : Integrable f),
  let u := regularLp_value (memLp_one_iff_integrable.mpr hf).toLp
  Induces u f ∧ Induces (fourierDual u) (fourier f) ∧
    Induces (inverseFourierDual u) (inverseFourier f)

/-- Both transformed representatives use Mathlib's L² Fourier isometry
at the rescaled frequency. -/
def l2 : Prop := ∀ {n : ℕ} (f : Lp (α := E n) ℂ 2 volume),
  Induces (regularLp_value f) f ∧
  ∃ g h : Lp (α := E n) ℂ 2 volume,
    (⇑g =ᵐ[volume] fun x => (𝓕 f) (frequencyScale n x)) ∧
    (⇑h =ᵐ[volume] fun x => ((2 * (Real.pi : ℂ)) ^ n)⁻¹ * (𝓕⁻ f) (frequencyScale n x)) ∧
    fourierDual (regularLp_value f) = regularLp_value g ∧
    inverseFourierDual (regularLp_value f) = regularLp_value h

def identities : Prop := ∀ {n : ℕ} (α : List (Fin n)) (u : Tempered n),
  fourierDual (α.foldr (fun j v => derivative_value j v) u) =
    α.foldr (fun j v => I • multiply_value j v) (fourierDual u) ∧
  fourierDual (α.foldr (fun j v => multiply_value j v) u) =
    α.foldr (fun j v => I • derivative_value j v) (fourierDual u)

end JointExpansions.AN19.TemperedTransform.Expected
