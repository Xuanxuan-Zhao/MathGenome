import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Spatial
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

noncomputable section
open Real MeasureTheory
open scoped FourierTransform
namespace FourVolumes.EQ01.AngularFourier.Spec
open FourVolumes.EQ01.Spatial.Spec

abbrev transformType := {n : ℕ} → (Space n → ℂ) → Space n → ℂ

def transform : transformType := fun {_} u ξ =>
  ∫ x, Complex.exp (-(inner ℝ x ξ : ℂ) * Complex.I) * u x

def rescaleType : Prop := ∀ {n : ℕ} (u : Space n → ℂ) (η : Space n),
  transform u ((2 * π) • η) = 𝓕 u η

def inversionType : Prop := ∀ {n : ℕ} (u : SchwartzMap (Space n) ℂ) (x : Space n),
  u x = ((2 * π) ^ n)⁻¹ •
    ∫ ξ, Complex.exp ((inner ℝ x ξ : ℂ) * Complex.I) * transform u ξ

/-- Taking v to be the j-th unit vector gives the coordinate formula. -/
def derivativeType : Prop := ∀ {n : ℕ} (u : SchwartzMap (Space n) ℂ) (v ξ : Space n),
  transform (fun x => fderiv ℝ u x v) ξ =
    Complex.I * (inner ℝ ξ v : ℂ) * transform u ξ

def multiplicationType : Prop := ∀ {n : ℕ} (u : SchwartzMap (Space n) ℂ) (v ξ : Space n),
  transform (fun x => (inner ℝ x v : ℂ) * u x) ξ =
    Complex.I * fderiv ℝ (transform u) ξ v

end FourVolumes.EQ01.AngularFourier.Spec
