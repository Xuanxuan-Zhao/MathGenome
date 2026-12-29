import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.Fourier.LpSpace

open MeasureTheory Set Filter
open scoped ENNReal FourierTransform Real
noncomputable section

namespace JointExpansions.AN16

def halfLine : Measure ℝ := volume.restrict (Ioi 0)
def logMeasure : Measure ℝ := halfLine.withDensity (fun x => ENNReal.ofReal x⁻¹)

def laplaceWeight (c : ℝ) (f : ℝ → ℂ) (t : ℝ) : ℂ := Real.exp (-c*t) • f t
def mellinWeight (c : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ := Real.exp (c * Real.log x) • f x

def laplaceNorm (c : ℝ) (p : ℝ≥0∞) (f : ℝ → ℂ) := eLpNorm (laplaceWeight c f) p halfLine
def mellinNorm (c : ℝ) (p : ℝ≥0∞) (f : ℝ → ℂ) := eLpNorm (mellinWeight c f) p logMeasure

/-- Membership tests on representatives. Pointwise assertions retain the supplied representative. -/
def LaplaceMem (c : ℝ) (p : ℝ≥0∞) (f : ℝ → ℂ) : Prop :=
  1 ≤ p ∧ p < ∞ ∧ AEStronglyMeasurable f halfLine ∧ laplaceNorm c p f < ∞
def MellinMem (c : ℝ) (p : ℝ≥0∞) (f : ℝ → ℂ) : Prop :=
  1 ≤ p ∧ p < ∞ ∧ AEStronglyMeasurable f logMeasure ∧ mellinNorm c p f < ∞

def LaplaceSpace (c : ℝ) (p : ℝ≥0∞) := {f : ℝ →ₘ[halfLine] ℂ // LaplaceMem c p f}
def MellinSpace (c : ℝ) (p : ℝ≥0∞) := {f : ℝ →ₘ[logMeasure] ℂ // MellinMem c p f}

def laplace (f : ℝ → ℂ) (s : ℂ) := ∫ t, Complex.exp (-s*t) * f t ∂halfLine
def mellinKernel (f : ℝ → ℂ) (s : ℂ) (x : ℝ) := Complex.exp (s * Real.log x) * f x
def mellinTransform (f : ℝ → ℂ) (s : ℂ) := ∫ x, mellinKernel f s x ∂logMeasure

def fourier (g : ℝ → ℂ) (ξ : ℝ) := ∫ u : ℝ, Complex.exp (-Complex.I*u*ξ) * g u
def inverseFourier (G : ℝ → ℂ) (u : ℝ) :=
  (2 * (π : ℂ))⁻¹ * ∫ ξ : ℝ, Complex.exp (Complex.I*u*ξ) * G ξ

namespace Expected
def halfLineType := Measure ℝ
def logMeasureType := Measure ℝ
def laplaceWeightType := ℝ → (ℝ → ℂ) → ℝ → ℂ
def mellinWeightType := ℝ → (ℝ → ℂ) → ℝ → ℂ
def laplaceNormType := ℝ → ℝ≥0∞ → (ℝ → ℂ) → ℝ≥0∞
def mellinNormType := ℝ → ℝ≥0∞ → (ℝ → ℂ) → ℝ≥0∞
def LaplaceMemType := ℝ → ℝ≥0∞ → (ℝ → ℂ) → Prop
def MellinMemType := ℝ → ℝ≥0∞ → (ℝ → ℂ) → Prop
def LaplaceSpaceType := ℝ → ℝ≥0∞ → Type
def MellinSpaceType := ℝ → ℝ≥0∞ → Type
def laplaceType := (ℝ → ℂ) → ℂ → ℂ
def mellinKernelType := (ℝ → ℂ) → ℂ → ℝ → ℂ
def mellinTransformType := (ℝ → ℂ) → ℂ → ℂ
def fourierType := (ℝ → ℂ) → ℝ → ℂ
def inverseFourierType := (ℝ → ℂ) → ℝ → ℂ
def absoluteLaplace : Prop := ∀ (f : ℝ → ℂ) (s : ℂ), LaplaceMem s.re 1 f →
  Integrable (fun t : ℝ => Complex.exp (-s*t) * f t) halfLine
def absoluteMellin : Prop := ∀ (f : ℝ → ℂ) (s : ℂ), MellinMem s.re 1 f → MellinConvergent f s
def mellinBridge : Prop := ∀ (f : ℝ → ℂ) (s : ℂ),
  mellinTransform f s = mellin f s ∧ (Integrable (mellinKernel f s) logMeasure ↔ MellinConvergent f s)
def powerConvention : Prop := ∀ (x : ℝ), 0 < x → ∀ s : ℂ,
  (x : ℂ) ^ s = Complex.exp (s * Real.log x) ∧ x ^ s.re = Real.exp (s.re * Real.log x)
def laplaceCongr : Prop := ∀ (f g : ℝ → ℂ), f =ᵐ[halfLine] g → ∀ c p s,
  laplaceNorm c p f = laplaceNorm c p g ∧ laplace f s = laplace g s ∧ (LaplaceMem c p f ↔ LaplaceMem c p g)
def mellinCongr : Prop := ∀ (f g : ℝ → ℂ), f =ᵐ[logMeasure] g → ∀ c p s,
  mellinNorm c p f = mellinNorm c p g ∧ mellinTransform f s = mellinTransform g s ∧ (MellinMem c p f ↔ MellinMem c p g)
def zeroExtension : Prop := ∀ c p (f : ℝ → ℂ),
  eLpNorm ((Ioi 0).indicator (laplaceWeight c f)) p volume = laplaceNorm c p f
def logSubstitution : Prop := ∀ c p (f : ℝ → ℂ),
  eLpNorm (fun u : ℝ => Real.exp (c*u) • f (Real.exp u)) p volume = mellinNorm c p f
def fourierScale : Prop := ∀ (g : ℝ → ℂ) (ξ : ℝ), fourier g ξ = 𝓕 g (ξ / (2*π))
def plancherelScale : Prop := ∀ g : Lp ℂ 2 (volume : Measure ℝ),
  (eLpNorm (fun ξ : ℝ => (𝓕 g) (ξ / (2*π))) 2 volume).toReal = Real.sqrt (2*π) * ‖g‖
end Expected
end JointExpansions.AN16
