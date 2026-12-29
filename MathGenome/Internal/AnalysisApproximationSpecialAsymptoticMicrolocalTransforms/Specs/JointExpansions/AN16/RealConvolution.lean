import Mathlib.Analysis.Fourier.LpSpace

noncomputable section
open MeasureTheory Complex
open scoped FourierTransform
namespace JointExpansions.AN16.RealConvolution

def conv (a b : ℝ → ℂ) (x : ℝ) : ℂ := ∫ y, a (x-y) * b y

def transform (a : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  ∫ x, exp (-I * ↑(x * ξ)) * a x

/-- Plancherel transform evaluated at the angular frequency ξ. -/
def transform₂ (f : Lp ℂ 2 (volume : Measure ℝ)) (ξ : ℝ) : ℂ :=
  (𝓕 f : Lp ℂ 2 (volume : Measure ℝ)) ((2 * Real.pi)⁻¹ * ξ)

namespace Expected

def compatibility : Prop := ∀ (b : ℝ → ℂ) (hb : MemLp b 2 volume),
  MemLp (transform₂ hb.toLp) 2 volume ∧
  (Integrable b → transform₂ hb.toLp =ᵐ[volume] transform b)

def one : Prop := ∀ (a b : ℝ → ℂ), Integrable a → Integrable b →
  (∀ᵐ x, Integrable (fun y => a (x-y) * b y)) ∧
  Integrable (conv a b) ∧
  eLpNorm (conv a b) 1 volume ≤ eLpNorm a 1 volume * eLpNorm b 1 volume ∧
  ∀ ξ, transform (conv a b) ξ = transform a ξ * transform b ξ

def two : Prop := ∀ (a b : ℝ → ℂ), Integrable a → ∀ hb : MemLp b 2 volume,
  (∀ᵐ x, Integrable (fun y => a (x-y) * b y)) ∧
  eLpNorm (conv a b) 2 volume ≤ eLpNorm a 1 volume * eLpNorm b 2 volume ∧
  ∃ hc : MemLp (conv a b) 2 volume,
    transform₂ hc.toLp =ᵐ[volume] fun ξ => transform a ξ * transform₂ hb.toLp ξ

end Expected
end JointExpansions.AN16.RealConvolution
