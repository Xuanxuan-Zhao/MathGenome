import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.KernelDefs
import Mathlib.Analysis.Fourier.FourierTransformDeriv

open scoped ContDiff
open MeasureTheory

namespace OrdinaryV89.KernelTransformSpec

noncomputable section

abbrev windowType := (ℝ → ℂ) → ℝ → ℝ → ℂ
abbrev factorType := ℝ → ℝ

/-- The logarithmic window, with the cutoff giving its zero extension. -/
def window (Φ : ℝ → ℂ) (P u : ℝ) : ℂ :=
  Φ (Real.exp u) * (Real.exp (2 * u) : ℂ) *
    (((1 + u / Real.log P) ^ (1 - (⌊Real.log P⌋₊ : ℝ)) : ℝ) : ℂ)

/-- The coefficient that transfers the moment weights to the logarithmic window. -/
def factor (P : ℝ) : ℝ :=
  P ^ 2 * ((⌊Real.log P⌋₊).factorial : ℝ) *
    (Real.log P) ^ (1 - (⌊Real.log P⌋₊ : ℝ))

/-- Fourier transform in angular frequency. -/
def transform (Φ : ℝ → ℂ) (P t : ℝ) : ℂ :=
  ∫ u : ℝ, window Φ P u * Complex.exp (↑(-(t * u)) * Complex.I)

def smoothWindowStatement : Prop :=
  ∀ Φ : ℝ → ℂ, KernelCutoff Φ → ∀ P : ℝ, Real.exp 4 ≤ P →
    ContDiff ℝ ∞ (window Φ P) ∧ tsupport (window Φ P) ⊆ Set.Icc (-2) 2

def windowBoundsStatement : Prop :=
  ∀ Φ : ℝ → ℂ, KernelCutoff Φ → ∀ k : ℕ,
    ∃ C : ℝ, 0 < C ∧ ∀ P : ℝ, Real.exp 4 ≤ P → ∀ u : ℝ,
      ‖iteratedDeriv k (window Φ P) u‖ ≤ C

def factorBoundStatement : Prop :=
  ∃ C P₀ : ℝ, 0 < C ∧ Real.exp 1 ≤ P₀ ∧ ∀ P : ℝ, P₀ ≤ P →
    factor P ≤ C * P * (⌊Real.log P⌋₊ : ℝ) ^ (3 / 2 : ℝ)

def transformBoundsStatement : Prop :=
  ∀ Φ : ℝ → ℂ, KernelCutoff Φ →
    (∀ P : ℝ, Real.exp 4 ≤ P → ContDiff ℝ ∞ (transform Φ P)) ∧
    ∀ k N : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ P : ℝ, Real.exp 4 ≤ P → ∀ t : ℝ,
      (1 + |t|) ^ N * ‖iteratedDeriv k (transform Φ P) t‖ ≤ C

def inversionStatement : Prop :=
  ∀ Φ : ℝ → ℂ, KernelCutoff Φ → ∀ P : ℝ, Real.exp 4 ≤ P →
    Integrable (transform Φ P) ∧ ∀ u : ℝ,
      window Φ P u =
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          ∫ t : ℝ, transform Φ P t * Complex.exp (↑(t * u) * Complex.I)

end
end OrdinaryV89.KernelTransformSpec
