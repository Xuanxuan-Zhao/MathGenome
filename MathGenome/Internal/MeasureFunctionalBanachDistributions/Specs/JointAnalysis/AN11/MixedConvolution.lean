import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.Arrays

noncomputable section
open MeasureTheory
open scoped ENNReal
open Specs.AN06.Fourier
namespace Specs.JointAnalysis.AN11.MixedConvolution

variable {d : ℕ}

/-- Positive dyadic majorant, with its full real decay exponent. -/
def kernel (C L : ℝ) (j : ℕ) (z : Euclidean d) : ℝ≥0∞ :=
  ENNReal.ofReal (C * ((2 : ℝ)^j)^d * (1 + (2 : ℝ)^j * ‖z‖)^(-L))

def applyKernel (C L : ℝ) (j : ℕ) (f : Euclidean d → ℝ≥0∞) (x : Euclidean d) :=
  ∫⁻ y, kernel C L j (x - y) * f y

def mixed (p q : ℝ≥0∞) (u : ℕ → Euclidean d → ℝ≥0∞) :=
  eLpNorm (fun x => eLpNorm (fun j => u j x) q Measure.count) p volume

/-- The estimate for the absolute convolution majorant from C06-03. -/
def boundType : Prop :=
  ∀ (d : ℕ) (C L : ℝ), 0 ≤ C → (d : ℝ) < L →
  ∀ (p q : ℝ≥0∞), 1 < p → p < ∞ → 1 ≤ q →
  ∃ B : ℝ≥0∞, B < ∞ ∧
    ∀ g : Arrays.ComponentsValue d p, Arrays.fNormValue 0 p q g < ∞ →
      mixed p q (fun j => applyKernel C L j (fun y => ‖g j y‖ₑ)) ≤
        B * Arrays.fNormValue 0 p q g

end Specs.JointAnalysis.AN11.MixedConvolution
