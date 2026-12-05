import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Convolution.Definitions
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Fourier.TemperedMultipliers
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Maximal.Balls
import Mathlib.Analysis.Distribution.Support

open MeasureTheory Metric
open scoped ENNReal ContDiff

namespace Specs.FourierAN06.Scales.PeetreMaximal

open Specs.AN06.Fourier (Euclidean Schwartz)
open Specs.AN06.Fourier.Tempered (fourier regularLp)

noncomputable section

def peetreType :=
  ∀ {d : ℕ}, ℤ → ℝ → (Euclidean d → ℂ) → Euclidean d → ℝ≥0∞

def peetre : peetreType := fun j a g x =>
  ⨆ y, ENNReal.ofReal (‖g (x - y)‖ / (1 + (2 : ℝ) ^ j * ‖y‖) ^ a)

def scaledKernelType := ∀ {d : ℕ}, ℤ → Schwartz d → Euclidean d → ℂ

def scaledKernel : scaledKernelType := fun {d} j L x =>
  (((2 : ℝ) ^ j) ^ d : ℝ) • L ((2 : ℝ) ^ j • x)

def frequencySupportInType :=
  ∀ {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)],
    Lp ℂ p (volume : Measure (Euclidean d)) → ℝ → Prop

/-- The Fourier transform vanishes on tests supported off the closed frequency ball. -/
def frequencySupportIn : frequencySupportInType := fun {d} {_} [_] g R =>
  Distribution.IsVanishingOn (⇑(fourier d (regularLp g))) (closedBall 0 R)ᶜ

def bandLimitedEstimateType : Prop :=
  ∀ (d : ℕ), 0 < d → ∀ (a C : ℝ), 2 * (d : ℝ) < a → 0 < C →
    ∃ A : ℝ, 0 < A ∧
      ∀ (j : ℤ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (g : Lp ℂ p (volume : Measure (Euclidean d))),
        frequencySupportIn g (C * (2 : ℝ) ^ j) →
        ∃ u : Euclidean d → ℂ, u =ᵐ[volume] (g : Euclidean d → ℂ) ∧
          ContDiff ℝ ∞ u ∧ (∃ B : ℝ, ∀ x, ‖u x‖ ≤ B) ∧
          ∀ x, peetre j a u x < ⊤ ∧
            peetre j a u x ≤ ENNReal.ofReal A *
              (Specs.AN06.Maximal.centeredBallMaximal (fun y => Real.sqrt ‖u y‖) x) ^ 2

def kernelEstimateType : Prop :=
  ∀ (d : ℕ), 0 < d → ∀ (a : ℝ), 2 * (d : ℝ) < a →
    ∀ L : Schwartz d, ∃ A : ℝ, 0 < A ∧
      ∀ (j : ℤ) (g : Euclidean d → ℂ), Continuous g → (∃ B : ℝ, ∀ x, ‖g x‖ ≤ B) →
        ∀ x, peetre j a (Specs.AN06.Convolution.convolution (scaledKernel j L) g) x ≤
          ENNReal.ofReal A * peetre j a g x

/-- A fixed pair of seminorms of the profiles controls the convolution constants
for every family of rescaled Schwartz kernels. -/
def uniformKernelEstimateType : Prop :=
  ∀ (d : ℕ), 0 < d → ∀ (a : ℝ), 2 * (d : ℝ) < a →
    ∃ N : ℕ, ∀ B : ℝ, 0 ≤ B → ∃ A : ℝ, 0 < A ∧
      ∀ (j : ℤ) (L : Schwartz d),
        SchwartzMap.seminorm ℝ 0 0 L ≤ B → SchwartzMap.seminorm ℝ N 0 L ≤ B →
        ∀ (g : Euclidean d → ℂ), Continuous g → (∃ D : ℝ, ∀ x, ‖g x‖ ≤ D) →
          ∀ x, peetre j a (Specs.AN06.Convolution.convolution (scaledKernel j L) g) x ≤
            ENNReal.ofReal A * peetre j a g x

end

end Specs.FourierAN06.Scales.PeetreMaximal
