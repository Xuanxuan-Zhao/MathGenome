import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.TimeFrequency.Tiles
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! The finite-scale averaged multipliers in the proof of AN06-C01-11. -/

open MeasureTheory Set
open scoped ENNReal FourierTransform

set_option autoImplicit false

namespace Specs.FourierAN06.TimeFrequency

noncomputable section

/-- The symbol obtained by averaging over the fractional frequency coordinate. -/
def packetAverageB (φ : SchwartzMap ℝ ℂ) (z : ℝ) : ℝ :=
  ∫ r in (1 / 2 : ℝ)..1, ‖𝓕 (φ : ℝ → ℂ) (r - 1 / 4 - z)‖ ^ 2

/-- The normalization of the half-line multiplier obtained from this profile. -/
def packetAverageMass (φ : SchwartzMap ℝ ℂ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), packetAverageB φ t / t

/-- The selector is evaluated at the output point before taking the inverse Fourier integral. -/
def packetAverageOutput (φ : SchwartzMap ℝ ℂ) (N : ℝ → ℝ) (f : SchwartzMap ℝ ℂ)
    (lo hi : ℤ) (x : ℝ) : ℂ :=
  𝓕⁻ (fun η : ℝ => 𝓕 (f : ℝ → ℂ) η *
    (↑(∫ t in (2 : ℝ) ^ lo..(2 : ℝ) ^ (hi + 1),
      packetAverageB φ (t * (N x - η)) / t) : ℂ)) x

def PacketAverageBType := type_of% packetAverageB
def PacketAverageMassType := type_of% packetAverageMass
def PacketAverageOutputType := type_of% packetAverageOutput

def PacketAverageProfile : Prop :=
  ∀ φ : SchwartzMap ℝ ℂ, AdmissibleProfile φ →
    (∀ z, 0 ≤ packetAverageB φ z) ∧
    tsupport (packetAverageB φ) ⊆ Icc (1 / 8) (7 / 8) ∧
    IntegrableOn (fun t => packetAverageB φ t / t) (Ioi 0) ∧
    0 < packetAverageMass φ

def AdmissibleProfileExists : Prop :=
  ∃ φ : SchwartzMap ℝ ℂ, AdmissibleProfile φ

def PacketAverageBound : Prop :=
  ∀ (φ : SchwartzMap ℝ ℂ), AdmissibleProfile φ →
    ∀ p : ℝ, 1 < p → ∃ C : ℝ, 0 < C ∧
      ∀ (N : ℝ → ℝ) (f : SchwartzMap ℝ ℂ) (lo hi : ℤ),
        Measurable N → lo ≤ hi →
          MemLp (packetAverageOutput φ N f lo hi) (ENNReal.ofReal p) volume ∧
          eLpNorm (packetAverageOutput φ N f lo hi) (ENNReal.ofReal p) volume ≤
            ENNReal.ofReal C * eLpNorm (f : ℝ → ℂ) (ENNReal.ofReal p) volume

end

end Specs.FourierAN06.TimeFrequency
