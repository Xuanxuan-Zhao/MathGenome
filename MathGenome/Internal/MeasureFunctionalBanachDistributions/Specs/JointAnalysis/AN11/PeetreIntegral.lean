import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.ScaledKernels

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
open P102.Specs.U3 (Euclidean WeakTempered)
namespace Specs.JointAnalysis.AN11.Peetre
open Diagonal ScaledKernels
variable {d : ℕ}

def weight (a : Axis d) (j : ℕ) (b : ℝ) (y : Euclidean d) :=
  (1 + (2 : ℝ)^j * rho a y) ^ b

def maximalRatio (a : Axis d) (j : ℕ) (b : ℝ) (g : Euclidean d → ℂ) (x : Euclidean d) :=
  ⨆ y, ENNReal.ofReal (‖g (x-y)‖ / weight a j b y)

def potential (a : Axis d) (j : ℕ) (b r : ℝ) (g : Euclidean d → ℂ) (x : Euclidean d) :=
  ∫⁻ u, ENNReal.ofReal (((2 : ℝ)^j)^Q a * (‖g u‖ / weight a j b (x-u)) ^ r)

def shells (a : Axis d) (j : ℕ) (b r : ℝ) (g : Euclidean d → ℂ) (x : Euclidean d) :=
  ∑' l : ℕ, ENNReal.ofReal (((2 : ℝ)^l)^(Q a - b*r)) *
    ∫⁻ u, ENNReal.ofReal (‖g u‖ ^ r) ∂cond volume (box a x ((2 : ℝ)^l / 2^j))

def Represents (u : WeakTempered d) (g : Euclidean d → ℂ) :=
  ∃ h : g.HasTemperateGrowth, AN06.Fourier.Tempered.regularFunction h = u

def estimateType : Prop := ∀ {d : ℕ} [NeZero d] {a : Axis d}, Valid a →
  ∀ (C₀ b r : ℝ), 0 < r → r < 1 → Q a / r < b →
  ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ (j : ℕ) (u : WeakTempered d),
    Supported u {ξ | rho a ξ ≤ C₀ * 2^j} →
    (∃ g, Represents u g) ∧ ∀ g, Represents u g → ∀ x, maximalRatio a j b g x < ∞ →
      maximalRatio a j b g x ^ r ≤ ENNReal.ofReal C * potential a j b r g x ∧
      potential a j b r g x ≤ ENNReal.ofReal D * shells a j b r g x
end Specs.JointAnalysis.AN11.Peetre
