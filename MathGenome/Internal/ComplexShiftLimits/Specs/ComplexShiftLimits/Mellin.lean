import Mathlib.Analysis.MellinTransform

open MeasureTheory Set
open scoped Topology ContDiff

namespace ComplexShiftLimits

/-- The log-coordinate profile on the line of real part `σ`. -/
noncomputable def mellinLogProfile (W : ℝ → ℂ) (σ : ℝ) (u : ℝ) : ℂ :=
  (Real.exp (σ * u) : ℂ) * W (Real.exp u)

/-- Smoothness and compact support on the positive half-line. Values outside the
half-line are irrelevant. -/
def IsSmoothMellinWeight (W : ℝ → ℂ) : Prop :=
  ContDiffOn ℝ ∞ W (Ioi 0) ∧
    ∃ a b : ℝ, 0 < a ∧ Function.support (Set.indicator (Ioi (0 : ℝ)) W) ⊆ Icc a b

namespace MellinSpec

/-- Mellin inversion with absolute convergence on both sides. -/
def InversionOnLine (W : ℝ → ℂ) (σ : ℝ) : Prop :=
  (∀ t : ℝ, MellinConvergent W ((σ : ℂ) + (t : ℂ) * Complex.I)) ∧
  Complex.VerticalIntegrable (mellin W) σ ∧
  ∀ x : ℝ, 0 < x →
    Integrable (fun t : ℝ =>
      (x : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I)) *
        mellin W ((σ : ℂ) + (t : ℂ) * Complex.I)) ∧
    mellinInv σ (mellin W) x = W x

def smoothWeightInversion : Prop :=
  ∀ W : ℝ → ℂ, IsSmoothMellinWeight W → ∀ σ : ℝ, InversionOnLine W σ

def smoothWeightDecay : Prop :=
  ∀ W : ℝ → ℂ, IsSmoothMellinWeight W →
    ∀ (a b : ℝ) (A : ℕ), ∃ C : ℝ, 0 ≤ C ∧
      ∀ σ ∈ Icc a b, ∀ t : ℝ,
        ‖mellin W ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C / (1 + |t|) ^ A

def endpointInversion : Prop :=
  ∀ W : ℝ → ℂ, ContDiff ℝ ∞ W → Function.support W ⊆ Icc 0 1 →
    InversionOnLine W 1 ∧
    ∀ t : ℝ, mellin W (1 + (t : ℂ) * Complex.I) =
      ∫ x in Icc (0 : ℝ) 1, (x : ℂ) ^ ((1 + (t : ℂ) * Complex.I) - 1) * W x

def endpointDecay : Prop :=
  ∀ W : ℝ → ℂ, ContDiff ℝ ∞ W → Function.support W ⊆ Icc 0 1 →
    ∀ A : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ,
      ‖mellin W (1 + (t : ℂ) * Complex.I)‖ ≤ C / (1 + |t|) ^ A

def endpointLogSchwartz : Prop :=
  ∀ W : ℝ → ℂ, ContDiff ℝ ∞ W → Function.support W ⊆ Icc 0 1 →
    ContDiff ℝ ∞ (mellinLogProfile W 1) ∧
    ∀ k n : ℕ, ∃ C : ℝ, ∀ u : ℝ,
      ‖u‖ ^ k * ‖iteratedDeriv n (mellinLogProfile W 1) u‖ ≤ C

end MellinSpec
end ComplexShiftLimits
