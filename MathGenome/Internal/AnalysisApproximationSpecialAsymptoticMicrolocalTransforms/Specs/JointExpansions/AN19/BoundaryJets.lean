import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.TransmissionData
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

noncomputable section
open MeasureTheory
open scoped ContDiff
namespace JointExpansions.AN19.BoundaryJets
open Flat Transmission
variable {n : ℕ}

/-- Fourier transform of the actual zero extension, in split frequencies. -/
def input (u : E (n+1) → ℂ) (η : E n) (τ : ℝ) : ℂ :=
  fourier (ePlus (rPlus u)) (point η τ)

def sliceJet (u : E (n+1) → ℂ) (l : ℕ) (η : E n) (s : ℝ) : ℂ :=
  iteratedDerivWithin l (tangentialFourier u η) (Set.Ici 0) s

def inputError (u : E (n+1) → ℂ) (L : ℕ) (η : E n) (τ : ℝ) : ℂ :=
  input u η τ - ∑ l ∈ Finset.range L, sliceJet u l η 0 / (Complex.I * τ) ^ (l+1)

def Expected.slices : Prop :=
  ∀ {n : ℕ} (u : E (n+1) → ℂ), compactSmoothUpTo u →
    (∀ η, ContDiffOn ℝ ∞ (tangentialFourier u η) (Set.Ici 0)) ∧
    ∀ l B : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ η s, 0 ≤ s →
      ‖sliceJet u l η s‖ * rho η ^ B ≤ C

def Expected.inputExpansion : Prop :=
  ∀ {n : ℕ} (u : E (n+1) → ℂ), compactSmoothUpTo u →
    (∀ η, ContDiff ℝ ∞ (input u η)) ∧
    ∀ L k B : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ η τ, 1 ≤ |τ| →
      ‖iteratedDeriv k (inputError u L η) τ‖ * rho η ^ B * |τ| ^ (L+1+k) ≤ C

def jet (p : Sym (n+1)) (k : ℕ) (η : E n) (τ : ℝ) (y : E n) : ℂ :=
  closedPartials (List.replicate k (point (0 : E n) 1, 0)) p (point y 0, point η τ)

/-- A single sequence for both signs of τ. Index zero has order m-1. -/
def productError (m : ℤ) (p : Sym (n+1)) (u : E (n+1) → ℂ) (k : ℕ)
    (a : ℕ → E n → E n → ℂ) (L : ℕ) (η : E n) (τ : ℝ) (y : E n) : ℂ :=
  jet p k η τ y * input u η τ -
    ∑ j ∈ Finset.range L, a j η y * (Complex.I * τ) ^ (m - 1 - j)

def Expected.productExpansion : Prop :=
  ∀ {n : ℕ} (m : ℤ) (p : Sym (n+1)) (u : E (n+1) → ℂ),
    Transmitting m p → compactSmoothUpTo u → ∀ k : ℕ,
    ∃ a : ℕ → E n → E n → ℂ, (∀ j η, ContDiff ℝ ∞ (a j η)) ∧
      ∀ K : Set (E n), IsCompact K → ∀ (α : MI n) (B : ℕ),
        (∀ j, ∃ C : ℝ, 0 ≤ C ∧ ∀ η, ∀ y ∈ K,
          ‖partials (coords α) (a j η) y‖ * rho η ^ B ≤ C) ∧
        ∀ L : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ η τ, 2 * rho η ≤ |τ| → ∀ y ∈ K,
          ‖partials (coords α) (productError m p u k a L η τ) y‖ * rho η ^ B ≤
            C * |τ| ^ (m - 1 - L)

end JointExpansions.AN19.BoundaryJets
