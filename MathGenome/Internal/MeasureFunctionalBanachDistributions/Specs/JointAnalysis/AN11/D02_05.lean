import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.D02_01

noncomputable section
open MeasureTheory
open scoped ENNReal
open P102.Specs.U3 (Euclidean WeakTempered)
open Specs.JointAnalysis.AN11.Diagonal
namespace Specs.JointAnalysis.AN11.Potential

variable {d : ℕ}

/-- Equality of the Fourier distribution with a locally L² function on test functions. -/
def Represents (u : WeakTempered d) (g : Euclidean d → ℂ) : Prop :=
  (∀ K : Set (Euclidean d), IsCompact K → MemLp g 2 (volume.restrict K)) ∧
  ∀ ψ : Symbol d, AN06.Fourier.Tempered.fourier d u
    (ψ.property.2.toSchwartzMap ψ.property.1) = ∫ ξ, ψ.val ξ * g ξ

def alternate (a : Axis d) (ξ : Euclidean d) : ℝ :=
  Real.sqrt (1 + ∑ i, |ξ i| ^ (2 / a i))

def energy (s : ℝ) (r : Euclidean d → ℝ) (g : Euclidean d → ℂ) :=
  ∫⁻ ξ, ENNReal.ofReal (r ξ ^ (2*s)) * ‖g ξ‖ₑ ^ 2

def characterization (a : Axis d) (φ : ℕ → Symbol d) (s : ℝ)
    (r : Euclidean d → ℝ) : Prop :=
  ∃ C : ℝ≥0∞, 0 < C ∧ C < ∞ ∧ ∀ u : WeakTempered d,
    (u ∈ Besov a φ 1 s 2 2 ↔ ∃ g, Represents u g ∧ energy s r g < ∞) ∧
    ∀ g, Represents u g →
      bSize 1 s 2 2 (blockFun φ u) ^ 2 ≤ C * energy s r g ∧
      energy s r g ≤ C * bSize 1 s 2 2 (blockFun φ u) ^ 2

def scale : Prop := ∀ {d : ℕ} [NeZero d] {a : Axis d} {φ : ℕ → Symbol d},
  Valid a → Admissible a φ → ∀ s : ℝ,
  Besov a φ 1 s 2 2 = TriebelLizorkin a φ 1 s 2 2 ∧
  (∀ u, bSize 1 s 2 2 (blockFun φ u) = fSize 1 s 2 2 (blockFun φ u)) ∧
  characterization a φ s (fun ξ => 1 + rho a ξ) ∧ characterization a φ s (alternate a)

end Specs.JointAnalysis.AN11.Potential
