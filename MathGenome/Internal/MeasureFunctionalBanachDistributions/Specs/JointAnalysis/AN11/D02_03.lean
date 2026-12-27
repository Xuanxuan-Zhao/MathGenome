import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.PeetreGrowth

noncomputable section
open MeasureTheory
open scoped ENNReal
open P102.Specs.U3 (Euclidean Test WeakTempered)
namespace Specs.JointAnalysis.AN11.Peetre
open Diagonal ScaledKernels

def poweredType : Prop := ∀ {d : ℕ} [NeZero d] {a : Axis d}, Valid a →
  ∀ C₀ b r : ℝ, 0 < r → r < 1 → Q a / r < b →
  ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ (j : ℕ) (u : WeakTempered d),
    Supported u {ξ | rho a ξ ≤ C₀ * 2^j} →
    ∀ g, Represents u g →
    (MemLp g ∞ volume ∨ ∃ (p : ℝ) (w : Euclidean d → ℝ),
      r < p ∧ Ah a (p/r) w ∧ MemLp g (ENNReal.ofReal p) (weighted w)) →
    ∀ x, maximalRatio a j b g x < ∞ ∧
      maximalRatio a j b g x ≤ C * maximal a (fun z => (↑(‖g z‖ ^ r) : ℂ)) x ^ (1/r)

def convolutionType : Prop := ∀ {d : ℕ} [NeZero d] {a : Axis d}, Valid a →
  ∀ b : ℝ, 0 ≤ b → ∀ F : Set (Test d),
  (∀ k n : ℕ, ∃ B : ℝ, ∀ L ∈ F, SchwartzMap.seminorm ℂ k n L ≤ B) →
  ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ L ∈ F, ∀ (j : ℕ) (g : Euclidean d → ℂ) (x : Euclidean d),
    maximalRatio a j b (fun z => ∫ v,
      ((((2 : ℝ)^j)^Q a) • L (dilation a (2^j) v)) * g (z-v)) x ≤
      C * maximalRatio a j b g x
end Specs.JointAnalysis.AN11.Peetre
