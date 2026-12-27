import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.PowerModel
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.WeightedBlocks

noncomputable section
open MeasureTheory
open scoped ENNReal
open P102.Specs.U3 (Euclidean WeakTempered)
namespace Specs.JointAnalysis.AN11.TraceBlocks
open Diagonal PowerModel WeightedBlocks ScaledKernels

def supportType : Prop := ∀ {n : ℕ}, 0 < n → ∀ {a : Axis (n+1)}, Valid a →
  ∀ (R : ℝ) (j : ℕ) (u : WeakTempered (n+1)), Supported u {ξ | rho a ξ ≤ R * 2^j} →
  ∀ g, Peetre.Represents u g → ∃ v : WeakTempered n,
    Supported v {ξ | rho (tangentialAxis a) ξ ≤ R * 2^j} ∧ Peetre.Represents v (slice g)

def singleType : Prop := ∀ {n : ℕ} {a : Axis (n+1)} {γ : ℝ} {p : ℝ≥0∞},
  besovRange a γ p 1 → ∀ R : ℝ, ∃ C : ℝ≥0∞, C < ∞ ∧
  ∀ (j : ℕ) (u : WeakTempered (n+1)), Supported u {ξ | rho a ξ ≤ R * 2^j} →
  ∀ g, Peetre.Represents u g →
    eLpNorm (slice g) p volume ≤ C * factor (sigma a γ p) j * eLpNorm g p (spatial (weight γ) p)

def sequenceType : Prop := ∀ {n : ℕ} {a : Axis (n+1)} {γ : ℝ} {p q : ℝ≥0∞},
  triebelRange a γ p q → ∀ R s : ℝ, ∃ C : ℝ≥0∞, C < ∞ ∧
  ∀ g, Balls a R g →
    eLpNorm (fun j => factor (s - sigma a γ p) j * eLpNorm (slice (g j)) p volume)
      p Measure.count ≤ C * fSize (weight γ) s p q g
end Specs.JointAnalysis.AN11.TraceBlocks
