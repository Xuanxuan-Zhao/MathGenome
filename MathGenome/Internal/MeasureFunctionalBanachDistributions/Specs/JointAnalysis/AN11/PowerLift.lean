import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.TraceSeries
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.VerticalProfiles
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.WeightedSynthesis

noncomputable section
open MeasureTheory
open scoped ENNReal FourierTransform SchwartzMap
open P102.Specs.U3 (Euclidean WeakTempered Test)
open AN06.Fourier.Tempered (regularLp)
namespace Specs.JointAnalysis.AN11.PowerLift
open Diagonal PowerModel WeightedBlocks ScaledKernels VerticalProfiles
open Peetre (Represents)

def liftType : Prop :=
  ∃ η : SchwartzMap ℝ ℂ, η 0 = 1 ∧ HasCompactSupport (𝓕 η : SchwartzMap ℝ ℂ) ∧
  ∀ {n : ℕ}, 0 < n → ∀ {a : Axis (n+1)}, Valid a →
  (∃ ψ, Admissible (tangentialAxis a) ψ) ∧
  ∀ {ψ}, Admissible (tangentialAxis a) ψ →
  ∃ (E : WeakTempered n →ₗ[ℂ] WeakTempered (n+1)) (c C : ℝ), 0 < c ∧ 0 < C ∧
  ∀ {φ}, Admissible a φ → ∀ {γ s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] {t : Bool},
  besovRange a γ p q → (t = true → p < ∞) → sigma a γ p < s →
  ∃ K : ℝ≥0∞, K < ∞ ∧ ∀ h : WeakTempered n,
    let M := bSize 1 (s - sigma a γ p) p (if t then p else q) (blockFun ψ h)
    M < ∞ →
    (∃ u : ℕ → WeakTempered (n+1),
      (∀ j, Represents (u j) (profile a η (blockFun ψ h) j)) ∧
      (∀ j, Supported (u j) {ξ | rho a ξ ≤ C * 2^j ∧ (j ≠ 0 → c * 2^j ≤ rho a ξ)}) ∧
      ∀ τ : Test (n+1), HasSum (fun j => u j τ) (E h τ)) ∧
    size t (weight γ) s p q (blockFun φ (E h)) ≤ K * M ∧
    ∃ v, HasTrace φ (E h) p v ∧ regularLp v = h
end Specs.JointAnalysis.AN11.PowerLift
