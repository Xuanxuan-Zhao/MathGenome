import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.Tests
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.TraceSeries

noncomputable section
open MeasureTheory
open scoped ENNReal SchwartzMap
open P102.Specs.U3 (Euclidean WeakTempered Test)
namespace Specs.JointAnalysis.AN11.Threshold
open Diagonal PowerModel WeightedBlocks TraceSeries

def endpointType : Prop :=
  ∀ {n : ℕ} {t : Bool} {a : Axis (n+1)} {γ : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)],
    besovRange a γ p q → (t = true → p < ∞) → (if t then p else q) = 1 →
    ∀ {φ}, Admissible a φ →
    (∃ C : ℝ≥0∞, C < ∞ ∧ ∀ f : WeakTempered (n+1),
      let M := size t (weight γ) (sigma a γ p) p q (blockFun φ f)
      M < ∞ → ∃ v, Absolute p (blockFun φ f) v ∧ ‖v‖ₑ ≤ C * M ∧
        ∀ ψ, Admissible a ψ → HasTrace ψ f p v) ∧
    ∀ f : Test (n+1), ∃ h : MemLp (slice f) p volume,
      HasTrace φ (AN06.Fourier.Tempered.regularFunction f.hasTemperateGrowth) p (h.toLp _)

/-- A single distribution test detects discontinuity at zero on Schwartz inputs.
Every norm ball contains a smooth input with the same nonzero pairing. -/
def failureType : Prop :=
  ∀ {n : ℕ} {t : Bool} {a : Axis (n+1)} {γ s : ℝ} {p q : ℝ≥0∞},
    besovRange a γ p q → (t = true → p < ∞) →
    (s < sigma a γ p ∨ (s = sigma a γ p ∧ 1 < if t then p else q)) →
    ∀ {φ}, Admissible a φ →
    ∃ ψ : Euclidean n → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) ψ ∧ HasCompactSupport ψ ∧
    ∃ z : ℂ, z ≠ 0 ∧ ∀ δ : ℝ≥0∞, 0 < δ → ∃ f : Test (n+1),
      size t (weight γ) s p q (blockFun φ (f : WeakTempered (n+1))) < δ ∧
      (∫ y, ψ y • slice f y) = z

/-- Even weak continuity at zero is impossible. The value at zero is forced
to be zero by agreement with ordinary restriction. -/
def noExtensionType : Prop :=
  ∀ {n : ℕ} {t : Bool} {a : Axis (n+1)} {γ s : ℝ} {p q : ℝ≥0∞},
    besovRange a γ p q → (t = true → p < ∞) →
    (s < sigma a γ p ∨ (s = sigma a γ p ∧ 1 < if t then p else q)) →
    ∀ {φ}, Admissible a φ →
    let N := fun u : WeakTempered (n+1) => size t (weight γ) s p q (blockFun φ u)
    ¬ ∃ T : {u // N u < ∞} → P102.U4.DistributionSpace (d := n) ℂ ⊤,
      (∀ (f : Test (n+1)) (hf : N f < ∞) (ψ : P102.U4.TestSpace (d := n) ℂ ⊤),
        T ⟨f,hf⟩ ψ = ∫ y, ψ y * slice f y) ∧
      (∀ (ψ : P102.U4.TestSpace (d := n) ℂ ⊤) (ε : ℝ), 0 < ε →
        ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ u : {u // N u < ∞}, N u.val < δ → ‖T u ψ‖ < ε)
end Specs.JointAnalysis.AN11.Threshold
