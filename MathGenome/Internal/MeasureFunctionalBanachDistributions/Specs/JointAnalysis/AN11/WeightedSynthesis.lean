import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.WeightedSeries
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.WeightedBlocks

noncomputable section
open Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
open P102.Specs.U3 (Euclidean Test WeakTempered)
namespace Specs.JointAnalysis.AN11.WeightedSynthesis
open Diagonal ScaledKernels Peetre WeightedBlocks

def synthesisType : Prop := ∀ {d : ℕ} [NeZero d] {a : Axis d}, Valid a →
  ∀ {φ : ℕ → Symbol d}, Admissible a φ → ∀ {w}, Allowed a w →
  ∀ (s : ℝ) {p q : ℝ≥0∞}, 0 < p → 0 < q → ∀ t : Bool, (t = true → p ≠ ∞) →
  ∀ (c C : ℝ), 0 < c → 0 < C →
  ∀ ψ : ℕ → Symbol d, (∃ m : Symbol d, (∀ᶠ x in 𝓝 0, m.val x = 0) ∧
    ∀ j : ℕ, ψ (j+1) = rescale a (j+1) m) →
  ∃ K : ℝ≥0∞, K < ∞ ∧
  ∀ (u : ℕ → WeakTempered d) (g : ℕ → Euclidean d → ℂ),
  (∀ j, Represents (u j) (g j)) →
  (∀ j, Supported (u j) {ξ | rho a ξ ≤ C * 2^j ∧ (j ≠ 0 → c * 2^j ≤ rho a ξ)}) →
  size t w s p q g < ∞ →
  ∀ v : WeakTempered d, ((∀ η : Test d, HasSum (fun j => u j η) (v η)) ∨
    (∀ η : Test d, HasSum (fun j => block ψ j (u j) η) (v η))) →
  size t w s p q (blockFun φ v) ≤ K * size t w s p q g

def independenceType : Prop := ∀ {d : ℕ} [NeZero d] {a : Axis d}, Valid a →
  ∀ {φ θ : ℕ → Symbol d}, Admissible a φ → Admissible a θ → ∀ {w}, Allowed a w →
  ∀ (s : ℝ) {p q : ℝ≥0∞}, 0 < p → 0 < q → ∀ t : Bool, (t = true → p ≠ ∞) →
  ∃ K : ℝ≥0∞, K < ∞ ∧ ∀ u : WeakTempered d,
    size t w s p q (blockFun φ u) ≤ K * size t w s p q (blockFun θ u) ∧
    size t w s p q (blockFun θ u) ≤ K * size t w s p q (blockFun φ u)

def kernelsType : Prop := ∀ {d : ℕ} [NeZero d] {a : Axis d}, Valid a →
  ∀ {φ : ℕ → Symbol d}, Admissible a φ →
  (∀ (u : WeakTempered d) j x, ∃ η : Test d, (∀ y, η y = kernel (φ j) (x-y)) ∧
    blockFun φ u j x = u η) ∧
  ∃ L : Test d, ∀ j : ℕ, j ≠ 0 →
    (∀ x, kernel (φ j) x = (((2 : ℝ)^j)^Q a : ℝ) • L (dilation a (2^j) x)) ∧
    ∀ (n : ℕ) (v : Fin n → Euclidean d),
      (∫ x : Euclidean d, (∏ i, ⟪x, v i⟫) • kernel (φ j) x) = 0

end Specs.JointAnalysis.AN11.WeightedSynthesis
