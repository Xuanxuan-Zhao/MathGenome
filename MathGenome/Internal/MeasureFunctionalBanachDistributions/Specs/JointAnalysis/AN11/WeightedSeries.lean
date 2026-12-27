import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.PeetreGrowth

noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology
open P102.Specs.U3 (Euclidean Test WeakTempered)
namespace Specs.JointAnalysis.AN11.WeightedSeries
open Diagonal ScaledKernels Peetre

/-- A summable common majorant times a continuous seminorm gives absolute
convergence uniformly on every bounded family of tests. -/
def Converges {d : ℕ} (v : ℕ → WeakTempered d) : Prop :=
  (∃ P : Seminorm ℂ (Test d), Continuous P ∧ ∀ j : ℕ, ∀ η : Test d,
    ‖v j η‖ ≤ ((2 : ℝ)^j)⁻¹ * P η) ∧
  ∃ u : WeakTempered d, ∀ η : Test d, HasSum (fun j => v j η) (u η)

def synthesisType : Prop := ∀ {d : ℕ} [NeZero d] {a : Axis d}, Valid a →
  ∀ {w : Euclidean d → ℝ}, Allowed a w →
  ∀ (s : ℝ) {p q : ℝ≥0∞}, 0 < p → 0 < q →
  ∀ (c C : ℝ), 0 < c → 0 < C →
  ∀ (u : ℕ → WeakTempered d) (g : ℕ → Euclidean d → ℂ),
  (∀ j, Represents (u j) (g j)) →
  (∀ j, Supported (u j) {ξ | rho a ξ ≤ C * 2^j ∧ (j ≠ 0 → c * 2^j ≤ rho a ξ)}) →
  (bSize w s p q g < ∞ ∨ (p < ∞ ∧ fSize w s p q g < ∞)) →
  Converges u ∧ ∀ ψ : ℕ → Symbol d,
    (∃ m : Symbol d, (∀ᶠ x in 𝓝 0, m.val x = 0) ∧
      ∀ j : ℕ, ψ (j+1) = rescale a (j+1) m) →
    Converges (fun j => block ψ j (u j))

def resolutionType : Prop := ∀ {d : ℕ} [NeZero d] {a : Axis d}, Valid a →
  ∀ {φ : ℕ → Symbol d}, Admissible a φ → ∀ (u : WeakTempered d) (η : Test d),
    HasSum (fun j => block φ j u η) (u η)

end Specs.JointAnalysis.AN11.WeightedSeries
