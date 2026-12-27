import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.WeightedComplete
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.WeightedSynthesis

noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology
open P102.Specs.U3 (Euclidean Test WeakTempered)
namespace Specs.JointAnalysis.AN11.D02_04
open Diagonal ScaledKernels Peetre WeightedComplete

/-- Quasi-norm laws on the finite part of the extended block functional.
The power inequality is stated even on the ambient distribution space. -/
def quasiNormType : Prop := ∀ {d : ℕ} [NeZero d] {a : Axis d}, Valid a →
    ∀ {φ : ℕ → Symbol d}, Admissible a φ → ∀ {w}, Allowed a w →
    ∀ (s : ℝ) {p q : ℝ≥0∞}, 0 < p → 0 < q → ∀ F : Bool, (F = true → p < ∞) →
    let N := fun u => mixed w s p q F (blockFun φ u)
    let S := if F then TriebelLizorkin a φ w s p q else Besov a φ w s p q
    (∀ u, u ∈ S ↔ N u < ∞) ∧
    (∀ u, N u = 0 ↔ u = 0) ∧
    (∀ (z : ℂ) u, N (z • u) = ‖z‖ₑ * N u) ∧
    (∀ u v, N (u + v) ^ power p q ≤ N u ^ power p q + N v ^ power p q) ∧
    (∀ u ∈ S, ∀ v ∈ S, u + v ∈ S) ∧
    (∀ (z : ℂ) u, u ∈ S → z • u ∈ S)

def boundedSum {d : ℕ} (N : WeakTempered d → ℝ≥0∞) (B : ℝ≥0∞)
    (v : ℕ → WeakTempered d) : Prop :=
  ∃ f : WeakTempered d, (∀ η : Test d, HasSum (fun j => v j η) (f η)) ∧
    N f < ∞ ∧ N f ≤ B

def synthesisType : Prop := ∀ {d : ℕ} [NeZero d] {a : Axis d}, Valid a →
  ∀ {φ : ℕ → Symbol d}, Admissible a φ → ∀ {w}, Allowed a w →
  ∀ (s : ℝ) {p q : ℝ≥0∞}, 0 < p → 0 < q → ∀ F : Bool, (F = true → p < ∞) →
  ∀ (c C : ℝ), 0 < c → 0 < C →
  let M := mixed w s p q F
  let N := fun f => M (blockFun φ f)
  let inputs := fun (u : ℕ → WeakTempered d) (g : Family d) =>
    (∀ j, Represents (u j) (g j)) ∧
    (∀ j, Supported (u j) {ξ | rho a ξ ≤ C * 2^j ∧ (j ≠ 0 → c * 2^j ≤ rho a ξ)}) ∧
    M g < ∞
  (∃ K : ℝ≥0∞, K < ∞ ∧ ∀ u g, inputs u g → boundedSum N (K * M g) u) ∧
  ∀ ψ : ℕ → Symbol d, (∃ m : Symbol d, (∀ᶠ x in 𝓝 0, m.val x = 0) ∧
      ∀ j : ℕ, ψ (j+1) = rescale a (j+1) m) →
    ∃ K : ℝ≥0∞, K < ∞ ∧ ∀ u g, inputs u g →
      boundedSum N (K * M g) (fun j => block ψ j (u j))

def theoremType : Prop :=
  quasiNormType ∧ WeightedComplete.blocksType ∧ WeightedSynthesis.independenceType ∧
    WeightedSynthesis.kernelsType ∧ synthesisType

end Specs.JointAnalysis.AN11.D02_04
