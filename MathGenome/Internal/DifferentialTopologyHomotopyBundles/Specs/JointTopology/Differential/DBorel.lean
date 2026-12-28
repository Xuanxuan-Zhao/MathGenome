import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

open Set Filter
open scoped ContDiff Topology
namespace JointTopology.Contracts

/-- The norm bound on the whole multilinear derivative controls all mixed
partials, since both coordinate vectors have norm one. -/
def parametricBorelType : Prop :=
  ∀ (K U : Set ℝ), IsCompact K → IsOpen U → K ⊆ U →
  ∀ a : ℕ → ℝ → ℝ, (∀ j, ContDiffOn ℝ ∞ (a j) U) →
  ∃ (V : Set ℝ) (θ : ℝ → ℝ) (e : ℕ → ℝ),
    IsOpen V ∧ K ⊆ V ∧ V ⊆ U ∧ ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧
    (θ =ᶠ[𝓝 0] fun _ => 1) ∧ (∀ j, 0 < e j) ∧
    let term := fun (j : ℕ) (p : ℝ × ℝ) =>
      a j p.1 / j.factorial * p.2 ^ j * θ (p.2 / e j)
    let F := fun p => ∑' j, term j p
    (∀ j, 0 < j → ∀ k : ℕ, k ≤ j / 2 → ∀ p : ℝ × ℝ, p.1 ∈ V →
      ‖iteratedFDeriv ℝ k (term j) p‖ ≤ (1/2 : ℝ)^j) ∧
    (∀ p : ℝ × ℝ, p.1 ∈ V → Summable (fun j => term j p)) ∧
    ContDiffOn ℝ ∞ F (V ×ˢ univ) ∧
    ∀ s ∈ V, ∀ j, iteratedDeriv j (fun t => F (s,t)) 0 = a j s

/-- Smooth up to the boundary in the sense of derivatives within the right half-plane. -/
def oneSidedExtensionType : Prop :=
  ∀ (K : Set ℝ) (W : Set (ℝ × ℝ)), IsCompact K → IsOpen W → K ×ˢ {0} ⊆ W →
  ∀ f : ℝ × ℝ → ℝ, ContDiffOn ℝ ∞ f (W ∩ {p | 0 ≤ p.2}) →
  ∃ (V : Set (ℝ × ℝ)) (g : ℝ × ℝ → ℝ), IsOpen V ∧ K ×ˢ {0} ⊆ V ∧ V ⊆ W ∧
    ContDiffOn ℝ ∞ g V ∧ EqOn g f (V ∩ {p | 0 ≤ p.2})

end JointTopology.Contracts
