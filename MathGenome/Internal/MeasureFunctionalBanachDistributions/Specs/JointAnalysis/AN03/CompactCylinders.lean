import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Topology.Instances.Nat

namespace Specs.JointAnalysis.AN03

def boundedSequencesCompact : Prop :=
  ∀ b : ℕ → ℕ, IsCompact {u : ℕ → ℕ | ∀ i, u i ≤ b i}

def prefixBoundsOfOpen : Prop :=
  ∀ (b : ℕ → ℕ) (V : Set (ℕ → ℕ)), IsOpen V →
    {u : ℕ → ℕ | ∀ i, u i ≤ b i} ⊆ V →
    ∃ m : ℕ, {u : ℕ → ℕ | ∀ i < m, u i ≤ b i} ⊆ V

end Specs.JointAnalysis.AN03
