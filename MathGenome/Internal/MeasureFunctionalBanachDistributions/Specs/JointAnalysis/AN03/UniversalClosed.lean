import Mathlib.Topology.Constructions
import Mathlib.Topology.Order.Basic

namespace Specs.JointAnalysis.AN03.UniversalClosed

def exists_universal_closed : Prop :=
  ∃ U : Set ((ℕ → ℕ) × (ℕ → ℕ) × (ℕ → ℕ)), IsClosed U ∧
    ∀ F : Set ((ℕ → ℕ) × (ℕ → ℕ)), IsClosed F →
      ∃ a : ℕ → ℕ, ∀ p, (a, p) ∈ U ↔ p ∈ F

end Specs.JointAnalysis.AN03.UniversalClosed
