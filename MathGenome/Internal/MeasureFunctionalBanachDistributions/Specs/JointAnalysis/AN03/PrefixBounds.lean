import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.D04_05
import Mathlib.Topology.Constructions
import Mathlib.Topology.Order

open scoped ENNReal

namespace Specs.JointAnalysis.AN03

universe u

def PrefixBounds : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] (f : (ℕ → ℕ) → X) (c : Set X → ℝ≥0∞)
    (t : ℝ≥0∞), Continuous f → Monotone c → ContinuousFromBelow c →
    0 < t → t < ⊤ → t < c (Set.range f) →
    ∃ b : ℕ → ℕ, ∀ n : ℕ, t < c (f '' {v | ∀ i < n, v i ≤ b i})

end Specs.JointAnalysis.AN03
