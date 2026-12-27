import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.D04_05

open scoped ENNReal

namespace JointAnalysis.AN03

universe u

/-- Continuity from below on arbitrary increasing sequences of subsets. -/
def ContinuousFromBelow {X : Type u} (c : Set X → ℝ≥0∞) : Prop :=
  Specs.JointAnalysis.AN03.ContinuousFromBelow c

variable {X : Type u} [TopologicalSpace X]

/-- AN03-D04-05. Capacity with outer regularity on compact sets. -/
def IsCapacity (c : Set X → ℝ≥0∞) : Prop :=
  c ∅ = 0 ∧ Monotone c ∧ ContinuousFromBelow c ∧
    ∀ K : Set X, IsCompact K → c K = sInf (c '' {U : Set X | K ⊆ U ∧ IsOpen U})

/-- AN03-D04-05. Approximation of the value on A by compact subsets of A. -/
def IsCapacitable (c : Set X → ℝ≥0∞) (A : Set X) : Prop :=
  Specs.JointAnalysis.AN03.IsCapacitable c A

end JointAnalysis.AN03
