import Mathlib.Basic.ENNReal.Basic
import Mathlib.Topology.Compactness.Compact

open scoped ENNReal

namespace Specs.JointAnalysis.AN03

universe u

def ContinuousFromBelowType :=
  ∀ {X : Type u}, (Set X → ℝ≥0∞) → Prop

def CapacityType :=
  ∀ {X : Type u} [TopologicalSpace X], (Set X → ℝ≥0∞) → Prop

def CapacitableType :=
  ∀ {X : Type u} [TopologicalSpace X], (Set X → ℝ≥0∞) → Set X → Prop

def ContinuousFromBelow {X : Type u} (c : Set X → ℝ≥0∞) : Prop :=
  ∀ E : ℕ → Set X, Monotone E → c (⋃ n, E n) = sSup (Set.range (fun n => c (E n)))

variable {X : Type u} [TopologicalSpace X]

def IsCapacity (c : Set X → ℝ≥0∞) : Prop :=
  c ∅ = 0 ∧ Monotone c ∧ ContinuousFromBelow c ∧
    ∀ K : Set X, IsCompact K → c K = sInf (c '' {U : Set X | K ⊆ U ∧ IsOpen U})

def IsCapacitable (c : Set X → ℝ≥0∞) (A : Set X) : Prop :=
  c A = sSup (c '' {K : Set X | K ⊆ A ∧ IsCompact K})

end Specs.JointAnalysis.AN03
