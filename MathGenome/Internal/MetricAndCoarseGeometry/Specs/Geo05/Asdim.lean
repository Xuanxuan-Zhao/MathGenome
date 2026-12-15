import Mathlib.Data.ENat.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Topology.MetricSpace.Defs

open scoped ENNReal

namespace Specs.Geo05

universe u

def SetEDistType := ∀ (X : Type u) [MetricSpace X], Set X → Set X → ℝ≥0∞

/-- Infimum of the distances between all pairs from the two sets. -/
noncomputable def setEDist : SetEDistType := fun X _ s t =>
  ⨅ (x : s) (y : t), edist (x : X) (y : X)

def AsdimLEType := ∀ (X : Type u) [MetricSpace X], ℕ → Prop

/-- At each positive scale there is a uniformly bounded cover by separated families. -/
def AsdimLE : AsdimLEType := fun X _ n =>
  ∀ R : ℝ, 0 < R →
    ∃ (families : Fin (n + 1) → Set (Set X)) (B : ℝ),
      (∀ x : X, ∃ i, ∃ s ∈ families i, x ∈ s) ∧
      (∀ i, ∀ s ∈ families i, ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ B) ∧
      (∀ i, ∀ s ∈ families i, ∀ t ∈ families i, s ≠ t →
        ENNReal.ofReal R < setEDist X s t)

def AsdimType := ∀ (X : Type u) [MetricSpace X], ℕ∞

/-- The least finite dimension bound, with infinity when no such bound exists. -/
noncomputable def asdim : AsdimType := fun X _ => by
  classical
  exact if h : ∃ n, AsdimLE X n then (Nat.find h : ℕ∞) else ⊤

def SetEDistGTIff : Prop :=
  ∀ {X : Type u} [MetricSpace X] {s t : Set X} {R : ℝ}, 0 ≤ R →
    (ENNReal.ofReal R < setEDist X s t ↔
      ∃ S : ℝ, R < S ∧ ∀ x ∈ s, ∀ y ∈ t, S ≤ dist x y)

def AsdimLEMono : Prop :=
  ∀ {X : Type u} [MetricSpace X], Monotone (AsdimLE X)

def AsdimLEIff : Prop :=
  ∀ {X : Type u} [MetricSpace X] {n : ℕ}, asdim X ≤ (n : ℕ∞) ↔ AsdimLE X n

def AsdimEqTopIff : Prop :=
  ∀ {X : Type u} [MetricSpace X], asdim X = ⊤ ↔ ∀ n, ¬ AsdimLE X n

def AsdimEqOneIff : Prop :=
  ∀ {X : Type u} [MetricSpace X], asdim X = 1 ↔ AsdimLE X 1 ∧ ¬ AsdimLE X 0

end Specs.Geo05
