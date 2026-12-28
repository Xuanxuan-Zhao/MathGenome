import Mathlib.Data.EReal.Basic
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Compactness.Compact

open scoped ENNReal

namespace Specs.FourVolumeAnalysis.AN17
universe u

def EquicoerciveType := ∀ {X : Type u} [MetricSpace X], (ℕ → X → ℝ≥0∞) → Prop

/-- Compare in EReal so that a negative threshold remains negative. -/
def Equicoercive {X : Type u} [MetricSpace X] (F : ℕ → X → ℝ≥0∞) : Prop :=
  ∀ t : ℝ, ∃ K : Set X, IsCompact K ∧
    (⋃ j, {x | (F j x : EReal) ≤ (t : EReal)}) ⊆ K

def sublevels_eq_empty_of_neg : Prop :=
  ∀ {X : Type u} (F : ℕ → X → ℝ≥0∞) {t : ℝ}, t < 0 →
    (⋃ j, {x | (F j x : EReal) ≤ (t : EReal)}) = ∅

end Specs.FourVolumeAnalysis.AN17
