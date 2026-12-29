import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Topology.MetricSpace.Basic

open MeasureTheory Set TopologicalSpace
namespace A056.Transport.SelectorTree

variable {A B : Type*} [TopologicalSpace A] [MeasurableSpace A] [MetricSpace B]

/-- Strings are stored newest index first, so the child at index i is i :: s. -/
noncomputable def cell (c : ℕ → B) : List ℕ → Set B
  | [] => univ
  | i :: s => cell c s ∩ Metric.closedBall (c i) ((1 / 2 : ℝ) ^ (s.length + 1))

def projection (F : Set (A × B)) (c : ℕ → B) (s : List ℕ) : Set A :=
  {a | ∃ b ∈ cell c s, (a,b) ∈ F}

def failures (H : List ℕ → Set A) : Set A :=
  ⋃ s, H s \ ⋃ i, H (i :: s)

/-- Properties needed to choose a measurable branch off one null set. -/
structure IsTree (ξ : Measure A) (F : Set (A × B)) (c : ℕ → B)
    (H : List ℕ → Set A) : Prop where
  dense : DenseRange c
  closed : ∀ s, IsClosed (cell c s)
  nested : ∀ s i, cell c (i :: s) ⊆ cell c s
  cover : ∀ s, cell c s = ⋃ i, cell c (i :: s)
  proj_cover : ∀ s, projection F c s = ⋃ i, projection F c (i :: s)
  root : H [] = univ
  measurable : ∀ s, MeasurableSet (H s)
  contains : ∀ s, projection F c s ⊆ H s
  adherent : ∀ s, H s ⊆ closure (projection F c s)
  mass : ∀ s, ξ (H s) = ξ (projection F c s)
  decreasing : ∀ s i, H (i :: s) ⊆ H s
  exceptional : ξ (failures H) = 0

/-- The hull construction works even before closedness and completeness
are used in passing to the branch limit. -/
def statement : Prop :=
  ∀ {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [SeparableSpace Y] [Nonempty Y]
    (ξ : Measure X) [IsProbabilityMeasure ξ] (F : Set (X × Y)),
    (∀ x, ∃ y, (x,y) ∈ F) →
    ∃ (c : ℕ → Y) (H : List ℕ → Set X), IsTree ξ F c H

end A056.Transport.SelectorTree
