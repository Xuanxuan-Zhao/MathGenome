import Mathlib.Data.ENat.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.Sets.Opens

namespace Specs.JointGeometry.CoverDimension

open TopologicalSpace

universe u v

variable (X : Type u) [TopologicalSpace X]

/-- A point is counted once for each index of a cover member containing it. -/
noncomputable def multiplicityValue {ι : Type v} [Fintype ι]
    (U : ι → Opens X) (x : X) : ℕ := by
  classical
  exact (Finset.univ.filter fun i ↦ x ∈ U i).card

def multiplicityType :=
  ∀ (X : Type u) [TopologicalSpace X] {ι : Type v} [Fintype ι], (ι → Opens X) → X → ℕ

def dimensionLEType :=
  ∀ (X : Type u) [TopologicalSpace X] [MetrizableSpace X] [CompactSpace X] [Nonempty X],
    ℕ → Prop

/-- The finite open-cover test for Lebesgue covering dimension at most `d`. -/
def dimensionLEValue [MetrizableSpace X] [CompactSpace X] [Nonempty X]
    (d : ℕ) : Prop :=
  ∀ (n : ℕ) (U : Fin n → Opens X), (∀ x : X, ∃ i, x ∈ U i) →
    ∃ (m : ℕ) (V : Fin m → Opens X),
      (∀ x : X, ∃ j, x ∈ V j) ∧
      (∀ j, ∃ i, V j ≤ U i) ∧
      (∀ x : X, multiplicityValue X V x ≤ d + 1)

def dimensionType :=
  ∀ (X : Type u) [TopologicalSpace X] [MetrizableSpace X] [CompactSpace X] [Nonempty X], ℕ∞

/-- The least finite bound, with infinity for spaces having no finite bound. -/
noncomputable def dimensionValue [MetrizableSpace X] [CompactSpace X] [Nonempty X] :
    ℕ∞ := by
  classical
  exact if h : ∃ d, dimensionLEValue X d then (Nat.find h : ℕ∞) else ⊤

def dimensionLeIffType : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [MetrizableSpace X] [CompactSpace X] [Nonempty X]
    (d : ℕ), dimensionValue X ≤ (d : ℕ∞) ↔ dimensionLEValue X d

def dimensionEqIffIsLeastType : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [MetrizableSpace X] [CompactSpace X] [Nonempty X]
    (d : ℕ), dimensionValue X = (d : ℕ∞) ↔ IsLeast {n | dimensionLEValue X n} d

def dimensionEqTopIffType : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [MetrizableSpace X] [CompactSpace X] [Nonempty X],
    dimensionValue X = ⊤ ↔ ¬ ∃ d, dimensionLEValue X d

/-- The finite test agrees with the definition using arbitrary open covers. -/
def dimensionLEIffOpenCoversType : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [MetrizableSpace X] [CompactSpace X] [Nonempty X]
    (d : ℕ), dimensionLEValue X d ↔
    ∀ (ι : Type v) (U : ι → Opens X), (∀ x : X, ∃ i, x ∈ U i) →
      ∃ (m : ℕ) (V : Fin m → Opens X),
        (∀ x : X, ∃ j, x ∈ V j) ∧
        (∀ j, ∃ i, V j ≤ U i) ∧
        (∀ x : X, multiplicityValue X V x ≤ d + 1)

end Specs.JointGeometry.CoverDimension
