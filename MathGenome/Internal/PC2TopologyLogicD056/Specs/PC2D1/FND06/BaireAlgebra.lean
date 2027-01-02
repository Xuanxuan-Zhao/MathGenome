import Mathlib.Topology.Baire.BaireMeasurable

/-! FND06-C03-03. Use BaireMeasurableSet with the topology at hand,
including for groups and the finer topology on infinite subsets. -/
namespace PC2D1.FND06.BaireAlgebraSpec

open scoped symmDiff
universe u

def meagre_iff_countable_union : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] (s : Set X),
    IsMeagre s ↔ ∃ S : Set (Set X), (∀ t ∈ S, IsNowhereDense t) ∧ S.Countable ∧ s = ⋃₀ S

def baire_iff_open_symmDiff : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] (s : Set X),
    BaireMeasurableSet s ↔ ∃ U : Set X, IsOpen U ∧ IsMeagre (s ∆ U)

def baire_sigma_algebra : Prop :=
  ∀ (X : Type u) [TopologicalSpace X], ∃ m : MeasurableSpace X,
    borel X ≤ m ∧ ∀ s : Set X, @MeasurableSet X m s ↔ BaireMeasurableSet s

end PC2D1.FND06.BaireAlgebraSpec
