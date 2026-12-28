import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.ScottFilterPoint
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.ScottData
import Mathlib.Topology.Compactness.Compact

open TopologicalSpace
universe u
namespace Specs.JointFoundations.FND07.HM

variable {X : Type u} [TopologicalSpace X]

def neighborhoods (K : Set X) : Set (Opens X) := {U | K ⊆ (U : Set X)}

def intersection (F : Set (Opens X)) : Set X := {x | ∀ U ∈ F, x ∈ U}

def saturated (K : Set X) : Prop := intersection (neighborhoods K) = K

def scottFilter (F : Set (Opens X)) : Prop :=
  ⊤ ∈ F ∧ IsUpperSet F ∧ (∀ U ∈ F, ∀ V ∈ F, U ⊓ V ∈ F) ∧
  @IsOpen (Opens X) (Topology.scott (Opens X) Set.univ) F

def criterion : Prop :=
  ∀ {Y : Type u} [TopologicalSpace Y] (F : Set (Opens Y)), IsUpperSet F →
    (@IsOpen (Opens Y) (Topology.scott (Opens Y) Set.univ) F ↔
      ∀ D : Set (Opens Y), D.Nonempty → DirectedOn (· ≤ ·) D →
        sSup D ∈ F → ∃ U ∈ D, U ∈ F)

def hofmannMislove : Prop :=
  ∀ {Y : Type u} [TopologicalSpace Y],
    (∀ S : Set (Opens Y),
      (∀ c ⊆ S, IsChain (· ≤ ·) c → ∃ W ∈ S, ∀ U ∈ c, U ≤ W) →
      ∃ W, Maximal (· ∈ S) W) →
    sober Y →
    (∀ K : Set Y, IsCompact K → saturated K →
      scottFilter (neighborhoods K) ∧ intersection (neighborhoods K) = K ∧
      (K.Nonempty ↔ ⊥ ∉ neighborhoods K)) ∧
    (∀ F : Set (Opens Y), scottFilter F →
      IsCompact (intersection F) ∧ saturated (intersection F) ∧
      neighborhoods (intersection F) = F ∧ ((intersection F).Nonempty ↔ ⊥ ∉ F)) ∧
    Antitone (neighborhoods (X := Y)) ∧ Antitone (intersection (X := Y)) ∧
    IsCompact (∅ : Set Y) ∧ saturated (∅ : Set Y) ∧
    scottFilter (Set.univ : Set (Opens Y)) ∧
    neighborhoods (∅ : Set Y) = Set.univ ∧ intersection (Set.univ : Set (Opens Y)) = ∅

end Specs.JointFoundations.FND07.HM
