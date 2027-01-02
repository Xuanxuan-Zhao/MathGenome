import Mathlib.Topology.Compactness.Compact
import Mathlib.Data.Fintype.EquivFin

namespace PC2D1.TOP01.Covers
universe u v w
variable {X : Type u} {ι : Type v} {κ : Type w}

def IsCover (U : ι → Set X) : Prop := ∀ x, ∃ i, x ∈ U i

def OpenCover [TopologicalSpace X] (U : ι → Set X) : Prop :=
  IsCover U ∧ ∀ i, IsOpen (U i)

def Refines (V : κ → Set X) (U : ι → Set X) : Prop :=
  ∀ j, ∃ i, V j ⊆ U i

def OrderLE (U : ι → Set X) (r : ℕ) : Prop :=
  ∀ x, ∀ s : Finset ι, (∀ i ∈ s, x ∈ U i) → s.card ≤ r

def setFamily (S : Set (Set X)) : S → Set X := fun i => i.val

namespace Expected
open scoped Classical

def isCoverType := ∀ {X : Type u} {ι : Type v}, (ι → Set X) → Prop
def openCoverType := ∀ {X : Type u} {ι : Type v} [TopologicalSpace X], (ι → Set X) → Prop
def refinesType := ∀ {X : Type u} {ι : Type v} {κ : Type w}, (κ → Set X) → (ι → Set X) → Prop
def orderLEType := ∀ {X : Type u} {ι : Type v}, (ι → Set X) → ℕ → Prop
def setFamilyType := ∀ {X : Type u} (S : Set (Set X)), S → Set X

def orderLE_iff_card : Prop :=
  ∀ {X : Type u} {ι : Type v} [Fintype ι] (U : ι → Set X) (r : ℕ),
    OrderLE U r ↔ ∀ x, (Finset.univ.filter fun i => x ∈ U i).card ≤ r

def finite_reindex : Prop :=
  ∀ {X : Type u} {ι : Type v} {κ : Type w} [TopologicalSpace X] [Finite ι]
    (U : ι → Set X) (W : κ → Set X),
    ∃ (m : ℕ) (e : Fin m ≃ ι),
      (IsCover (U ∘ e) ↔ IsCover U) ∧
      (OpenCover (U ∘ e) ↔ OpenCover U) ∧
      (Refines (U ∘ e) W ↔ Refines U W) ∧
      (Refines W (U ∘ e) ↔ Refines W U) ∧
      ∀ r, OrderLE (U ∘ e) r ↔ OrderLE U r

def finite_subcover : Prop :=
  ∀ {X : Type u} {ι : Type v} [TopologicalSpace X], IsCompact (Set.univ : Set X) →
    ∀ U : ι → Set X, OpenCover U → ∃ t : Finset ι, ∀ x, ∃ i ∈ t, x ∈ U i

def compact_iff : Prop :=
  ∀ (X : Type u) [TopologicalSpace X], IsCompact (Set.univ : Set X) ↔
    ∀ {ι : Type u} (U : ι → Set X), OpenCover U → ∃ t : Finset ι, ∀ x, ∃ i ∈ t, x ∈ U i

end Expected
end PC2D1.TOP01.Covers
