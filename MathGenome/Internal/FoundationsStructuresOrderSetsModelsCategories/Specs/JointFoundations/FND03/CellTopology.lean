import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Cells
import Mathlib.Topology.GDelta.Basic
import Mathlib.Topology.Order.IntermediateValue

open FirstOrder Set Topology JointFoundations.FND03
universe u v w
namespace Specs.JointFoundations.FND03

def cellTopology_type : Prop :=
  ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M] [LinearOrder M]
    [TopologicalSpace M] [OrderTopology M], OMinimal L M →
    ∀ {A : Set M} {n : ℕ} {C : Set (Power M n)} {F : Set (Fin n)}, Cell L A C F →
      A.Definable L C ∧ C.Nonempty ∧ IsLocallyClosed C ∧
      (F = univ → IsOpen C) ∧ (F ≠ univ → IsNowhereDense C)

def cellConnected_type : Prop :=
  ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M] [LinearOrder M]
    [TopologicalSpace M] [OrderTopology M], OMinimal L M →
    ∀ {A : Set M} {n : ℕ} {C : Set (Power M n)} {F : Set (Fin n)}, Cell L A C F →
    ∀ S ⊆ C, (univ : Set M).Definable L S →
      (∀ x ∈ S, S ∈ 𝓝[C] x) → (∀ x ∈ C \ S, C \ S ∈ 𝓝[C] x) →
      S.Nonempty → S = C

def cellProjection_type : Prop :=
  ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M] [LinearOrder M]
    [TopologicalSpace M] [OrderTopology M], OMinimal L M →
    ∀ {A : Set M} {n : ℕ} {C : Set (Power M n)} {F : Set (Fin n)}, Cell L A C F →
    ∃ (k : ℕ) (i : Fin k → Fin n), StrictMono i ∧ range i = F ∧
      let p := fun x : Power M n => x ∘ i
      Cell L A (p '' C) univ ∧ IsOpen (p '' C) ∧ Continuous p ∧
      A.Definable L ((fun x : Power M n => x ∘ Sum.elim id i) '' C) ∧
      ∃ g : Power M k → Power M n, ContinuousOn g (p '' C) ∧ InvOn g p C (p '' C)

def nowhereDenseOfCompatible_type : Prop :=
  ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M] [LinearOrder M]
    [TopologicalSpace M] [OrderTopology M], OMinimal L M →
    ∀ {A : Set M} {n : ℕ} {P : Set (Set (Power M n))} {S : Set (Power M n)},
      Cylindrical L A P → Compatible P S → interior S = ∅ → IsNowhereDense S

def nowhereDenseAt_type : Prop :=
  ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M] [LinearOrder M]
    [TopologicalSpace M] [OrderTopology M], OMinimal L M →
    ∀ {A : Set M} {n : ℕ}, decompositionAt_value L A n →
    ∀ {S : Set (Power M n)}, A.Definable L S → interior S = ∅ → IsNowhereDense S

end Specs.JointFoundations.FND03
