import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.C01_01
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.BaireAlgebra

namespace PC2D1.FND06.Ellentuck
open Set TopologicalSpace

abbrev X := {f : ℕ → ℕ // StrictMono f}
def ordinary : TopologicalSpace X := inferInstance
def points (x : X) := range x.val

def Valid (s A : Set ℕ) : Prop :=
  s.Finite ∧ A.Infinite ∧ ∀ i ∈ s, ∀ j ∈ A, i < j

def cone (s A : Set ℕ) : Set X := {x | s ⊆ points x ∧ points x ⊆ s ∪ A}

def basics : Set (Set X) := {U | ∃ s A, Valid s A ∧ U = cone s A}

def fine : TopologicalSpace X := generateFrom basics

def CompletelyRamsey (E : Set X) : Prop :=
  ∀ s A, Valid s A → ∃ B ⊆ A, B.Infinite ∧ (cone s B ⊆ E ∨ Disjoint (cone s B) E)

def Avoidable (E : Set X) : Prop :=
  ∀ s A, Valid s A → ∃ B ⊆ A, B.Infinite ∧ Disjoint (cone s B) E

namespace Expected
def enumeration : Prop := Function.Bijective (fun x : X =>
  (⟨points x, infinite_range_of_injective x.property.injective⟩ : {A : Set ℕ // A.Infinite}))
def cone_eq : Prop := ∀ s A, Valid s A →
  cone s A = {x | ∃ B ⊆ A, B.Infinite ∧ points x = s ∪ B}
def polish : Prop := @PolishSpace X ordinary
def refinement : Prop := fine ≤ ordinary
attribute [local instance 2000] fine
def basis : Prop := IsTopologicalBasis basics
def open_ramsey : Prop := ∀ E : Set X, IsOpen E → CompletelyRamsey E
def nowhere_iff : Prop := ∀ E : Set X, IsNowhereDense E ↔ Avoidable E
def avoid_meagre : Prop := ∀ E : Set X, IsMeagre E → Avoidable E
def open_nonmeagre : Prop := ∀ E : Set X, IsOpen E → E.Nonempty → ¬ IsMeagre E
def baire_ramsey : Prop := ∀ E : Set X, BaireMeasurableSet E → CompletelyRamsey E
def contains_basic : Prop := ∀ E : Set X, BaireMeasurableSet E → ¬ IsMeagre E →
  ∃ U ∈ basics, U ⊆ E
def no_countable_base : Prop := ¬ SecondCountableTopology X
end Expected
end PC2D1.FND06.Ellentuck
