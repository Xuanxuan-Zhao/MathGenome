import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.SequenceTrees
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.InductiveDimension.Classes

/-! Use the product spaces and words of FND05.SequenceTrees, Mathlib's
PolishSpace, StandardBorelSpace and ZeroDimensionalSpace, and the inherited
measurable space on subtypes. A specified Polish presentation must also
satisfy BorelSpace when a measurable structure is already given. -/
namespace PC2D1.FND06.Spaces
open TopologicalSpace
universe u v

variable {X : Type u} {Y : Type v}

def sectionAt (P : Set (X × Y)) (x : X) : Set Y := {y | (x, y) ∈ P}

def dom (P : Set (X × Y)) : Set X := {x | (sectionAt P x).Nonempty}

/-- G uniformizes P on its entire domain. -/
def IsUniformization (P G : Set (X × Y)) : Prop :=
  G ⊆ P ∧ ∀ x ∈ dom P, ∃! y, (x, y) ∈ G

namespace Expected

def sectionAtType := {X : Type u} → {Y : Type v} → Set (X × Y) → X → Set Y
def domType := {X : Type u} → {Y : Type v} → Set (X × Y) → Set X
def IsUniformizationType := {X : Type u} → {Y : Type v} → Set (X × Y) → Set (X × Y) → Prop

def polish_iff : Prop :=
  ∀ (X : Type u) [TopologicalSpace X],
    PolishSpace X ↔ SeparableSpace X ∧ IsCompletelyMetrizableSpace X

def standardBorel_iff : Prop :=
  ∀ (X : Type u) [m : MeasurableSpace X],
    StandardBorelSpace X ↔ ∃ t : TopologicalSpace X, @PolishSpace X t ∧ m = @borel X t

def zeroDimensional_iff : Prop :=
  ∀ (X : Type u) [TopologicalSpace X],
    ZeroDimensionalSpace X ↔ IsTopologicalBasis {s : Set X | IsClopen s}

def measurableSet_trace_iff : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] (D : Set X) (s : Set D),
    MeasurableSet s ↔ ∃ t : Set X, MeasurableSet t ∧ Subtype.val ⁻¹' t = s

def uniformization_iff : Prop :=
  ∀ {X : Type u} {Y : Type v} (P G : Set (X × Y)),
    IsUniformization P G ↔ G ⊆ P ∧ dom G = dom P ∧
      ∀ x y z, (x, y) ∈ G → (x, z) ∈ G → y = z

end Expected
end PC2D1.FND06.Spaces
