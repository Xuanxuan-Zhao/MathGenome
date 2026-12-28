import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Acl
import Mathlib.SetTheory.Cardinal.Arithmetic

open Set Cardinal
universe u

namespace JointFoundations.FND03

/-- Closure laws are only required on subsets of the ground set.
The transitivity law combines monotonicity and idempotence. -/
structure IsPregeometryOn {α : Type u} (D : Set α) (cl : Set α → Set α) : Prop where
  bounded : ∀ {X}, X ⊆ D → cl X ⊆ D
  extensive : ∀ {X}, X ⊆ D → X ⊆ cl X
  trans : ∀ {X Y}, X ⊆ D → Y ⊆ D → X ⊆ cl Y → cl X ⊆ cl Y
  finitary : ∀ {X x}, X ⊆ D → x ∈ cl X → ∃ F ⊆ X, F.Finite ∧ x ∈ cl F
  exchange : ∀ {X x y}, X ⊆ D → x ∈ D → y ∈ D →
    x ∈ cl (insert y X) → x ∉ cl X → y ∈ cl (insert x X)

end JointFoundations.FND03

open JointFoundations.FND03
namespace Specs.JointFoundations.FND03

def induced_type : Prop :=
  ∀ {α : Type u} {D : Set α} {cl : Set α → Set α}, IsPregeometryOn D cl →
    ∀ {E A : Set α}, E ⊆ D → A ⊆ D →
      IsPregeometryOn E (fun X => cl (X ∪ A) ∩ E)

def extendBasis_type : Prop :=
  ∀ {α : Type u} {D : Set α} {cl : Set α → Set α}, IsPregeometryOn D cl →
    ∀ {I : Set α}, I ⊆ D → ClIndependent_value cl I →
      ∃ B, I ⊆ B ∧ ClBasis_value cl D B

def finiteComparison_type : Prop :=
  ∀ {α : Type u} {D : Set α} {cl : Set α → Set α}, IsPregeometryOn D cl →
    ∀ {I B : Set α}, I ⊆ D → ClIndependent_value cl I →
      B ⊆ D → B.Finite → I ⊆ cl B → #I ≤ #B

def cardinalComparison_type : Prop :=
  ∀ {α : Type u} {D : Set α} {cl : Set α → Set α}, IsPregeometryOn D cl →
    ∀ {I B : Set α}, I ⊆ D → ClIndependent_value cl I →
      B ⊆ D → I ⊆ cl B → #I ≤ #B

def basisCardinal_type : Prop :=
  ∀ {α : Type u} {D : Set α} {cl : Set α → Set α}, IsPregeometryOn D cl →
    ∀ {B C : Set α}, ClBasis_value cl D B → ClBasis_value cl D C → #B = #C

end Specs.JointFoundations.FND03
