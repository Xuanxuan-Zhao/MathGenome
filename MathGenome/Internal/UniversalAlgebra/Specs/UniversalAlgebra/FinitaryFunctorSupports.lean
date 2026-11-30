import Mathlib.CategoryTheory.Limits.Preserves.Filtered
import Mathlib.CategoryTheory.Limits.Types.Filtered
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Fintype.EquivFin

open CategoryTheory CategoryTheory.Limits

namespace Specs.UniversalAlgebra.FinitaryFunctorSupports

universe u a

/-- The inclusion of one finite subset into a larger one. -/
def subsetInclusion {X : Type u} {S R : Finset X} (h : S ⊆ R) : (↥S : Type u) ⟶ ↥R :=
  ↾fun x => ⟨x.val, h x.property⟩

/-- The inclusion of a finite subset into the ambient type. -/
def inclusion {X : Type u} (S : Finset X) : (↥S : Type u) ⟶ X :=
  ↾Subtype.val

/-- The inclusion diagram indexed by all finite subsets, including the empty subset. -/
def finiteSubsetDiagram (X : Type u) : Finset X ⥤ Type u where
  obj S := ↥S
  map f := subsetInclusion (leOfHom f)
  map_id _ := by ext x; rfl
  map_comp _ _ := by ext x; rfl

/-- The cocone of inclusions into the ambient type. -/
def finiteSubsetCocone (X : Type u) : Cocone (finiteSubsetDiagram X) where
  pt := X
  ι :=
    { app := inclusion
      naturality := by intros; ext x; rfl }

/-- The finite subset inclusions exhibit the ambient set as a colimit. -/
def FiniteSubsetIsColimit : Prop :=
  ∀ X : Type u, Nonempty (IsColimit (finiteSubsetCocone X))

/-- Every element of a finitary functor's value is represented on a finite subset. -/
def RepresentativeExists : Prop :=
  ∀ (T : Type u ⥤ Type u) [PreservesFilteredColimits T] (X : Type u) (x : T.obj X),
    ∃ (S : Finset X) (s : T.obj (↥S : Type u)), T.map (inclusion S) s = x

/-- Two representatives are equal precisely when their images agree on a larger finite subset. -/
def RepresentativeEqIff : Prop :=
  ∀ (T : Type u ⥤ Type u) [PreservesFilteredColimits T] {X : Type u}
    {S R : Finset X} (s : T.obj (↥S : Type u)) (r : T.obj (↥R : Type u)),
    T.map (inclusion S) s = T.map (inclusion R) r ↔
      ∃ (Q : Finset X) (hS : S ⊆ Q) (hR : R ⊆ Q),
        T.map (subsetInclusion hS) s = T.map (subsetInclusion hR) r

/-- A finite tuple, including the empty tuple, lifts into a single finite subset. -/
def TupleLift : Prop :=
  ∀ (T : Type u ⥤ Type u) [PreservesFilteredColimits T] {X : Type u}
    {A : Type a} [Finite A] (x : A → T.obj X),
    ∃ (S : Finset X) (s : A → T.obj (↥S : Type u)), ∀ i, T.map (inclusion S) (s i) = x i

/-- The inclusion of a finite subset after enumerating it by its cardinality.
The lift puts the finite arity in the universe of the endofunctor. -/
noncomputable def enumeratedInclusion {X : Type u} (S : Finset X) :
    ULift.{u} (Fin S.card) ⟶ X :=
  ↾fun i => (S.equivFin.symm i.down).val

/-- A finite subset representative can be expressed using the corresponding finite arity. -/
def EnumeratedRepresentative : Prop :=
  ∀ (T : Type u ⥤ Type u) {X : Type u} (S : Finset X) (s : T.obj (↥S : Type u)),
    ∃ t : T.obj (ULift.{u} (Fin S.card)), T.map (enumeratedInclusion S) t = T.map (inclusion S) s

end Specs.UniversalAlgebra.FinitaryFunctorSupports
