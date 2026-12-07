import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.Topology.KrullDimension

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace Specs.SchemeComponentDimensions

/-- The ideal defining the reduced induced closed subscheme on a component. -/
noncomputable def componentIdeal (X : Scheme.{u}) (C : irreducibleComponents X) :
    X.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal
    ⟨C.1, isClosed_of_mem_irreducibleComponents C.1 C.2⟩

/-- The canonical reduced component has the topology, and hence dimension, of its closed set. -/
def reducedComponentStructureType : Prop :=
  ∀ (X : Scheme.{u}) (C : irreducibleComponents X),
    let I := componentIdeal X C
    IsClosedImmersion I.subschemeι ∧ IsReduced I.subscheme ∧
      Set.range I.subschemeι = (C : Set X) ∧
      topologicalKrullDim I.subscheme = topologicalKrullDim (C : Set X)

/-- The largest member of a finite strict chain lies in an irreducible component. -/
def chainContainedInComponentType : Prop :=
  ∀ (X : Scheme.{u}) (p : LTSeries (IrreducibleCloseds X)),
    ∃ C : irreducibleComponents X,
      (p.last : Set X) ⊆ C.1 ∧ ∀ i, (p i : Set X) ⊆ C.1

def finiteComponentsType : Prop :=
  ∀ {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType f] [QuasiCompact f], (irreducibleComponents X).Finite

def dimensionSupComponentsType : Prop :=
  ∀ {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType f] [QuasiCompact f],
    topologicalKrullDim X =
      ⨆ C : irreducibleComponents X, topologicalKrullDim (componentIdeal X C).subscheme

def dimensionMaxComponentType : Prop :=
  ∀ {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType f] [QuasiCompact f], Nonempty X →
    ∃ C : irreducibleComponents X,
      topologicalKrullDim X = topologicalKrullDim (componentIdeal X C).subscheme ∧
        ∀ D : irreducibleComponents X,
          topologicalKrullDim (componentIdeal X D).subscheme ≤
            topologicalKrullDim (componentIdeal X C).subscheme

def dimensionEmptyType : Prop :=
  ∀ (X : Scheme.{u}), IsEmpty X → topologicalKrullDim X = ⊥

end Specs.SchemeComponentDimensions
