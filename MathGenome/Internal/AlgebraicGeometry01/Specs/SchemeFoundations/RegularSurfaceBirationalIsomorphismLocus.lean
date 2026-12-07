import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.RingTheory.RegularLocalRing.Defs

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace Specs.SchemeFoundations.RegularSurfaceBirationalIsomorphismLocus

universe u

/-- The target points having an open neighbourhood over which the morphism is an isomorphism. -/
def isomorphismLocusType := ∀ {X Y : Scheme.{u}}, (X ⟶ Y) → Set Y

def isomorphismLocusValue : isomorphismLocusType.{u} :=
  fun {_ Y} f => {y | ∃ V : Y.Opens, y ∈ V ∧ IsIso (f ∣_ V)}

/-- Dimension and stalk regularity, in addition to integrality and Noetherianity
provided in the theorem hypotheses. -/
def regularSurface (X : Scheme.{u}) : Prop :=
  topologicalKrullDim X = 2 ∧ ∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)

/-- A proper birational morphism of integral regular Noetherian surfaces is
an isomorphism near precisely the points with finite underlying scheme fibre. -/
def finiteFiberIffMemIsomorphismLocus : Prop :=
  ∀ {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] [IsNoetherian X] [IsNoetherian Y]
    (f : X ⟶ Y) [IsProper f] [IsDominant f] [IsIso (f.stalkMap (genericPoint X))],
    regularSurface X → regularSurface Y →
    ∀ y : Y, Finite (f.fiber y) ↔ y ∈ isomorphismLocusValue f

/-- The isomorphism locus contains every point of codimension one. -/
def codimensionOneMemIsomorphismLocus : Prop :=
  ∀ {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] [IsNoetherian X] [IsNoetherian Y]
    (f : X ⟶ Y) [IsProper f] [IsDominant f] [IsIso (f.stalkMap (genericPoint X))],
    regularSurface X → regularSurface Y →
    ∀ y : Y, Order.coheight y = 1 → y ∈ isomorphismLocusValue f

/-- The complementary set is finite and consists of closed points of codimension two. -/
def exceptionalSetFinite : Prop :=
  ∀ {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] [IsNoetherian X] [IsNoetherian Y]
    (f : X ⟶ Y) [IsProper f] [IsDominant f] [IsIso (f.stalkMap (genericPoint X))],
    regularSurface X → regularSurface Y →
    ((isomorphismLocusValue f)ᶜ).Finite ∧
      ∀ y ∉ isomorphismLocusValue f, IsClosed ({y} : Set Y) ∧ Order.coheight y = 2

end Specs.SchemeFoundations.RegularSurfaceBirationalIsomorphismLocus
