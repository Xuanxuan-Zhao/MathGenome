import Mathlib.AlgebraicGeometry.Noetherian

open AlgebraicGeometry CategoryTheory Topology

universe u

namespace Specs.SchemeFoundations

/-- The constructible-image assertion of LOC05. -/
def isConstructibleImageOfFiniteType : Prop :=
  ∀ {X S : Scheme.{u}} [IsNoetherian X] [IsNoetherian S] (f : X ⟶ S)
    [LocallyOfFiniteType f] [QuasiCompact f] {C : Set X},
    IsConstructible C → IsConstructible (f '' C)

end Specs.SchemeFoundations
