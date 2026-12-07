import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LocalFinitePresentation

open AlgebraicGeometry CategoryTheory Topology

universe u

namespace SchemeFoundations

/-- The image of a constructible set under a finite type morphism of Noetherian schemes
is constructible. -/
theorem isConstructible_image_of_finiteType {X S : Scheme.{u}}
    [IsNoetherian X] [IsNoetherian S] (f : X ⟶ S) [LocallyOfFiniteType f] [QuasiCompact f]
    {C : Set X} (hC : IsConstructible C) : IsConstructible (f '' C) := by
  let : LocallyOfFinitePresentation f :=
    locallyOfFinitePresentation_of_finiteType f inferInstance inferInstance
  exact f.isConstructible_image hC

end SchemeFoundations
