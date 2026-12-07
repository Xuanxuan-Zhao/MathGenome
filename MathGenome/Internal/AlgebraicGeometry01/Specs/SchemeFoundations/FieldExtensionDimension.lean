import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact

/-! The dimension of a finite type scheme over a field is invariant under field extension. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace Specs.SchemeFoundations.FieldExtensionDimension

/-- The base change along the spectrum of the given field extension has the same
topological Krull dimension, with bottom representing the dimension of the empty scheme. -/
def dimensionBaseChangeType : Prop :=
  ∀ (k L : Type u) [Field k] [Field L] [Algebra k L]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType f] [QuasiCompact f],
    topologicalKrullDim
      ↑(pullback f (Spec.map (CommRingCat.ofHom (algebraMap k L)))) =
      topologicalKrullDim ↑X

end Specs.SchemeFoundations.FieldExtensionDimension
