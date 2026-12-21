import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.EffectiveSymmetricAlgebra

namespace Specs.GeoEleven.SymmetricDualAlgebra

open Specs.GeoEleven.EffectiveSymmetricAlgebra

/-- The dual uses the same isotropy subalgebra of endomorphisms and the same
inner product. In `Model (-R) g`, the first bracket component is the original
commutator plus `R` on tangent inputs, and the second is the original action
bracket. The model also supplies Jacobi, the sign involution, and the
skew-adjointness of the isotropy action. -/
def constructionType : Prop :=
  ∀ {V : Type*} [AddCommGroup V] [Module ℝ V]
    {R : V →ₗ[ℝ] V →ₗ[ℝ] Module.End ℝ V} {g : V → V → ℝ}
    (original : Model R g), ∃ dual : Model (-R) g, dual.isotropy = original.isotropy

end Specs.GeoEleven.SymmetricDualAlgebra
