import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.ComplexActions

namespace Specs.GeoEleven.D03.HilbertMultiplicity

open AN06.Groups ComplexActions

universe u v w

/-- In an internal Hilbert decomposition, the multiplicity of a finite-dimensional
irreducible type is finite and equals the dimension of its finite-dimensional Hom space. -/
def hilbertMultiplicityProp : Prop :=
  ∀ {G : Type u} {U : Type v} {V : Type w} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [FiniteDimensional ℂ V] (ρ : UnitaryRepresentation G U)
    (D : HilbertDecomposition ρ) (π : UnitaryRepresentation G V),
    π.IsIrreducible →
    ∀ [FiniteDimensional ℂ (Hom (unitaryToRepresentation π) (unitaryToRepresentation ρ))],
      Finite (D.copies π) ∧ D.multiplicity π =
        (Module.finrank ℂ (Hom (unitaryToRepresentation π) (unitaryToRepresentation ρ)) : Cardinal)

end Specs.GeoEleven.D03.HilbertMultiplicity
