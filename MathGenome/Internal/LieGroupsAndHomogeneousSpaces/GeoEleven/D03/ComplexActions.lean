import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.ComplexActions

/-! Public names for the shared complex representation interfaces. -/

namespace GeoEleven.D03

open AN06.Groups

noncomputable section

abbrev ContinuousRepresentation : Specs.GeoEleven.D03.ComplexActions.ContinuousRepresentationType :=
  @Specs.GeoEleven.D03.ComplexActions.ContinuousRepresentation

abbrev RepresentationEquiv : Specs.GeoEleven.D03.ComplexActions.RepresentationEquivType :=
  @Specs.GeoEleven.D03.ComplexActions.RepresentationEquiv

abbrev actionEquiv : Specs.GeoEleven.D03.ComplexActions.actionEquivType :=
  @Specs.GeoEleven.D03.ComplexActions.actionEquiv

abbrev restrict : Specs.GeoEleven.D03.ComplexActions.restrictType :=
  fun {G H V} => @Specs.GeoEleven.D03.ComplexActions.restrict G H V

abbrev character : Specs.GeoEleven.D03.ComplexActions.characterType :=
  @Specs.GeoEleven.D03.ComplexActions.character

abbrev restrictContinuous : Specs.GeoEleven.D03.ComplexActions.restrictContinuousType :=
  fun {G H V} => @Specs.GeoEleven.D03.ComplexActions.restrictContinuous G H V

abbrev unitaryToRepresentation : Specs.GeoEleven.D03.ComplexActions.unitaryToRepresentationType :=
  @Specs.GeoEleven.D03.ComplexActions.unitaryToRepresentation

abbrev unitaryToContinuous : Specs.GeoEleven.D03.ComplexActions.unitaryToContinuousType :=
  @Specs.GeoEleven.D03.ComplexActions.unitaryToContinuous

abbrev Hom : Specs.GeoEleven.D03.ComplexActions.HomType :=
  @Specs.GeoEleven.D03.ComplexActions.Hom

abbrev boundedIntertwiners : Specs.GeoEleven.D03.ComplexActions.boundedIntertwinersType :=
  @Specs.GeoEleven.D03.ComplexActions.boundedIntertwiners

abbrev BoundedIntertwiner : Specs.GeoEleven.D03.ComplexActions.BoundedIntertwinerType :=
  @Specs.GeoEleven.D03.ComplexActions.BoundedIntertwiner

abbrev homEquivBounded : Specs.GeoEleven.D03.ComplexActions.homEquivBoundedType :=
  @Specs.GeoEleven.D03.ComplexActions.homEquivBounded

abbrev restrictUnitary : Specs.GeoEleven.D03.ComplexActions.restrictUnitaryType :=
  fun {G H V} => @Specs.GeoEleven.D03.ComplexActions.restrictUnitary G H V

abbrev paperInner : Specs.GeoEleven.D03.ComplexActions.paperInnerType :=
  @Specs.GeoEleven.D03.ComplexActions.paperInner

abbrev matrixCoefficient : Specs.GeoEleven.D03.ComplexActions.matrixCoefficientType :=
  @Specs.GeoEleven.D03.ComplexActions.matrixCoefficient

abbrev subrepresentation : Specs.GeoEleven.D03.ComplexActions.subrepresentationType :=
  @Specs.GeoEleven.D03.ComplexActions.subrepresentation

abbrev isotypicSubspace : Specs.GeoEleven.D03.ComplexActions.isotypicSubspaceType :=
  @Specs.GeoEleven.D03.ComplexActions.isotypicSubspace

abbrev HilbertDecomposition : Specs.GeoEleven.D03.ComplexActions.HilbertDecompositionType :=
  @Specs.GeoEleven.D03.ComplexActions.HilbertDecomposition

abbrev HilbertDecomposition.copies : Specs.GeoEleven.D03.ComplexActions.copiesType :=
  @Specs.GeoEleven.D03.ComplexActions.HilbertDecomposition.copies

abbrev HilbertDecomposition.multiplicity : Specs.GeoEleven.D03.ComplexActions.multiplicityType :=
  @Specs.GeoEleven.D03.ComplexActions.HilbertDecomposition.multiplicity

theorem subrepresentation_apply :
    Specs.GeoEleven.D03.ComplexActions.subrepresentationApplyProp := by
  intro G V _ _ _ _ ρ S hS g v
  rfl

theorem matrixCoefficient_toMatrix :
    Specs.GeoEleven.D03.ComplexActions.matrixCoefficientToMatrixProp := by
  intro G V _ _ _ _ d ρ b i j g
  exact (unitaryCoordinates_entry b (ρ g) i j).symm

end

end GeoEleven.D03
