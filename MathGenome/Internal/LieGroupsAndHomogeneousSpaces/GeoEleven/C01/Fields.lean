import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.Fields

namespace GeoEleven

open Specs.GeoEleven.Fields

/-- Smoothness of a section of the tangent bundle. -/
def SmoothField : SmoothFieldType :=
  @SmoothFieldValue

/-- Smoothness of a tangent section on a subset of the manifold. -/
def SmoothFieldOn : SmoothFieldOnType :=
  @SmoothFieldOnValue

/-- The intrinsic Lie bracket of vector fields. -/
noncomputable def fieldBracket : fieldBracketType :=
  @fieldBracketValue

/-- The intrinsic Lie bracket with derivatives taken within the given domain. -/
noncomputable def fieldBracketWithin : fieldBracketWithinType :=
  @fieldBracketWithinValue

/-- The differential of a map relates the two fields pointwise. -/
def FieldsRelated : FieldsRelatedType :=
  @FieldsRelatedValue

/-- The curve solves the field equation at every real time. -/
def IntegralCurve : IntegralCurveType :=
  @IntegralCurveValue

/-- The curve solves the field equation within its time domain. -/
def IntegralCurveOn : IntegralCurveOnType :=
  @IntegralCurveOnValue

/-- Every point is the time-zero value of a global integral curve of the field. -/
def CompleteField : CompleteFieldType :=
  @CompleteFieldValue

end GeoEleven
