import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.FieldValuedPoints

/-! The residue-field description of field-valued points and Yoneda for schemes. -/

open AlgebraicGeometry CategoryTheory

namespace SchemeFoundations.FieldValuedPoints

open Specs.SchemeFoundations.FieldValuedPoints

/-- A field-valued point is a scheme point together with an embedding of its residue field. -/
noncomputable def fieldPointEquiv : fieldPointEquivType :=
  fun K _ X => Scheme.SpecToEquivOfField K X

theorem field_point_image : Specs.SchemeFoundations.FieldValuedPoints.field_point_image := by
  intro K _ X f
  rfl

theorem field_point_residue_map : Specs.SchemeFoundations.FieldValuedPoints.field_point_residue_map := by
  intro K _ X f
  exact Scheme.residue_descResidueField (Scheme.stalkClosedPointTo f)

theorem field_point_of_residue_map :
    Specs.SchemeFoundations.FieldValuedPoints.field_point_of_residue_map := by
  intro K _ X x ι
  rfl

theorem canonical_residue_field_point :
    Specs.SchemeFoundations.FieldValuedPoints.canonical_residue_field_point := by
  intro X x
  rw [field_point_of_residue_map, Spec.map_id]
  exact Category.id_comp _

/-- A scheme map acts on test morphisms by postcomposition. -/
def functorOfPointsHomEquiv : functorOfPointsHomEquivType :=
  fun _ _ => Yoneda.fullyFaithful.homEquiv

theorem functor_of_points_postcompose :
    Specs.SchemeFoundations.FieldValuedPoints.functor_of_points_postcompose := by
  intro X Y T v t
  rfl

theorem functor_of_points_evaluate_identity :
    Specs.SchemeFoundations.FieldValuedPoints.functor_of_points_evaluate_identity := by
  intro X Y α
  rfl

/-- A natural isomorphism of functors of points comes from a unique scheme isomorphism. -/
def functorOfPointsIsoEquiv : functorOfPointsIsoEquivType :=
  fun _ _ => Yoneda.fullyFaithful.isoEquiv

theorem functor_of_points_map_iso :
    Specs.SchemeFoundations.FieldValuedPoints.functor_of_points_map_iso := by
  intro X Y e
  rfl

end SchemeFoundations.FieldValuedPoints
