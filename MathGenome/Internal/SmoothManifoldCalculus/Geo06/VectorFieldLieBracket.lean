import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.VectorFieldLieBracket
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.VectorFieldsAsDerivations
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch06.LieBracket

/-! The intrinsic smooth bracket and its finite-regularity extension. -/
namespace Geo06.VectorFieldLieBracket

open Specs.Geo06.VectorFieldLieBracket

universe u

theorem bracket_exists_conditional : bracket_existsType.{u} :=
  SmoothManifolds.LieBrackets.bracket_exists_of_correspondence
    Geo06.VectorFieldsAsDerivations.correspondence

theorem bracket_algebra_conditional : bracket_algebraType.{u} :=
  SmoothManifolds.LieBrackets.bracket_algebra_of_correspondence
    Geo06.VectorFieldsAsDerivations.correspondence

theorem bracket_coordinates_conditional : bracket_coordinatesType.{u} :=
  SmoothManifolds.LieBrackets.bracket_coordinates

theorem bracket_related_conditional : bracket_relatedType.{u} := by
  intro n m a b M N _ _ S T B C br br' hbr hbr' f hf X Y X' Y'
  exact SmoothManifolds.LieBrackets.bracket_related S T B C br br' hbr hbr' f hf
    (Specs.Geo06.TangentDifferential.differentialValue S T f hf)
    (Geo06.TangentDifferential.differential_spec S T f hf) X Y X' Y'

theorem bracket_finiteRegularity_conditional : bracket_finiteRegularityType.{u} := by
  intro n a M _ S B r hr X Y hX hY
  exact SmoothManifolds.LieBrackets.finite_bracket_of_coordinate_change r hr X Y hX hY
    (SmoothManifolds.LieBrackets.finite_bracket_coordinate_change r hr X Y hX hY)

end Geo06.VectorFieldLieBracket

universe v8_closure_a69f5e061a4ef815_u0
theorem _root_.«Geo06».«VectorFieldLieBracket».«bracket_algebra» : _root_.«Specs».«Geo06».«VectorFieldLieBracket».«bracket_algebraType».{v8_closure_a69f5e061a4ef815_u0} :=
  @_root_.«Geo06».«VectorFieldLieBracket».«bracket_algebra_conditional».{v8_closure_a69f5e061a4ef815_u0}
theorem _root_.«Geo06».«VectorFieldLieBracket».«bracket_coordinates» : _root_.«Specs».«Geo06».«VectorFieldLieBracket».«bracket_coordinatesType».{v8_closure_a69f5e061a4ef815_u0} :=
  @_root_.«Geo06».«VectorFieldLieBracket».«bracket_coordinates_conditional».{v8_closure_a69f5e061a4ef815_u0}
theorem _root_.«Geo06».«VectorFieldLieBracket».«bracket_exists» : _root_.«Specs».«Geo06».«VectorFieldLieBracket».«bracket_existsType».{v8_closure_a69f5e061a4ef815_u0} :=
  @_root_.«Geo06».«VectorFieldLieBracket».«bracket_exists_conditional».{v8_closure_a69f5e061a4ef815_u0}
theorem _root_.«Geo06».«VectorFieldLieBracket».«bracket_finiteRegularity» : _root_.«Specs».«Geo06».«VectorFieldLieBracket».«bracket_finiteRegularityType».{v8_closure_a69f5e061a4ef815_u0} :=
  @_root_.«Geo06».«VectorFieldLieBracket».«bracket_finiteRegularity_conditional».{v8_closure_a69f5e061a4ef815_u0}
theorem _root_.«Geo06».«VectorFieldLieBracket».«bracket_related» : _root_.«Specs».«Geo06».«VectorFieldLieBracket».«bracket_relatedType».{v8_closure_a69f5e061a4ef815_u0} :=
  @_root_.«Geo06».«VectorFieldLieBracket».«bracket_related_conditional».{v8_closure_a69f5e061a4ef815_u0}
