import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.OrientationDoubleCover
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Orientations.DoubleCover

/-! C05.02 on the pinned space of intrinsic determinant rays. The covering
theorem uses the open sheets defined by local coordinate orientations.
The smooth atlas is the maximal atlas lifted along the projection. -/

namespace Geo06.OrientationDoubleCover

universe u

open _root_.Specs.Geo06.OrientationDoubleCover

abbrev Space_conditional : SpaceType.{u} := @SpaceValue.{u}

abbrev projection_conditional : projectionType.{u} := @projectionValue.{u}

theorem two_sheets_conditional : two_sheetsType.{u} :=
  _root_.SmoothManifolds.OrientationCover.two_sheets.{u}

theorem construction_conditional : constructionType.{u} :=
  _root_.SmoothManifolds.OrientationCover.construction.{u}

theorem canonical_orientation_conditional : canonical_orientationType.{u} :=
  _root_.SmoothManifolds.OrientationCover.canonical_orientation.{u}

theorem deck_conditional : deckType.{u} :=
  _root_.SmoothManifolds.OrientationCover.deck.{u}

end Geo06.OrientationDoubleCover

universe v8_closure_880e89227921583e_u0
abbrev _root_.«Geo06».«OrientationDoubleCover».«Space» : _root_.«Specs».«Geo06».«OrientationDoubleCover».«SpaceType».{v8_closure_880e89227921583e_u0} :=
  @_root_.«Geo06».«OrientationDoubleCover».«Space_conditional».{v8_closure_880e89227921583e_u0}
theorem _root_.«Geo06».«OrientationDoubleCover».«canonical_orientation» : _root_.«Specs».«Geo06».«OrientationDoubleCover».«canonical_orientationType».{v8_closure_880e89227921583e_u0} :=
  @_root_.«Geo06».«OrientationDoubleCover».«canonical_orientation_conditional».{v8_closure_880e89227921583e_u0}
theorem _root_.«Geo06».«OrientationDoubleCover».«construction» : _root_.«Specs».«Geo06».«OrientationDoubleCover».«constructionType».{v8_closure_880e89227921583e_u0} :=
  @_root_.«Geo06».«OrientationDoubleCover».«construction_conditional».{v8_closure_880e89227921583e_u0}
theorem _root_.«Geo06».«OrientationDoubleCover».«deck» : _root_.«Specs».«Geo06».«OrientationDoubleCover».«deckType».{v8_closure_880e89227921583e_u0} :=
  @_root_.«Geo06».«OrientationDoubleCover».«deck_conditional».{v8_closure_880e89227921583e_u0}
abbrev _root_.«Geo06».«OrientationDoubleCover».«projection» : _root_.«Specs».«Geo06».«OrientationDoubleCover».«projectionType».{v8_closure_880e89227921583e_u0} :=
  @_root_.«Geo06».«OrientationDoubleCover».«projection_conditional».{v8_closure_880e89227921583e_u0}
theorem _root_.«Geo06».«OrientationDoubleCover».«two_sheets» : _root_.«Specs».«Geo06».«OrientationDoubleCover».«two_sheetsType».{v8_closure_880e89227921583e_u0} :=
  @_root_.«Geo06».«OrientationDoubleCover».«two_sheets_conditional».{v8_closure_880e89227921583e_u0}
