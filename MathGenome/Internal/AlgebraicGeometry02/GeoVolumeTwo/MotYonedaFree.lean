import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotYonedaFree
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotYonedaFreePreservation
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotYonedaFreeReduction
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotYonedaFreeFamilies

import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotYonedaFreePreservation
namespace GeoVolumeTwo.MotYonedaFree

/-- Restriction along the lifted Yoneda map is an equivalence provided that
pointwise left Kan extensions along its full image preserve small colimits. -/
theorem restriction_conditional.{u,v} (h : Expected.preservation.{u,v}) :
    GeoVolumeTwo.Mot.FreeCompletion.Expected.restriction.{u,v} :=
  restrictionOfPointwise.{u,v} families.{u,v} h

end GeoVolumeTwo.MotYonedaFree

universe v8_closure_34df761ff77496c1_u0 v8_closure_34df761ff77496c1_u1
theorem _root_.«GeoVolumeTwo».«MotYonedaFree».«restriction» : _root_.«GeoVolumeTwo».«Mot».«FreeCompletion».«Expected».«restriction».{v8_closure_34df761ff77496c1_u0, v8_closure_34df761ff77496c1_u1} :=
  @_root_.«GeoVolumeTwo».«MotYonedaFree».«restriction_conditional».{v8_closure_34df761ff77496c1_u0, v8_closure_34df761ff77496c1_u1} (@_root_.«GeoVolumeTwo».«MotYonedaFree».«preservation».{v8_closure_34df761ff77496c1_u0, v8_closure_34df761ff77496c1_u1})
