import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotYonedaFreePreservation
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotYonedaAssembly
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotYonedaRestriction
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotYonedaInterchange

import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotYonedaAssembly
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotYonedaRestriction
namespace GeoVolumeTwo.MotYonedaFree
open GeoVolumeTwo.Mot GeoVolumeTwo.Mot.ReductionCompletion

/-- The two comparisons on the total category of elements transfer the
pointwise colimit at the apex to the image of each small colimit cocone. -/
theorem preservation_conditional.{u,v}
    (assembly : Interchange.Expected.assembly.{max (u+1) v})
    (restriction : Expected.restrictionTest.{u,v}) :
    Expected.preservation.{u,v} := by
  intro B _ hB j hr hf hd E hE hcol p hp
  have : Spaces.{u}.Quasicategory := MotMappingCore.spaces.1
  have : (presheaves B).Quasicategory := MotMappingCore.exponentials.2 B.op Spaces
  have := (Change.up.{u+1,v} (presheaves B)).quasi
  exact Interchange.preservesOfTests.{max (u+1) v,u} (inclusion.{u,v} j) p hp
    (restriction B hB j hr hf hd E hE hcol p hp)
    (fun _ _ f => assembly (inclusion.{u,v} j) p hp f)

end GeoVolumeTwo.MotYonedaFree

universe v8_closure_47116cec86acedd3_u0 v8_closure_47116cec86acedd3_u1
theorem _root_.«GeoVolumeTwo».«MotYonedaFree».«preservation» : _root_.«GeoVolumeTwo».«MotYonedaFree».«Expected».«preservation».{v8_closure_47116cec86acedd3_u0, v8_closure_47116cec86acedd3_u1} :=
  @_root_.«GeoVolumeTwo».«MotYonedaFree».«preservation_conditional».{v8_closure_47116cec86acedd3_u0, v8_closure_47116cec86acedd3_u1} (@_root_.«GeoVolumeTwo».«MotYonedaFree».«Interchange».«assembly».{(max (v8_closure_47116cec86acedd3_u0 + 1) v8_closure_47116cec86acedd3_u1)}) (@_root_.«GeoVolumeTwo».«MotYonedaFree».«restrictionTest».{v8_closure_47116cec86acedd3_u0, v8_closure_47116cec86acedd3_u1})
