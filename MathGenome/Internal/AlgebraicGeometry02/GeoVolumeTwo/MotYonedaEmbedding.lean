import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotYonedaEmbedding
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotYonedaPointed
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotYonedaKernel
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotYonedaUnder

import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotYonedaPointed
universe u

namespace GeoVolumeTwo.MotYoneda

/-- The pointed Yoneda lemma gives universality for the same section
whose identity elements are initial over the base. -/
theorem embedding_conditional
    (hpointed : Mot.KernelInterface.Expected.pointed.{u}) :
    Mot.Embedding.Expected.embedding.{u} := by
  intro B instB hsmall
  obtain ⟨j, pt, s, data, initial⟩ := under B hsmall
  have universal := hpointed B hsmall j pt s data initial
  exact ⟨j, bridge B hsmall j pt s data initial universal⟩

end GeoVolumeTwo.MotYoneda

universe v8_closure_ca9566c8607fcad0_u0
theorem _root_.«GeoVolumeTwo».«MotYoneda».«embedding» : _root_.«GeoVolumeTwo».«Mot».«Embedding».«Expected».«embedding».{v8_closure_ca9566c8607fcad0_u0} :=
  @_root_.«GeoVolumeTwo».«MotYoneda».«embedding_conditional».{v8_closure_ca9566c8607fcad0_u0} (@_root_.«GeoVolumeTwo».«MotYoneda».«pointed».{v8_closure_ca9566c8607fcad0_u0})
