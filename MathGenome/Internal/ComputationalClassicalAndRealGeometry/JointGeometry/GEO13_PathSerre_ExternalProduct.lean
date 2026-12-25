import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_PathSerre_ExternalProduct_LayerProduct
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_PathSerre_ExternalProduct_FilteredInverse

import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_PathSerre_ExternalProduct_CochainProduct
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_PathSerre_ExternalProduct_LayerProduct
universe u

namespace JointGeometry.PathSerre

/-- The filtered inverse supplies a single cochain pairing for the absolute
and relative product comparisons. -/
theorem filteredExternalProduct_conditional
    (hexterior : CochainProductSpecs.Expected.exists_exteriorPairing.{u})
    (hlayer : LayerProductSpecs.Expected.inducesLayerProduct.{u}) :
    ExternalProductSpecs.Expected.filteredExternalProduct.{u} := by
  intro B
  obtain ⟨r, hr⟩ := ExternalProduct.exists_rectangularInverse.{u} B
  obtain ⟨P, hformula, hcup⟩ := hexterior B r hr
  exact ⟨P, hcup, hlayer B r P hr hformula⟩

end JointGeometry.PathSerre

universe v8_closure_1b2e2c8c8a0c3379_u0
theorem _root_.«JointGeometry».«PathSerre».«filteredExternalProduct» : _root_.«JointGeometry».«PathSerre».«ExternalProductSpecs».«Expected».«filteredExternalProduct».{v8_closure_1b2e2c8c8a0c3379_u0} :=
  @_root_.«JointGeometry».«PathSerre».«filteredExternalProduct_conditional».{v8_closure_1b2e2c8c8a0c3379_u0} (@_root_.«JointGeometry».«PathSerre».«ExternalProduct».«exists_exteriorPairing».{v8_closure_1b2e2c8c8a0c3379_u0}) (@_root_.«JointGeometry».«PathSerre».«ExternalProduct».«inducesLayerProduct».{v8_closure_1b2e2c8c8a0c3379_u0})
