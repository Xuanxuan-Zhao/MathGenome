import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_PathSerre_SkeletalPages
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_PathSerre_MultiplicativePages

import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_PathSerre_MultiplicativePages
universe u

namespace JointGeometry.PathSerre

open JointGeometry.PathLayers.Specs (endpoint)

/-- Assemble the skeletal endpoint spectral sequence from its canonical pages
and their normalized multiplicative comparison. -/
theorem spectralSequence_conditional
    (multiplicative : MultiplicativeSpecs.Expected.multiplicativePages.{u}) :
    Specs.Expected.spectralSequence.{u} := by
  intro n hn B hB hFinite
  obtain ⟨D, ⟨C⟩⟩ :=
    JointGeometry.FilteredPages.pages (SkeletalSpecs.skeletalFiltration (endpoint B))
  obtain ⟨P, M, hSecond, hSuccessive, hCup, hAlgebra⟩ :=
    multiplicative n hn B hB hFinite D C
  refine ⟨SkeletalSpecs.skeletalFiltration (endpoint B), D, C,
    SkeletalSpecs.skeletalLayerComparison (endpoint B),
    JointGeometry.PathSerre.skeletalTriple_shortExact (endpoint B), P, M,
    JointGeometry.PathSerre.skeletalFiltration_isSkeletal (endpoint B), ?_,
    firstQuadrant_skeletal n hn hB D C, hSecond, hSuccessive, hCup, hAlgebra,
    abutment_skeletal n hn hB D C⟩
  intro p q x
  exact firstDifferential_skeletal (endpoint B) p ((p + q : ℕ) : ℤ)
    (((p + 1) + q : ℕ) : ℤ) (by push_cast; omega) D C x

end JointGeometry.PathSerre

universe v8_closure_8b73886da8161023_u0
theorem _root_.«JointGeometry».«PathSerre».«spectralSequence» : _root_.«JointGeometry».«PathSerre».«Specs».«Expected».«spectralSequence».{v8_closure_8b73886da8161023_u0} :=
  @_root_.«JointGeometry».«PathSerre».«spectralSequence_conditional».{v8_closure_8b73886da8161023_u0} (@_root_.«JointGeometry».«PathSerre».«multiplicativePages».{v8_closure_8b73886da8161023_u0})
