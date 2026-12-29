import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.GraphBoundaryApprox
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.GraphInteriorApprox

import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.GraphBoundaryApprox
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.GraphInteriorApprox
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.GraphLocalReduction
namespace FourVolumes.AN05.D01_GRAPH

/-- Assemble the two local approximation results for AN-05, Lemma 6.2.
Every point of the closure outside the domain belongs to its frontier. -/
theorem graphDensity_conditional
    (hBoundary : Expected.boundary_local)
    (hInterior : Expected.interior_local)
    (hReduction : Expected.density_of_local) : Expected.graphDensity := by
  refine hReduction ?_
  intro n q Ω r φ hq hΩ hr hφ x hx p hp
  by_cases h : p ∈ Ω
  · exact hInterior Ω r φ hq hΩ hr hφ x hx p h
  · have hp' : p ∈ frontier (Ω : Set (Cn n)) :=
      ⟨hp, fun hi => h (interior_subset hi)⟩
    exact hBoundary Ω r φ hq hΩ hr hφ x hx p hp'

end FourVolumes.AN05.D01_GRAPH

theorem _root_.«FourVolumes».«AN05».«D01_GRAPH».«graphDensity» : _root_.«FourVolumes».«AN05».«D01_GRAPH».«Expected».«graphDensity» :=
  @_root_.«FourVolumes».«AN05».«D01_GRAPH».«graphDensity_conditional» (@_root_.«FourVolumes».«AN05».«D01_GRAPH».«boundary_local») (@_root_.«FourVolumes».«AN05».«D01_GRAPH».«interior_local») (@_root_.«FourVolumes».«AN05».«D01_GRAPH».«density_of_local»)
