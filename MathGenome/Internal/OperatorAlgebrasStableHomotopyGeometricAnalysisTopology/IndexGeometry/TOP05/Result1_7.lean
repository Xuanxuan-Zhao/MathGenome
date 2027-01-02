import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result1_7
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result1_6
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableModels

universe u
namespace IndexGeometry.TOP05

/-- The telescope unit is natural on the entire category of CGWH spectra. -/
theorem spectrification : SpectrificationResult.replacement.{u} := by
  obtain ⟨Q, η, h⟩ := JointGeometry.CWReplacement.telescopeSpectrification.{u}
  refine ⟨Q, η, fun E => ?_⟩
  obtain ⟨_, _, _, _, hΩ, hη⟩ := h E
  exact ⟨hΩ, hη⟩

/-- Weak equivalence here includes all components of each level. -/
theorem omegaStableEquivalence_iff_levelWeakEquivalence :
    SpectrificationResult.detection.{u} := by
  intro E F f hE hF
  exact JointGeometry.StableModels.omegaStableEquivalence_iff_levelWeakEquivalence
    f.hom hE hF

end IndexGeometry.TOP05
