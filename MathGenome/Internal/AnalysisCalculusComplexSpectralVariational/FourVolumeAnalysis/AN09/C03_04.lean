import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.C03_04
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.C03_02
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.SpectralMeasure.ArbitraryCyclicSum

open ExpandedFA.SpectralMeasure
open ExpandedFA.SpectralMeasure.ArbitraryCyclicSum

namespace FourVolumeAnalysis.AN09
universe u

theorem cyclicMultiplicationModels : PVMSpec.cyclicMultiplicationModels.{u} := by
  intro H _ _ _ _ N hN
  obtain ⟨E, hE, _⟩ := projectionValuedSpectralTheorem N hN
  refine ⟨orthogonal_decomposition H N hN, E, hE, fun e =>
    ⟨?_, cyclicSpace_reducing N e, ?_, local_cyclic_model N hN E hE e⟩⟩
  · change _ = closure (Set.range (CyclicModel.orbitMap N hN e))
    rw [← LinearMap.coe_range, orbit_range_eq]
    rfl
  · let a : StarAlgebra.elemental ℂ N := ⟨N, StarAlgebra.elemental.self_mem ℂ N⟩
    exact cyclicSpace_invariant N e (star a)

end FourVolumeAnalysis.AN09
