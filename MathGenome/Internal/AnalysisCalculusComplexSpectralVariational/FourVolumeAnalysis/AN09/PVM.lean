import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.PVM

noncomputable section
open ExpandedFA.SpectralMeasure
namespace FourVolumeAnalysis.AN09
universe u v

abbrev pvm : PVMSpec.pvmType.{u,v} := @PVMSpec.pvmValue.{u,v}

abbrev samePVM : PVMSpec.samePVMType.{u,v} := @PVMSpec.samePVMValue.{u,v}

abbrev pvmNull : PVMSpec.pvmNullType.{u,v} := @PVMSpec.pvmNullValue.{u,v}

abbrev pvmAE : PVMSpec.pvmAEType.{u,v} := @PVMSpec.pvmAEValue.{u,v}

abbrev pvmSupport : PVMSpec.pvmSupportType.{u,v} := @PVMSpec.pvmSupportValue.{u,v}

abbrev pvmEssentialSup : PVMSpec.pvmEssentialSupType.{u,v} := @PVMSpec.pvmEssentialSupValue.{u,v}

abbrev pvmEssentialRange : PVMSpec.pvmEssentialRangeType.{u,v} := @PVMSpec.pvmEssentialRangeValue.{u,v}

theorem scalarMeasures : PVMSpec.scalarMeasures.{u,v} := by
  intro Ω H _ _ _ _ E x
  refine ⟨inferInstance, E.diagonalMeasure_univ x, ?_⟩
  intro B hB
  refine ⟨E.diagonalMeasure_apply x B hB, ?_, fun y => E.coefficientMeasure_apply y x B hB⟩
  exact (E.coefficientMeasure_apply x x B hB).symm.trans
    (E.coefficientMeasure_diagonal x B hB)

theorem boundedIntegral : PVMSpec.boundedIntegral.{u,v} := by
  intro Ω H _ _ _ _ E
  exact ⟨E.spectralIntegral_simple, fun f hf =>
    ⟨exists_uniform_simple_approx f hf, E.spectralIntegral_tendsto f hf⟩⟩

end FourVolumeAnalysis.AN09
