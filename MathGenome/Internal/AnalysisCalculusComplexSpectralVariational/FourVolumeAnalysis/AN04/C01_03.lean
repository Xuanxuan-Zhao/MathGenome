import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.C01_03
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.CycleDefs
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch04.Morera

namespace FourVolumeAnalysis.AN04.C01_03
open D12Complex Metric
open Specs.FourVolumeAnalysis.AN04.C01_03

theorem goursat : goursat_type := by
  intro U f hf
  exact DiskPrimitives.holomorphic_zeroTriangleIntegrals hf

theorem diskPrimitive : diskPrimitive_type := by
  intro U f hf a r hr hsub
  exact DiskPrimitives.disk_exists_primitive a r f hr
    ⟨isOpen_ball, fun z hz => hf.2 z (hsub hz)⟩

theorem cauchyFormula : cauchyFormula_type := by
  intro a r U f hr hf hsub z hz n
  have hza : ‖z - a‖ < r := by
    simpa only [mem_ball, dist_eq_norm] using hz
  exact DiskCauchyDerivatives.disk_cauchy_derivatives a z r U f hr hf hsub hza n

theorem cauchyEstimate : cauchyEstimate_type := by
  intro a r U f hr hf hsub
  obtain ⟨b, hb, hmax, hbound⟩ :=
    DiskCauchyDerivatives.disk_cauchy_estimate_max a r U f hr hf hsub
  refine ⟨b, hb, hmax, fun n => ?_⟩
  rw [div_mul_eq_mul_div]
  exact hbound n

theorem holomorphicDerivatives : holomorphicDerivatives_type :=
  DiskCauchyDerivatives.holomorphicOn_iteratedDeriv

theorem morera : morera_type := Morera.morera

end FourVolumeAnalysis.AN04.C01_03
