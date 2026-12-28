import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.C05_07
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN02.WeightedStokes
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN02.GeometricStokes
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN02.CornerStokes

namespace FourVolumeAnalysis.AN02
universe u

theorem finitePiecewiseStokes : Specs.FourVolumeAnalysis.AN02.finitePiecewiseStokesType :=
  ⟨WeightedStokes.weighted, WeightedStokes.unweighted, GeometricStokes.geometric,
    GeometricStokes.patch_deletion, GeometricStokes.endpoints⟩

theorem regularUnionStokes : Specs.FourVolumeAnalysis.AN02.regularUnionStokesType := by
  intro d n A B D s hw hr ho
  obtain ⟨G, hG, value⟩ := GeometricStokes.regular_union (A := A) s hr ho
  refine ⟨G, hG, ?_⟩
  intro ω hω
  obtain ⟨I, hi, occurrences, outer⟩ := WeightedStokes.unweighted D hw ω hω
  have h := value ω hω I hi
  exact ⟨h.trans occurrences, h.trans outer⟩

theorem cornerFacesStokes : Specs.FourVolumeAnalysis.AN02.cornerFacesStokesType.{u} :=
  ⟨resolvedStokes.{u}, depthTwoFiber.{u}⟩

end FourVolumeAnalysis.AN02
