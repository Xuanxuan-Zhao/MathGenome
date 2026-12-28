import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.D02_01
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.TorusCover
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.EllipticCounts
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch22.EntireEllipticConstant

namespace FourVolumeAnalysis.AN04.D02_01

theorem entire_constant : Specs.FourVolumeAnalysis.AN04.D02_01.entire_constant := by
  intro a b hab f hf hp
  obtain ⟨d, _, ha, hd, he⟩ := PositivePeriods.orient a b hab
  exact D12Complex.Ch22.EntireEllipticConstant.entire_elliptic_constant a d ha hd f hf
    ((PositivePeriods.periodic_iff a b d he f).mpr hp)

theorem complex_tori_residues_divisors :
    Specs.FourVolumeAnalysis.AN04.D02_01.complex_tori_residues_divisors :=
  ⟨TorusCover.surface_cover, TorusCover.sheets, TorusCover.correspondence,
    entire_constant, EllipticCounts.residues, EllipticCounts.counts,
    EllipticCounts.sum_constraint⟩

end FourVolumeAnalysis.AN04.D02_01
