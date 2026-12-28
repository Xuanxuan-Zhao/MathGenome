import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.D02_04
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.Quasiperiods
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.Cubic
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch22.ChordTangentGroup

namespace FourVolumeAnalysis.AN04.D02_04
open D12Complex

theorem quasiperiods_and_addition :
    Specs.FourVolumeAnalysis.AN04.D02_04.quasiperiods_and_addition :=
  ⟨Quasiperiods.series, Quasiperiods.translations,
    TorusCubicLocalMap.formulas, ChordTangentGroup.chord_tangent_group,
    ChordTangentGroup.geometric_addition, ChordTangentGroup.exceptional_rules,
    ChordTangentGroup.inversion_homogeneous, ChordTangentGroup.intersection_geometry,
    SecantAddition.addition_formula, SecantAddition.meromorphic_identity⟩

end FourVolumeAnalysis.AN04.D02_04
