import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.Quasiperiods
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.Cubic
import MathGenome.Internal.ComplexAnalysis.Specs.D12Complex.Ch22.ChordTangentGroup

namespace Specs.FourVolumeAnalysis.AN04.D02_04
open Specs.D12Complex.Ch22

/-- Theorem 7.4. The coordinate formulas identify the map Φ used in the
group isomorphism with the Weierstrass parametrization, including at zero.
The secant equality is pointwise for distinct finite abscissas and holds
as an equality of punctured germs in either variable. -/
def quasiperiods_and_addition : Prop :=
  Quasiperiods.series ∧ Quasiperiods.translations ∧
  TorusCubicLocalMap.formulas_type ∧
  ChordTangentGroup.chord_tangent_group_type ∧
  ChordTangentGroup.geometric_addition_type ∧
  ChordTangentGroup.exceptional_rules_type ∧
  ChordTangentGroup.inversion_homogeneous_type ∧
  ChordTangentGroup.intersection_geometry_type ∧
  SecantAddition.addition_formula_type ∧
  SecantAddition.meromorphic_identity_type

end Specs.FourVolumeAnalysis.AN04.D02_04
