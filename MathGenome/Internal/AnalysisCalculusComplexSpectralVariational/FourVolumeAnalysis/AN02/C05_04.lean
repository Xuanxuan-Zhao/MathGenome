import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.C05_04
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN02.C05_03

namespace FourVolumeAnalysis.AN02.Green

theorem lineCoefficients : Specs.FourVolumeAnalysis.AN02.Green.lineCoefficients := by
  intro M P Q c u v
  refine ⟨D04.Green.line_coefficient P Q c u, ?_⟩
  calc
    _ = -Q (c.toFun u) * v 0 + P (c.toFun u) * v 1 :=
      D04.Green.line_coefficient (fun x => -Q x) P c u
    _ = _ := by rw [neg_mul, add_comm, sub_eq_add_neg]

theorem boundaryIdentities : Specs.FourVolumeAnalysis.AN02.Green.boundaryIdentities :=
  ⟨@BoundarySigns.boundary_tangent_normal, @D04.Green.flux_field_identification⟩

theorem green : Specs.FourVolumeAnalysis.AN02.Green.green := by
  intro D hD U P Q hU hcl hP hQ
  exact D04.Green.green hD U P Q hU hcl
    ((D04.crOn_iff_contDiffOn 1 U P hU).mpr hP)
    ((D04.crOn_iff_contDiffOn 1 U Q hU).mpr hQ)

end FourVolumeAnalysis.AN02.Green
