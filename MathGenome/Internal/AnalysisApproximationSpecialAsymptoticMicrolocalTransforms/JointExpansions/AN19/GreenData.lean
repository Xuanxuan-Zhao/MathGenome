import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.GreenData
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

noncomputable section
open MeasureTheory
namespace JointExpansions.AN19.GreenData

abbrev greenKernel : JointExpansions.AN19.Expected.greenKernelType :=
  JointExpansions.AN19.greenKernel

abbrev spaceL2 : JointExpansions.AN19.Expected.spaceL2Type :=
  JointExpansions.AN19.spaceL2

abbrev restrictedL2 : JointExpansions.AN19.Expected.restrictedL2Type :=
  JointExpansions.AN19.restrictedL2

abbrev greenIntegral : JointExpansions.AN19.Expected.greenIntegralType :=
  JointExpansions.AN19.greenIntegral

abbrev isRestrictedGreen : JointExpansions.AN19.Expected.isRestrictedGreenType :=
  JointExpansions.AN19.isRestrictedGreen

abbrev inSchrodingerDomain : JointExpansions.AN19.Expected.inSchrodingerDomainType :=
  JointExpansions.AN19.inSchrodingerDomain

abbrev schrodingerGraph : JointExpansions.AN19.Expected.schrodingerGraphType :=
  JointExpansions.AN19.schrodingerGraph

abbrev isSchrodingerInverse : JointExpansions.AN19.Expected.isSchrodingerInverseType :=
  JointExpansions.AN19.isSchrodingerInverse

abbrev isFreeInverse : JointExpansions.AN19.Expected.isFreeInverseType :=
  JointExpansions.AN19.isFreeInverse

abbrev hasGreenKernel : JointExpansions.AN19.Expected.hasGreenKernelType :=
  JointExpansions.AN19.hasGreenKernel

theorem greenKernelLocallyIntegrable : Expected.greenKernelLocallyIntegrable := by
  intro k
  have hi : LocallyIntegrable (fun z : E 3 => (‖z‖ : ℂ)⁻¹) volume := by
    refine locallyIntegrable_of_norm_le_rpow (C := 1) (α := 1) ?_ ?_ ?_ ?_
    · norm_num [E, finrank_euclideanSpace_fin]
    · norm_num [E, finrank_euclideanSpace_fin]
    · exact Filter.Eventually.of_forall fun z => by
        simp [Real.rpow_neg_one]
    · exact (Complex.continuous_ofReal.comp (continuous_norm (E := E 3))).measurable.inv.aestronglyMeasurable
  have hc : Continuous (fun z : E 3 =>
      Complex.exp (Complex.I * k * (‖z‖ : ℂ)) / (4 * Real.pi : ℂ)) := by
    fun_prop
  change LocallyIntegrable (JointExpansions.AN19.greenKernel k) volume
  unfold JointExpansions.AN19.greenKernel
  simpa only [div_mul_eq_div_div, ← div_eq_mul_inv] using hi.continuous_mul hc

end JointExpansions.AN19.GreenData
