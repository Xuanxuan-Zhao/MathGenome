import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.BasisTrace
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.C02_05
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.TraceIdeals.Lidskii
import Mathlib.Analysis.Normed.Operator.Banach

namespace FourVolumeAnalysis.AN09
open ExpandedFA.TraceIdeals.Lidskii.Spec
open ExpandedFA.TraceIdeals.WeylProducts.Spec

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Each fiber of the eigenvalue index counts the dimension of a stabilized
root space, even if the operator is nonnormal. -/
theorem lidskii_multiplicity (A : H →L[ℂ] H) (hA : MemSchatten 1 A)
    (z : NonzeroEigenvalues A) :
    FiniteDimensional ℂ (Module.End.maxGenEigenspace A.toLinearMap z.val) ∧
    0 < algebraicMultiplicity A z.val ∧
    ∃ p : ℕ, 1 ≤ p ∧ ∀ m : ℕ, p ≤ m →
      Module.End.genEigenspace A.toLinearMap z.val m =
        Module.End.maxGenEigenspace A.toLinearMap z.val := by
  have hz : z.val ∈ spectrum ℂ A := by
    rw [ContinuousLinearMap.spectrum_eq]
    exact z.property.2.mem_spectrum
  exact ((C02_05.compactSpectrum A hA.2.1).2.2 z.val z.property.1 hz).2.2

/-- Lidskii's formula for the basis trace on the first Schatten class. -/
theorem lidskii (A : H →L[ℂ] H) (hA : MemSchatten 1 A) :
    Summable (fun i : EigenvalueIndex A => ‖eigenvalue A i‖) ∧
    HasSum (eigenvalue A) (idealTrace A) :=
  ExpandedFA.TraceIdeals.Lidskii.lidskii H A ((memSchatten_one_iff A).mp hA)

end FourVolumeAnalysis.AN09
