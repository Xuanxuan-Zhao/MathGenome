import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.IdealDefs
import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.TraceIdeals.Lidskii

namespace FourVolumeAnalysis.AN09.Specs
open ExpandedFA.TraceIdeals.Lidskii.Spec
open ExpandedFA.TraceIdeals.WeylProducts.Spec

def lidskii : Prop :=
  ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : H →L[ℂ] H), MemSchattenValue 1 A →
    Summable (fun i : EigenvalueIndex A => ‖eigenvalue A i‖) ∧
    HasSum (eigenvalue A) (idealTraceValue A)

def lidskii_multiplicity : Prop :=
  ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : H →L[ℂ] H), MemSchattenValue 1 A → ∀ z : NonzeroEigenvalues A,
    FiniteDimensional ℂ (Module.End.maxGenEigenspace A.toLinearMap z.val) ∧
    0 < algebraicMultiplicity A z.val ∧
    ∃ p : ℕ, 1 ≤ p ∧ ∀ m : ℕ, p ≤ m →
      Module.End.genEigenspace A.toLinearMap z.val m =
        Module.End.maxGenEigenspace A.toLinearMap z.val

end FourVolumeAnalysis.AN09.Specs
