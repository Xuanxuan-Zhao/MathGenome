import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.C03_02
import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.SpectralMeasure.ArbitraryCyclicSum

open ExpandedFA.SpectralMeasure MeasureTheory
open ExpandedFA.SpectralMeasure.ArbitraryCyclicSum.Spec

namespace FourVolumeAnalysis.AN09.PVMSpec
universe u

/-- One resolution serves all vectors. Decomposition includes the unitary
from the possibly uncountable Hilbert sum given by summing the inclusions. -/
def cyclicMultiplicationModels : Prop :=
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Nontrivial H] (N : H →L[ℂ] H) (hN : IsStarNormal N),
    Decomposition N ∧
    ∃ E : ProjectionValuedMeasure (spectrum ℂ N) H, NormalPVM.Spec.Resolves N E ∧
    ∀ e : H,
      (cyclicSpace N e : Set H) =
        closure (Set.range (fun f : C(spectrum ℂ N, ℂ) => cfcHom hN f e)) ∧
      IsReducing N (cyclicSpace N e) ∧
      (∀ x ∈ cyclicSpace N e, star N x ∈ cyclicSpace N e) ∧
      ∃ U : Lp ℂ 2 (E.diagonalMeasure e) ≃ₗᵢ[ℂ] cyclicSpace N e,
        ∀ f, (U (CyclicModel.Spec.multiplier (E.diagonalMeasure e)
          (CyclicModel.Spec.coordinate N) f) : H) = N (U f : H)

end FourVolumeAnalysis.AN09.PVMSpec
