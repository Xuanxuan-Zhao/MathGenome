import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.D03_03

open Set MeasureTheory D12Complex
namespace FourVolumeAnalysis.Nevanlinna.Expected

/-- The implied constants depend only on the function and the shift. -/
def exceptionalLogDerivative : Prop :=
  ∀ F : Map, NonconstantMap F → ∃ K : ℂ → ℝ, ∀ A : Finset ℂ,
    ∃ E : Set ℝ, E ⊆ Ici 1 ∧ MeasurableSet E ∧ volume E < ⊤ ∧
      ∀ a ∈ A, 0 < K a ∧ ∀ r : ℝ, 1 ≤ r → r ∉ E →
        |proximity (meromorphicDiv (derivative F)
          (meromorphicSub F (fun _ => sphereFinite a))) r| ≤
          K a * (Real.log (1 + characteristic F r) + Real.log r)

end FourVolumeAnalysis.Nevanlinna.Expected
