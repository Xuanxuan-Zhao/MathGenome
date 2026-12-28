import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.D03_03

open Set MeasureTheory D12Complex
namespace FourVolumeAnalysis.Nevanlinna.Expected

/-- The second main theorem for the targets in A together with infinity. -/
def reducedFinite : Prop :=
  ∀ F : Map, NonconstantMap F → ∀ A : Finset ℂ, 2 ≤ A.card →
    ∃ E : Set ℝ, E ⊆ Ici 1 ∧ MeasurableSet E ∧ volume E < ⊤ ∧
      ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 1 ≤ r → r ∉ E →
        ((A.card : ℝ) - 1) * characteristic F r ≤
          (∑ a ∈ A, reducedCounting F (sphereFinite a) r) + reducedCounting F sphereInfty r +
            C * (Real.log (1 + characteristic F r) + Real.log r)

end FourVolumeAnalysis.Nevanlinna.Expected
