import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.D03_03

open Set MeasureTheory D12Complex
namespace FourVolumeAnalysis.Nevanlinna.Expected

/-- Second main theorem for an arbitrary finite set of distinct sphere values. -/
def secondMainTheorem : Prop :=
  ∀ F : Map, NonconstantMap F → ∀ A : Finset RiemannSphere, 3 ≤ A.card →
    ∃ E : Set ℝ, E ⊆ Ici 1 ∧ MeasurableSet E ∧ volume E < ⊤ ∧
      ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 1 ≤ r → r ∉ E →
        ((A.card : ℝ) - 2) * characteristic F r ≤
          (∑ a ∈ A, reducedCounting F a r) +
            C * (Real.log (1 + characteristic F r) + Real.log r)

end FourVolumeAnalysis.Nevanlinna.Expected
