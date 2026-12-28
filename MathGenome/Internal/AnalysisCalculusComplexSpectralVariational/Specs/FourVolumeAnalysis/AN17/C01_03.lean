import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.C01_02
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.Sobolev

open MeasureTheory TopologicalSpace VariationalNotes.Sobolev
namespace FourVolumeAnalysis.AN17.C01_03Specs

def fixedTraceMinimum : Prop :=
  ∀ {d m : ℕ}, 0 < d → ∀ (Ω : Opens (Domain d)),
    Bornology.IsBounded (Ω : Set (Domain d)) →
    ∀ (p : Exponent), 1 < p.real → ∀ (u₀ : W1p Ω m p)
      (F : Integrand (Domain d) m d) (c : ℝ) (g a : Domain d → ℝ),
    IsCaratheodory (domainMeasure Ω) F →
    (∀ᵐ x ∂domainMeasure Ω, ∀ s, ConvexOn ℝ Set.univ (F x s)) →
    MemLp a (ENNReal.ofReal (p.real / (p.real - 1))) (domainMeasure Ω) →
    (∀ᵐ x ∂domainMeasure Ω, ∀ s t A, |F x s A - F x t A| ≤ a x * ‖s - t‖) →
    0 < c → Integrable g (domainMeasure Ω) →
    (∀ᵐ x ∂domainMeasure Ω, ∀ s A, c * ‖A‖ ^ p.real - g x ≤ F x s A) →
    (∃ v ∈ affineClass Ω m p u₀, ∃ r : ℝ, energy Ω m p F v = (r : EReal)) →
    ∃ u ∈ affineClass Ω m p u₀, ∃ r : ℝ, energy Ω m p F u = (r : EReal) ∧
      ∀ v ∈ affineClass Ω m p u₀, energy Ω m p F u ≤ energy Ω m p F v

end FourVolumeAnalysis.AN17.C01_03Specs
