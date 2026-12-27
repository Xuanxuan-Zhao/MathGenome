import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.VectorSobolev

open MeasureTheory P102.U4 TopologicalSpace
open scoped ENNReal ContDiff
namespace JointAnalysis.AN11.Expected

def smoothIntegerComposition : Prop :=
  ∀ (d k l m : ℕ), 1 ≤ m → ∀ p : ℝ, 1 < p →
    ∃ C : ℝ, 0 < C ∧ ∀ [Fact (1 ≤ ENNReal.ofReal p)]
      (R : ℝ), 0 < R → ∀ (F : Space k → Space l),
      ContDiff ℝ m F → F 0 = 0 →
      ∀ (u : VectorSobolevValue k (⊤ : Opens (Space d)) m (ENNReal.ofReal p))
        (f : Space d → Space k), ContDiff ℝ ∞ f →
        f =ᵐ[volume] vectorUnderlyingValue u →
        vectorEssSupValue ⊤ f ≤ ENNReal.ofReal R →
        ∃ v : VectorSobolevValue l (⊤ : Opens (Space d)) m (ENNReal.ofReal p),
          F ∘ f =ᵐ[volume] vectorUnderlyingValue v ∧
          vectorSobolevNormValue v ≤ C *
            (∑ i ∈ Finset.range m, R ^ i * (derivativeBallSupValue F (i+1) R).toReal) *
            vectorSobolevNormValue u

end JointAnalysis.AN11.Expected
