import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.Forms

open P102.U4 TopologicalSpace MeasureTheory
namespace JointAnalysis.AN11.Expected

def squareZero : Prop :=
  ∀ {d k : ℕ} {B : Opens (Space d)} (ω : ScalarFormValue B k),
    exteriorDValue (exteriorDValue ω) = 0

def ballExact : Prop :=
  ∀ {d k : ℕ} {B : Opens (Space d)} (b : Space d) (r : ℝ),
    (B : Set (Space d)) = Metric.ball b r →
    ∀ ω : ScalarFormValue B (k+1), exteriorDValue ω = 0 →
      (∃ η : ScalarFormValue B k, exteriorDValue η = ω) ∧
      ∀ (V : Opens (Space d)) (h : V ≤ B), ∃ η : ScalarFormValue V k,
        ∀ I, coefficientValue (exteriorDValue η) I =
          restrictDistribution h (coefficientValue ω I)

def ballConstant : Prop :=
  ∀ {d : ℕ} {B : Opens (Space d)} (b : Space d) (r : ℝ),
    (B : Set (Space d)) = Metric.ball b r →
    ∀ u : DistributionSpace ℂ B, (∀ i : Fin d, coeffPartialValue i u = 0) →
      ∃ c : ℂ, ∀ φ : TestSpace ℂ B, u φ = c * ∫ x, φ x

end JointAnalysis.AN11.Expected
