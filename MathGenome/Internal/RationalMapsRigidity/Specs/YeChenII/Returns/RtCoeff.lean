import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtFlowData
import Mathlib.Analysis.Complex.HasPrimitives

noncomputable section

open Set Metric

namespace YeChenII.RtCoeffSpec

open RtFlowDataSpec (flowPhi flowPsi)

def flowCoefficientsAnalytic_type : Prop :=
  AnalyticOnNhd ℂ flowPhi (ball 0 (1 / 2)) ∧
    AnalyticOnNhd ℂ flowPsi (ball 0 (1 / 2))

def flowAffineStep_type : Prop :=
  ∀ u ∈ ball (0 : ℂ) (1 / 2),
    (∫ t : ℝ in (0 : ℝ)..1, flowPhi u / (1 + (t : ℂ) * u)) = 1

def flowSecondDerivativeCancellation_type : Prop :=
  ∀ u ∈ ball (0 : ℂ) (1 / 2),
    (∫ t : ℝ in (0 : ℝ)..1,
      (t : ℂ) * deriv flowPhi u / (1 + (t : ℂ) * u) -
      (t : ℂ)^2 * flowPhi u / (2 * (1 + (t : ℂ) * u)^2) + flowPsi u) = 0

/-- The same primitive in the derivative variable works on every open
displacement domain. For a periodic displacement on a lift, its composition
is periodic wherever both representatives belong to that domain. -/
def flowCorrectionExact_type : Prop :=
  ∃ Ψ : ℂ → ℂ,
    (∀ u ∈ ball (0 : ℂ) (1 / 2), HasDerivAt Ψ (flowPsi u) u) ∧
    ∀ (U : Set ℂ) (Δ : ℂ → ℂ), IsOpen U → DifferentiableOn ℂ Δ U →
      MapsTo (deriv Δ) U (ball 0 (1 / 2)) →
      (∀ z ∈ U, HasDerivAt (fun w => Ψ (deriv Δ w))
        (flowPsi (deriv Δ z) * iteratedDeriv 2 Δ z) z) ∧
      ((∀ z ∈ U, z + 1 ∈ U → Δ (z + 1) = Δ z) →
        ∀ z ∈ U, z + 1 ∈ U → Ψ (deriv Δ (z + 1)) = Ψ (deriv Δ z))

end YeChenII.RtCoeffSpec
