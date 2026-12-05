import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Weighted.SingularOperator

open MeasureTheory
open scoped ENNReal NNReal

namespace Specs.FourierAN06.Weighted

open Specs.AN06.Geometry (Point)
open Specs.AN06.SingularIntegrals (Operator Kernel StandardKernel radialTruncation maximalTruncation)
open Specs.AN06.Weighted
  (isApValue weightMeasureValue WeightedComplexOperator WeightedOperatorAgrees)

noncomputable section

/-- The weak action takes values in measurable functions modulo weighted a.e. equality.
The truncations use the original kernel and Lebesgue integration. -/
def WeakEndpointExtension : Prop :=
  ∀ {d : ℕ}, 0 < d →
    ∀ (T : Operator d) (K : Kernel d) (α : ℝ) (A : ℝ≥0), StandardKernel T K α A →
    ∀ (w : Point d → ℝ), isApValue 1 w →
      let μ := weightMeasureValue w
      ∃ (S : Lp ℂ 1 μ →ₗ[ℂ] (Point d →ₘ[μ] ℂ)) (C : ℝ≥0),
        (∀ (f : Point d → ℂ) (h₁ : MemLp f 1 μ) (h₂ : MemLp f 2 volume),
          (S (h₁.toLp f) : Point d → ℂ) =ᵐ[μ] (T (h₂.toLp f) : Point d → ℂ)) ∧
        (∀ (p : ℝ) (hp : 1 < p),
          letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using hp.le⟩
          ∀ R : WeightedComplexOperator p w, WeightedOperatorAgrees T R →
            ∀ (f : Point d → ℂ) (h₁ : MemLp f 1 μ)
              (hr : MemLp f (ENNReal.ofReal p) μ),
              (S (h₁.toLp f) : Point d → ℂ) =ᵐ[μ] (R (hr.toLp f) : Point d → ℂ)) ∧
        ∀ (f : Point d → ℂ) (hf : MemLp f 1 μ),
          (∀ (x : Point d) (ε : ℝ), 0 < ε →
            IntegrableOn (fun y => K x y * f y) {y | ε < ‖x - y‖} volume) ∧
          (∀ x, ContinuousOn (fun ε => radialTruncation K f ε x) (Set.Ioi 0)) ∧
          (∀ ε : ℝ, 0 < ε → Measurable (radialTruncation K f ε)) ∧
          Measurable (maximalTruncation K f) ∧
          ∀ t : ℝ, 0 < t →
            μ {x | t < ‖S (hf.toLp f) x‖} +
              μ {x | ENNReal.ofReal t < maximalTruncation K f x} ≤
                (C : ℝ≥0∞) / ENNReal.ofReal t * ∫⁻ x, ‖f x‖ₑ ∂μ

end

end Specs.FourierAN06.Weighted
