import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Weighted.WeakEndpointExtension
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.SingularIntegrals.HomogeneousPrincipalValue
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

open Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace Specs.FourierAN06.Weighted

open Specs.AN06.Geometry (Point)
open Specs.AN06.SingularIntegrals
open Specs.AN06.Weighted
  (isApValue weightMeasureValue WeightedComplexOperator WeightedOperatorAgrees)

noncomputable section

abbrev WeakEndpointOperator {d : ℕ} (w : Point d → ℝ) :=
  Lp ℂ 1 (weightMeasureValue w) →ₗ[ℂ] (Point d →ₘ[weightMeasureValue w] ℂ)

/-- Compatibility with the initial and strong weighted actions, and the
joint weak estimate for the weak action and the actual integral truncations. -/
def WeakEndpointAction {d : ℕ} (T : Operator d) (K : Kernel d) (w : Point d → ℝ)
    (S : WeakEndpointOperator w) (C : ℝ≥0) : Prop :=
  let μ := weightMeasureValue w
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

/-- Convergence through all positive radii, almost everywhere and in measure
over the whole weighted space. -/
def WeakEndpointPrincipalValues {d : ℕ} (K : Kernel d) (w : Point d → ℝ)
    (S : WeakEndpointOperator w) : Prop :=
  let μ := weightMeasureValue w
  ∀ (f : Point d → ℂ) (hf : MemLp f 1 μ),
    (∀ᵐ x ∂volume, Tendsto (fun ε => radialTruncation K f ε x)
      (𝓝[>] 0) (𝓝 (S (hf.toLp f) x))) ∧
    TendstoInMeasure μ (radialTruncation K f) (𝓝[>] 0) (S (hf.toLp f) : Point d → ℂ)

/-- The weighted weak endpoint for standard kernels, with principal-value
convergence to the same extension in the homogeneous convolution case. -/
def WeakEndpoint : Prop :=
  ∀ {d : ℕ}, 0 < d →
    ∀ (T : Operator d) (K : Kernel d) (α : ℝ) (A : ℝ≥0), StandardKernel T K α A →
    ∀ (w : Point d → ℝ), isApValue 1 w →
      ∃ (S : WeakEndpointOperator w) (C : ℝ≥0), WeakEndpointAction T K w S C ∧
        ∀ k : Point d → ℂ, HomogeneousKernel k → SmoothL2Action T k →
          (∀ x y, x ≠ y → K x y = convolutionKernel k x y) →
          WeakEndpointPrincipalValues K w S

/-- The homogeneous case stated with the companion convolution hypotheses. -/
def HomogeneousWeakEndpoint : Prop :=
  ∀ {d : ℕ}, 0 < d →
    ∀ (k : Point d → ℂ) (T : Operator d), HomogeneousKernel k → SmoothL2Action T k →
    ∀ (w : Point d → ℝ), isApValue 1 w →
      ∃ (S : WeakEndpointOperator w) (C : ℝ≥0),
        WeakEndpointAction T (convolutionKernel k) w S C ∧
        WeakEndpointPrincipalValues (convolutionKernel k) w S

end

end Specs.FourierAN06.Weighted
