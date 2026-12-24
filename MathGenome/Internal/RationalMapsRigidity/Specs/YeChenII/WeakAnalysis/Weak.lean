import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.WeakAnalysis.Smooth
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.WeakAnalysis.QcPass
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.WeakAnalysis.NormalizedCompactness

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology
open D12Complex (SphereCoordinate)

namespace YeChenII.WeakSpec

open DiskSpec CoefficientSpec QcSpec SmoothSpec NormalizedCompactnessSpec

/-- Convergence of the finite representatives and of their pullbacks to the
standard conformal source charts. -/
def SmoothCoefficientApproximation (k : ℝ) (β : SphereCoefficient univ)
    (b : ℕ → ℂ → ℂ) : Prop :=
  (∀ j, ContDiff ℝ ∞ (b j) ∧ HasCompactSupport (b j) ∧ ∀ z, ‖b j z‖ ≤ k) ∧
  (∀ᵐ x ∂sphericalArea, Tendsto (fun j => OnePoint.elim x 0 (b j)) atTop (𝓝 (β x))) ∧
  (∀ c : SphereCoordinate, ∀ᵐ z ∂planeArea,
    Tendsto (fun j => sphereCoefficientIn c (fun x => OnePoint.elim x 0 (b j)) z)
      atTop (𝓝 (sphereCoefficientIn c β z)))

def smooth_coefficient_approximation_type : Prop :=
  ∀ (β : SphereCoefficient univ) (k : ℝ),
    (∀ᵐ x ∂sphericalArea, ‖β x‖ ≤ k) → k < 1 →
    ∃ b : ℕ → ℂ → ℂ, SmoothCoefficientApproximation k β b

/-- Normalized weak integration by simultaneous uniform approximation of
the smooth maps and their inverses, with common Dirichlet and disk estimates. -/
def weak_normalized_solution_type : Prop :=
  ∀ (k : ℝ), k < 1 →
    ∀ (p q : Fin 3 → S), Function.Injective p → Function.Injective q →
    ∃ R M : ℝ, 0 < R ∧ 0 ≤ M ∧
    ∀ β : SphereCoefficient univ, (∀ᵐ x ∂sphericalArea, ‖β x‖ ≤ k) →
      let E := ENNReal.ofReal ((1 + k) / (1 - k) + 1) * sphericalArea univ
      ∃ (b : ℕ → ℂ → ℂ) (F : ℕ → S ≃ₜ S) (H : S ≃ₜ S),
        SmoothCoefficientApproximation k β b ∧
        (∀ j, NormalizedOnTriples p q (F j) ∧ OrientationSpec.OrientationPreserving (F j) ∧
          SmoothSphereBeltrami (b j) (F j) ∧ SphereSmooth (F j).symm ∧
          sphericalDirichletEnergy (F j) ≤ E ∧ sphericalDirichletEnergy (F j).symm ≤ E ∧
          HasLogarithmicOscillation R M (F j) ∧ HasLogarithmicOscillation R M (F j).symm) ∧
        SphericalUniformLimit (fun j => F j) H ∧
        SphericalUniformLimit (fun j => (F j).symm) H.symm ∧
        NormalizedOnTriples p q H ∧ OrientationSpec.OrientationPreserving H ∧
        SphereWeakBeltrami univ β H ∧
        (∃ e ≤ E, HasSphereDirichletEnergy H e) ∧
        (∃ e ≤ E, HasSphereDirichletEnergy H.symm e) ∧
        HasLogarithmicOscillation R M H ∧ HasLogarithmicOscillation R M H.symm

end YeChenII.WeakSpec
