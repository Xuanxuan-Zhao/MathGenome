import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.SmoothEnergy
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.NormalizedCompactness
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.WeakPass

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

namespace Specs.YeChenExp.WeakIntegration

open Base WeakData SmoothEnergy NormalizedCompactness

/-- Smooth compactly supported finite representatives with a common norm
bound and almost everywhere convergence in both conformal charts. -/
def SmoothBeltramiApproximation (β : SphereBeltramiCoefficient) (k : ℝ)
    (b : ℕ → SphereBeltramiCoefficient) : Prop :=
  (∀ n, ContDiff ℝ ∞ (b n) ∧ HasCompactSupport (b n) ∧ ∀ z, ‖b n z‖ ≤ k) ∧
  (∀ c : SphereChart, ∀ᵐ z ∂planeArea,
    Tendsto (fun n => beltramiInChart c (b n) z) atTop (𝓝 (beltramiInChart c β z))) ∧
  TendstoInMeasure sphericalArea (fun n p => b n (D12Complex.finiteCoordinate p)) atTop
    (fun p => β (D12Complex.finiteCoordinate p))

abbrev SmoothBeltramiApproximation_type :=
  SphereBeltramiCoefficient → ℝ → (ℕ → SphereBeltramiCoefficient) → Prop

def smooth_beltrami_approximation_type : Prop :=
  ∀ (β : SphereBeltramiCoefficient) (k : ℝ),
    IsMeasurableBeltrami β → BeltramiBound β k →
    ∃ b, SmoothBeltramiApproximation β k b

/-- Existence by smooth approximation. The sequence has already been
restricted to a subsequence on which both maps and inverses converge. -/
def weak_integration_type : Prop :=
  ∀ (β : SphereBeltramiCoefficient) (k : ℝ),
    IsMeasurableBeltrami β → BeltramiBound β k → k < 1 →
    ∃ (b : ℕ → SphereBeltramiCoefficient) (H : ℕ → Sphere ≃ₜ Sphere)
      (G : Sphere ≃ₜ Sphere) (R M : ℝ),
      SmoothBeltramiApproximation β k b ∧
      (∀ n, IsSmoothSphereDiffeomorphism (H n) ∧ IsNormalizedBeltramiSolution (b n) (H n)) ∧
      IsNormalizedBeltramiSolution β G ∧
      TendstoUniformlyChordal (fun n => H n) G ∧
      TendstoUniformlyChordal (fun n => (H n).symm) G.symm ∧
      0 < R ∧ 0 < M ∧
      (∀ n, HasSphericalLogModulus R M (H n) ∧ HasSphericalLogModulus R M (H n).symm) ∧
      HasSphericalLogModulus R M G ∧ HasSphericalLogModulus R M G.symm ∧
      (∀ n, let E := ENNReal.ofReal (((1 + k) / (1 - k)) + 1) * sphericalArea univ;
             smoothSphericalDirichletEnergy (H n) ≤ E ∧
             smoothSphericalDirichletEnergy (H n).symm ≤ E) ∧
      (∀ (F : ℕ → Sphere ≃ₜ Sphere) (L : Sphere ≃ₜ Sphere),
        (F = H ∧ L = G ∨ F = (fun n => (H n).symm) ∧ L = G.symm) →
        ∀ (c d : SphereChart) (U : Set ℂ), IsOpen U → IsCompact (closure U) →
        closure U ⊆ chartMapDomain L c d →
        (∀ᶠ n in atTop, closure U ⊆ chartMapDomain (F n) c d) ∧
        ∃ C : ℝ≥0, ∀ᶠ n in atTop,
          eLpNorm (fun z => fderiv ℝ (chartMap (F n) c d) z 1) 2 (planeArea.restrict U) ≤ C ∧
          eLpNorm (fun z => fderiv ℝ (chartMap (F n) c d) z Complex.I)
            2 (planeArea.restrict U) ≤ C)

end Specs.YeChenExp.WeakIntegration
