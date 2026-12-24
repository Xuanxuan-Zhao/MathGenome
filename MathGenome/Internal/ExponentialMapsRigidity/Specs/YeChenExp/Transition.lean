import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.WeakIntegration

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Specs.YeChenExp.Transition

open Base WeakData SmoothEnergy WeakIntegration NormalizedCompactness

/-- The local error bound for composition with the inverse of a smooth
Beltrami solution, in the indicated source and target charts. -/
def smooth_transition_estimate_type : Prop :=
  ∀ (H : Sphere ≃ₜ Sphere) (b β : SphereBeltramiCoefficient) (k : ℝ)
    (c d : SphereChart) (U V K : Set ℂ) (g dx dy : ℂ → ℂ),
    IsSmoothSphereDiffeomorphism H → SolvesSphereBeltrami H b →
    BeltramiBound b k → k < 1 →
    ContinuousOn g U → HasWeakGradientOn U g dx dy →
    (∀ᵐ z ∂planeArea.restrict U,
      wirtingerBar (dx z) (dy z) = beltramiInChart c β z * wirtinger (dx z) (dy z)) →
    IsOpen V → IsCompact K → K ⊆ U →
    V ⊆ chartMapDomain H.symm d c → MapsTo (chartMap H.symm d c) V K →
    ∃ q, HasWeakDbarOn V (g ∘ chartMap H.symm d c) q ∧
      (∫⁻ w in V, ENNReal.ofReal (‖q w‖ ^ 2) ∂planeArea) ≤
        ENNReal.ofReal ((1 - k ^ 2)⁻¹) *
        ∫⁻ z in K, ENNReal.ofReal
          (‖wirtinger (dx z) (dy z)‖ ^ 2 *
            ‖beltramiInChart c β z - beltramiInChart c b z‖ ^ 2) ∂planeArea

/-- On a compact part of the source of a local solution the error term
tends to zero along the smooth approximating sequence. -/
def transition_error_tendsto_zero_type : Prop :=
  ∀ (β : SphereBeltramiCoefficient) (k : ℝ) (b : ℕ → SphereBeltramiCoefficient)
    (c : SphereChart) (K : Set ℂ) (p : ℂ → ℂ),
    BeltramiBound β k → k < 1 → SmoothBeltramiApproximation β k b →
    MemLp p 2 (planeArea.restrict K) →
    Tendsto (fun n => ENNReal.ofReal ((1 - k ^ 2)⁻¹) *
      ∫⁻ z in K, ENNReal.ofReal
        (‖p z‖ ^ 2 * ‖beltramiInChart c β z - beltramiInChart c (b n) z‖ ^ 2)
          ∂planeArea) atTop (𝓝 0)

/-- A local continuous weak solution is holomorphic in the coordinates of
the homeomorphic limit of the smooth normalized solutions. -/
def beltrami_transition_type : Prop :=
  ∀ (β : SphereBeltramiCoefficient) (k : ℝ) (b : ℕ → SphereBeltramiCoefficient)
    (H : ℕ → Sphere ≃ₜ Sphere) (G : Sphere ≃ₜ Sphere),
    BeltramiBound β k → k < 1 → SmoothBeltramiApproximation β k b →
    (∀ n, IsSmoothSphereDiffeomorphism (H n) ∧ IsNormalizedBeltramiSolution (b n) (H n)) →
    IsNormalizedBeltramiSolution β G →
    TendstoUniformlyChordal (fun n => (H n).symm) G.symm →
    ∀ (c d : SphereChart) (U : Set ℂ) (g : ℂ → ℂ),
      U ⊆ chartMapDomain G c d → ContinuousOn g U →
      SolvesBeltramiOn U g (beltramiInChart c β) →
      D12Complex.HolomorphicOn (chartMap G c d '' U) (g ∘ chartMap G.symm d c)

/-- Every bounded measurable coefficient admits a normalized solution
whose charts effect the holomorphic transition for all local solutions. -/
def normalized_beltrami_transition_type : Prop :=
  ∀ (β : SphereBeltramiCoefficient) (k : ℝ),
    IsMeasurableBeltrami β → BeltramiBound β k → k < 1 →
    ∃ G : Sphere ≃ₜ Sphere, IsNormalizedBeltramiSolution β G ∧
      ∀ (c d : SphereChart) (U : Set ℂ) (g : ℂ → ℂ),
        U ⊆ chartMapDomain G c d → ContinuousOn g U →
        SolvesBeltramiOn U g (beltramiInChart c β) →
        D12Complex.HolomorphicOn (chartMap G c d '' U) (g ∘ chartMap G.symm d c)

end Specs.YeChenExp.Transition
