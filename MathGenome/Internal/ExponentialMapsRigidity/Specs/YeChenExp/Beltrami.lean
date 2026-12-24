import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Transition

noncomputable section

open Filter MeasureTheory

namespace Specs.YeChenExp.Beltrami

open Base WeakData NormalizedCompactness

/-- Existence and uniqueness for the normalization at (0,2\pi i,\infty). -/
def normalized_beltrami_type : Prop :=
  ∀ (β : SphereBeltramiCoefficient) (k : ℝ),
    IsMeasurableBeltrami β → BeltramiBound β k → k < 1 →
    ∃! H : Sphere ≃ₜ Sphere, IsNormalizedBeltramiSolution β H

/-- Common distortion control and convergence in spherical measure give
uniform convergence of the normalized maps and their inverses. -/
def normalized_beltrami_continuity_type : Prop :=
  ∀ (β : ℕ → SphereBeltramiCoefficient) (b : SphereBeltramiCoefficient) (k : ℝ)
    (H : ℕ → Sphere ≃ₜ Sphere) (G : Sphere ≃ₜ Sphere),
    (∀ n, IsMeasurableBeltrami (β n)) → IsMeasurableBeltrami b →
    (∀ n, BeltramiBound (β n) k) → BeltramiBound b k → k < 1 →
    (∀ n, IsNormalizedBeltramiSolution (β n) (H n)) →
    IsNormalizedBeltramiSolution b G →
    TendstoInMeasure sphericalArea (fun n p => β n (D12Complex.finiteCoordinate p)) atTop
      (fun p => b (D12Complex.finiteCoordinate p)) →
    TendstoUniformlyChordal (fun n => H n) G ∧
      TendstoUniformlyChordal (fun n => (H n).symm) G.symm

/-- At the zero coefficient the normalized map is the identity. -/
def normalized_beltrami_zero_type : Prop :=
  IsNormalizedBeltramiSolution (fun _ => 0) (Homeomorph.refl Sphere)

end Specs.YeChenExp.Beltrami
