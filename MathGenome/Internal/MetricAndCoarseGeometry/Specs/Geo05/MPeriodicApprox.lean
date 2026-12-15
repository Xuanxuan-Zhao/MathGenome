import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MPeriodic

open Filter
open scoped MeasureTheory

namespace Geo05.MPeriodicApproxSpec

open MPeriodicSpec

/-- Smooth real periodic functions approximate a periodic Sobolev function and its
gradient simultaneously in the scalar and Euclidean vector (L^2) norms. -/
def SmoothApproximation : Prop :=
  ∀ (f : TorusL2) (G : TorusVectorL2), HasDistributionalGradient f G →
    ∃ (φ : ℕ → MTorusSpec.T → ℝ) (u : ℕ → TorusL2) (V : ℕ → TorusVectorL2),
      (∀ n, IsSmoothPeriodic (φ n)) ∧
      (∀ n, u n =ᵐ[MTorusSpec.haar] φ n) ∧
      (∀ n i, (fun x => WithLp.ofLp (V n x) i) =ᵐ[MTorusSpec.haar]
        periodicPartial (φ n) i) ∧
      Tendsto u atTop (nhds f) ∧ Tendsto V atTop (nhds G)

end Geo05.MPeriodicApproxSpec
