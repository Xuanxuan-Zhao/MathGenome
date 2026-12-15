import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MPeriodic

open MeasureTheory
open scoped BigOperators NNReal

namespace Geo05.MTorusPartsSpec

open MTorusSpec
open MPeriodicSpec

/-- The lifted classical differential of a flat-Lipschitz representative
is the distributional gradient on the common Haar probability torus. -/
def LipschitzDistributionalGradient : Prop :=
  ∀ (F : PlaneNorm) (u : T → ℝ) (f : TorusL2) (G : TorusVectorL2)
    (C : ℝ≥0),
    (∀ p q : Flat F, dist (u p.toTorus) (u q.toTorus) ≤ (C : ℝ) * flatDist F p q) →
    (u =ᵐ[haar] (f : T → ℝ)) →
    (∀ᵐ p ∂haar, ∀ x : E, proj x = p →
      DifferentiableAt ℝ (u ∘ proj) x ∧
        ∀ v : E, fderiv ℝ (u ∘ proj) x v =
          ∑ i, WithLp.ofLp (G p) i * v i) →
    HasDistributionalGradient f G

end Geo05.MTorusPartsSpec
