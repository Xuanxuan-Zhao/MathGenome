import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.GlobalHyperbolicity

set_option autoImplicit false

namespace Specs.Geo0702.Causal.Attainment

open SmoothManifolds.AtlasData (SmoothManifold)
open Specs.Geo0702.Causal.Conventions Specs.Geo0702.Causal.Relations
open Specs.Geo0702.Causal.GlobalHyperbolicity

universe u

/-- In a globally hyperbolic spacetime every causally related pair admits a
causal connector on the unit interval realizing its time separation. -/
def TimeSeparationAttained : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (X : Spacetime S), GloballyHyperbolic X →
    ∀ p q : M, CausalReachable X p q →
      ∃ c : ℝ → M, IsFutureCausalOn X.timeOrientation c 0 1 ∧ c 0 = p ∧ c 1 = q ∧
        ENNReal.ofReal (lorentzianLength X.metric.toPseudoMetric c 0 1) = timeSeparation X p q

end Specs.Geo0702.Causal.Attainment
