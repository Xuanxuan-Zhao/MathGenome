import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_Klein

/-! Zero separation of hyperbolic lines with a shared ideal endpoint (GEO03-C05-06). -/
set_option autoImplicit false

namespace JointGeometry.AsymptoticDistanceSpecs

open SmoothManifolds.AtlasData
open P202.ConnectionData P202.LeviCivitaData P202.MetricData P202.ModelPolarData
open P202.HyperboloidData (Ambient)
open SpaceFormSpecs LorentzDistanceSpecs Set

/-- The distance between points of the two sets can be made arbitrarily small,
and the infimum of all such distances is zero. -/
def ZeroSeparation {S : SmoothManifold 2 .euclidean (Hyperboloid 2)}
    (g : RiemannianMetric S) (L M : Set (Hyperboloid 2)) : Prop :=
  (∀ ε : ℝ, 0 < ε → ∃ p ∈ L, ∃ q ∈ M, lengthDistance g p q < ε) ∧
    sInf {d : ℝ | ∃ p ∈ L, ∃ q ∈ M, d = lengthDistance g p q} = 0

/-- Distinct Lorentz sections sharing a future null ray have zero separation. -/
def sectionsType : Prop :=
  ∀ {S : SmoothManifold 2 .euclidean (Hyperboloid 2)}
    {g : RiemannianMetric S} {C : Connection (tangentBundle S)},
    HasProjectionChart S → IsInducedHyperboloidMetric g → IsLeviCivita g C →
    ∀ W V : Submodule ℝ (Ambient 2), IsLorentzPlane W → IsLorentzPlane V → W ≠ V →
      ∀ l : Ambient 2, l ∈ W → l ∈ V → 0 < l.2 → lorentz l l = 0 →
        ZeroSeparation g {p | p.val ∈ W} {q | q.val ∈ V}

/-- In the closed Klein ball, one common boundary point suffices for
two distinct complete geodesic images to have zero separation. -/
def geodesicsType : Prop :=
  ∀ {S : SmoothManifold 2 .euclidean (Hyperboloid 2)}
    {g : RiemannianMetric S} {C : Connection (tangentBundle S)},
    HasProjectionChart S → IsInducedHyperboloidMetric g → IsLeviCivita g C →
    ∀ L M : Set (Hyperboloid 2), IsGeodesicLine g C L → IsGeodesicLine g C M → L ≠ M →
      ∀ k : KleinSpecs.E 2, k ∈ Metric.sphere 0 1 →
        k ∈ closure (KleinSpecs.project '' L) → k ∈ closure (KleinSpecs.project '' M) →
        ZeroSeparation g L M

end JointGeometry.AsymptoticDistanceSpecs
