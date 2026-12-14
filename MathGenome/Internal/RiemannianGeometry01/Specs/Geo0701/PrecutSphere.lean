import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.ConvexNormalNeighborhoods
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.CompleteExponentialMinimizers

set_option autoImplicit false

namespace Specs.Geo0701.PrecutSphere

open SmoothManifolds.AtlasData P202.MetricData P202.ConnectionData
  P202.LeviCivitaData P202.GeodesicData P202.ConvexNormalData P202.CompleteExponentialData
open _root_.D13Unified (OpenTimeInterval)
open Set Filter
open scoped Topology

universe u

/-- Small spheres at an interior point of a unit-speed minimizing segment
split the length distance. Their minimizing crossing points are trapped
near the original backward intersection as the endpoint approaches the center. -/
def precut_sphereType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [PreconnectedSpace M]
    {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S)
    (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (I : OpenTimeInterval) (q : ℝ → Phase S) {s t : ℝ},
      0 < t → t < s →
      Icc 0 s ⊆ I.carrier → IsGeodesicOn S C I.carrier q →
      (∀ r ∈ Icc 0 s, tangentNorm g (q r).1 (q r).2 = 1) →
      lengthDistance g (q 0).1 (q s).1 = s →
      let p := (q 0).1
      let y := (q t).1
      ∃ (U : Set M) (ε : ℝ), IsConvexNormalNeighborhood S g C y U ∧
        0 < ε ∧ ε ≤ min t (s - t) ∧
        ∀ δ ∈ Ioo (0 : ℝ) ε,
          let sphere := {w : M | lengthDistance g y w = δ}
          let w₀ := (q (t - δ)).1
          IsCompact sphere ∧ sphere ⊆ U ∧ w₀ ∈ sphere ∧
          (∀ z, lengthDistance g y z < δ →
            ∃ w ∈ sphere, lengthDistance g p z = lengthDistance g p w + lengthDistance g w z ∧
              IsMinOn (fun v => lengthDistance g p v + lengthDistance g v z) sphere w) ∧
          (∀ w ∈ sphere, IsMinOn (fun v => lengthDistance g p v + lengthDistance g v y) sphere w →
            w = w₀) ∧
          ∀ V ∈ 𝓝 w₀, ∀ᶠ z in 𝓝 y,
            ∀ w ∈ sphere, IsMinOn (fun v => lengthDistance g p v + lengthDistance g v z) sphere w →
              w ∈ V

end Specs.Geo0701.PrecutSphere
