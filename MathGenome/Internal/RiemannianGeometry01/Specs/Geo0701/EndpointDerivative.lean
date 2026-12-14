import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.C0106
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.ConvexNormalNeighborhoods

set_option autoImplicit false

namespace Specs.Geo0701.EndpointDerivative

open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.TangentData SmoothManifolds.MaximalFlowData SmoothManifolds.ProductData
open P202.MetricData P202.ConnectionData P202.GeodesicData P202.ExponentialData
  P202.ConvexNormalData P202.ExponentialJacobiData
open scoped Topology

universe u

/-- The first and second endpoint are jointly smooth on the full time-one domain. -/
def smoothOn : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n .euclidean M) (C : Connection (tangentBundle S))
    (F : CurveFamily (Phase S)), IsMaximalFamily S C F →
    ManifoldSmoothOn (phaseManifold S).smoothStructure.val (endpointAtlas S)
      (endpointMap S F) (exponentialDomain F)

/-- Use the same base chart in the input bundle chart and for the first endpoint.
In the decoded product coordinates the derivative is (a,b) ↦ (a,H a + D b).
The vertical block is the canonical fiber differential in the two fiber charts. -/
def coordinateDerivative : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n .euclidean M) (C : Connection (tangentBundle S))
    (F : CurveFamily (Phase S)), IsMaximalFamily S C F →
    ∀ (p : M) (v : TangentSpace S p), (⟨p, v⟩ : Phase S) ∈ exponentialDomain F →
    ∀ (e d : ModelChart n .euclidean M) (he : e ∈ S.smoothStructure.val)
      (hd : d ∈ S.smoothStructure.val) (hp : p ∈ e.source)
      (hq : fiberExponential F p v ∈ d.source),
      let w : Phase S := ⟨p, v⟩
      let B := tangentStructure S
      let A := B.productCoordinates.linearEquiv
      let b := B.chart e he
      let c := productChart B.productCoordinates e d
      let E := B.fiberCoordinates.equiv e he p hp
      let Q := B.fiberCoordinates.equiv d hd (fiberExponential F p v) hq
      let z := ((e p).val, E v)
      ∃ (K : Euclidean n × Euclidean n → Euclidean n × Euclidean n)
        (H D : Euclidean n →L[ℝ] Euclidean n),
        (∃ W : Set (Euclidean n × Euclidean n),
          IsOpen W ∧ z ∈ W ∧ ContDiffOn ℝ (⊤ : ℕ∞) K W) ∧
        (fun x : Phase S => A (K (A.symm (b x).val))) =ᶠ[𝓝 w]
          (fun x => (c (endpointMap S F x)).val) ∧
        (∀ y : Euclidean n, D y = Q (fiberDifferential S F p v (E.symm y))) ∧
        let fst := ContinuousLinearMap.fst ℝ (Euclidean n) (Euclidean n)
        let snd := ContinuousLinearMap.snd ℝ (Euclidean n) (Euclidean n)
        let L := fst.prod (H.comp fst + D.comp snd)
        HasFDerivAt K L z ∧
        (Function.Bijective L ↔ Function.Bijective (fiberDifferential S F p v))

end Specs.Geo0701.EndpointDerivative
