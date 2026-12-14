import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.ParallelFlow
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.CurveCovariantDerivative

set_option autoImplicit false

namespace Specs.Geo0701.FlowIsometry

open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.TangentData SmoothManifolds.MaximalFlowData
open P202.MetricData P202.ConnectionData P202.LeviCivitaData
  P202.ScalarData P202.CurveConnectionData
open Specs.Geo0701.ParallelFlow Set Filter
open scoped Topology

universe u

def time_smoothType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n .euclidean M) (F : CurveFamily M),
    (∀ z, FlowSmoothAt S F z) → ∀ t, IsSmoothMap S S (fun x => F.curve x t)

/-- A parallel gradient flow differentiates to parallel fields along its orbits,
and its time maps are inverse smooth maps that preserve the original metric. -/
def flow_isometryType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n .euclidean M) (g : RiemannianMetric S)
    (C : Connection (tangentBundle S)) (b : GlobalSmooth S) (F : CurveFamily M),
    IsLeviCivita g C → (∀ Y : Field S, C.cov Y (gradient g b) = 0) →
    IsGlobalGradientFlow S g C b F →
    ∃ hs : ∀ t, IsSmoothMap S S (fun x => F.curve x t),
      (∀ t, Function.LeftInverse (fun x => F.curve x (-t)) (fun x => F.curve x t) ∧
        Function.RightInverse (fun x => F.curve x (-t)) (fun x => F.curve x t)) ∧
      (∀ (x : M) (v : TangentSpace S x) (t : ℝ),
        HasCovariantDerivativeAt C (F.curve x)
          (fun s => SmoothManifolds.differential S S _ (hs s) x v) t 0) ∧
      (∀ (t : ℝ) (x : M) (v w : TangentSpace S x),
        pairing g (F.curve x t)
          (SmoothManifolds.differential S S _ (hs t) x v)
          (SmoothManifolds.differential S S _ (hs t) x w) = pairing g x v w)

/-- In the product charts used by `FlowSmoothAt`, the joint differential is
the sum of the flow velocity times the time component and the fixed-time
differential in the state component. The derivative of every smooth
coordinate extension gives the same intrinsic formula. -/
def flow_differentialType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n .euclidean M) (g : RiemannianMetric S)
    (C : Connection (tangentBundle S)) (b : GlobalSmooth S) (F : CurveFamily M),
    IsGlobalGradientFlow S g C b F →
    ∀ (hs : ∀ t, IsSmoothMap S S (fun x => F.curve x t))
      (t : ℝ) (x : M) (e : ModelChart n .euclidean M) (he : e ∈ S.smoothStructure.val)
      (d : ModelChart n .euclidean M) (hd : d ∈ S.smoothStructure.val)
      (hx : x ∈ e.source) (hy : F.curve x t ∈ d.source)
      (G : ℝ × Euclidean n → Euclidean n),
      DifferentiableAt ℝ G (t, (e x).val) →
      (fun z : ℝ × M => G (z.1, (e z.2).val)) =ᶠ[𝓝 (t, x)]
        (fun z => (d (flow F z)).val) →
      ∀ (a : ℝ) (v : TangentSpace S x),
        fderiv ℝ G (t, (e x).val) (a, (tangentStructure S).fiberCoordinates.equiv e he x hx v) =
          (tangentStructure S).fiberCoordinates.equiv d hd (F.curve x t) hy
            (a • (gradient g b).val (F.curve x t) +
              SmoothManifolds.differential S S _ (hs t) x v)

end Specs.Geo0701.FlowIsometry
