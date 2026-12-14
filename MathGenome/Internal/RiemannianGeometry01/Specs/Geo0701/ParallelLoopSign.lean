import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.LoopOrientation
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.ParallelTransport
import Mathlib.LinearAlgebra.Determinant

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Geo0701.ParallelLoopSign.Specs

open SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.MetricData P202.ConnectionData P202.CurveData P202.ParallelData
open Set

universe u

/-- Identify tangent fibers using equality of their basepoints. -/
def identifyTangent {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} {p q : M} (h : p = q) :
    TangentSpace S p ≃ₗ[ℝ] TangentSpace S q := by
  subst q
  exact LinearEquiv.refl ℝ _

/-- Parallel transport around the original loop, with its terminal tangent fiber
identified with its initial fiber, has the sign of orientation transport. -/
def transportSignType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S)
    (C : Connection (tangentBundle S)) (_hC : IsMetricConnection C g)
    {a b : ℝ} (hab : a < b) (c : PiecewiseC1Curve S a b) (hc : c a = c b),
    let s : Icc a b := ⟨a, le_rfl, hab.le⟩
    let t : Icc a b := ⟨b, hab.le, le_rfl⟩
    let γ : C(Icc a b, M) := ⟨compactCurve c, continuousOn_iff_continuous_domRestrict.mp c.continuousOn⟩
    let α := Geo0701.FreeLoops.Specs.normalize hab γ hc
    let detP : (TangentSpace S (c a) →ₗ[ℝ] TangentSpace S (c a)) →* ℝ := @LinearMap.det (TangentSpace S (c a)) _ ℝ _ _
    ∃ P : TangentSpace S (c a) ≃ₗ[ℝ] TangentSpace S (c a),
      (∀ ξ, P ξ = identifyTangent hc.symm (transport C c s t ξ)) ∧
      (∀ ξ η, pairing g (c a) (P ξ) (P η) = pairing g (c a) ξ η) ∧
      (detP P = -1 ↔
        Geo0701.LoopOrientation.Specs.Reversing S α) ∧
      (detP P = (1 : ℝ) ↔
        ¬ Geo0701.LoopOrientation.Specs.Reversing S α)

end Geo0701.ParallelLoopSign.Specs
