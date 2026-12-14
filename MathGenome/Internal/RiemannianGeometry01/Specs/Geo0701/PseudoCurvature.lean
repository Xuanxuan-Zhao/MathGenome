import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.PseudoMetricData
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.RicciScalarBianchi

/-! Covariant curvature and its Ricci contraction in the slot order of C02.13. -/

namespace Geo0701.PseudoCurvature.Specs

open SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.ConnectionData P202.MetricData
open Geo0701.PseudoMetricData.Specs

universe u

/-- Covariant curvature is smooth when evaluated on four smooth fields. -/
def curvatureForm_smoothType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : PseudoMetric S) (C : Connection (tangentBundle S)) (X Y Z T : Field S),
    (fun p => curvatureForm g C p ![X.val p, Y.val p, Z.val p, T.val p]) ∈
      SmoothManifolds.globalSmoothAlgebra S

/-- Levi–Civita curvature has both skew symmetries, pair exchange and first Bianchi. -/
def curvatureForm_algebraicType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : PseudoMetric S) (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ p, MetricTensorAlgebra.Specs.IsAlgebraicCurvature (curvatureForm g C p)

/-- Contraction of the covariant curvature gives the ordinary endomorphism trace. -/
def ricci_eq_curvatureTraceType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : PseudoMetric S) (C : Connection (tangentBundle S)) (p : M),
    ricci g C p = P202.RicciData.ricci (curvatureTensor C) p

/-- Ricci is smooth when evaluated on two smooth fields. -/
def ricci_smoothType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : PseudoMetric S) (C : Connection (tangentBundle S)) (Y T : Field S),
    (fun p => ricci g C p (Y.val p) (T.val p)) ∈ SmoothManifolds.globalSmoothAlgebra S

/-- In the positive case the P202 curvature has its final two slots reversed. -/
def curvatureForm_ofRiemannianType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : RiemannianMetric S) (C : Connection (tangentBundle S))
    (p : M) (x y z t : TangentSpace S p),
    curvatureForm (ofRiemannian g) C p ![x, y, z, t] =
      P202.CurvatureData.curvatureForm g (curvatureTensor C) p x y t z

/-- The intrinsic metric trace agrees with the P202 trace in positive signature. -/
def metricTrace_ofRiemannianType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : RiemannianMetric S) (p : M) (B : LinearMap.BilinForm ℝ (TangentSpace S p)),
    metricTrace (ofRiemannian g) p B = P202.RicciData.metricTrace g p B

end Geo0701.PseudoCurvature.Specs
