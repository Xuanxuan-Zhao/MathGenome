import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.PseudoCurvatureDerivative
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.PseudoTraceDerivative
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.RicciScalarBianchi

namespace Geo0701.PseudoBianchiContractions.Specs

open SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.ConnectionData
open Geo0701.PseudoMetricData.Specs
  (PseudoMetric IsLeviCivita curvatureTensor metricTrace ricci scalarCurvature)
open Geo0701.PseudoCurvatureDerivative.Specs (curvatureDerivative)
open Geo0701.PseudoCovariantForms.Specs (derivative divergence)
open Geo0701.MetricTensorAlgebra.Specs (CovariantFour)

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M}

/-- The bilinear slice with the derivative direction and the third curvature
slot free. The other curvature slots retain their original order. -/
def derivativeThirdSlice {V : Type u} [AddCommGroup V] [Module ℝ V]
    (D : V →ₗ[ℝ] CovariantFour V) (x y t : V) : LinearMap.BilinForm ℝ V :=
  LinearMap.mk₂ ℝ (fun a b => D a ![x, y, b, t])
    (by intros; simp only [map_add, add_apply])
    (by intros; simp only [map_smul, smul_apply, smul_eq_mul])
    (fun a b c => ((D a).curryLeft x |>.curryLeft y).cons_add ![t] b c)
    (fun r a b => ((D a).curryLeft x |>.curryLeft y).cons_smul ![t] r b)

/-- Contract the derivative direction against the third curvature slot with the inverse metric. -/
noncomputable def curvatureDivergence (g : PseudoMetric S) (p : M)
    (D : TangentSpace S p →ₗ[ℝ] CovariantFour (TangentSpace S p))
    (x y t : TangentSpace S p) : ℝ :=
  metricTrace g p (derivativeThirdSlice D x y t)

abbrev curvatureDivergenceType := type_of% (@curvatureDivergence)

/-- The covariant derivative of the metric Ricci contraction is the ordinary
contraction of the induced derivative of the curvature operator. -/
def ricci_derivative_eq_contractionType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : PseudoMetric S) (C : Connection (tangentBundle S))
    (p : M) (d y t : TangentSpace S p),
    derivative C (ricci g C) p d y t =
      P202.RicciData.ricciDerivative C (curvatureTensor C) p d y t

/-- The first contraction of differential Bianchi in the order of C02.13. -/
def curvature_divergenceType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : PseudoMetric S) (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (p : M) (x y t : TangentSpace S p),
      curvatureDivergence g p (curvatureDerivative g C p) x y t =
        derivative C (ricci g C) p x y t - derivative C (ricci g C) p y x t

/-- The twice-contracted Bianchi identity for every metric signature. -/
def contracted_bianchiType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : PseudoMetric S) (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (p : M) (z : TangentSpace S p),
      divergence g C (ricci g C) p z =
        (1 / 2) * scalarDerivative S (scalarCurvature g C) p z

end Geo0701.PseudoBianchiContractions.Specs
