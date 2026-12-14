import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.PseudoCovariantForms

/-! Smoothness and covariant differentiation of the metric trace in C02.13. -/

namespace Geo0701.PseudoTraceDerivative.Specs

open SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.ConnectionData
open Geo0701.PseudoMetricData.Specs (PseudoMetric IsLeviCivita metricTrace ricci scalarCurvature)
open Geo0701.PseudoCovariantForms.Specs (FormFamily IsSmooth derivative)

universe u

/-- A smooth bilinear tensor has smooth metric trace in any signature. -/
def trace_smoothType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : PseudoMetric S) (B : FormFamily S), IsSmooth B →
    (fun p => metricTrace g p (B p)) ∈ SmoothManifolds.globalSmoothAlgebra S

/-- In every tangent direction the differential of the trace is the metric
trace of the corresponding bilinear slice of the covariant derivative. -/
def trace_derivativeType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : PseudoMetric S) (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (B : FormFamily S), IsSmooth B → ∀ (p : M) (x : TangentSpace S p),
    ∃ D : LinearMap.BilinForm ℝ (TangentSpace S p),
      (∀ y z, D y z = derivative C B p x y z) ∧
      scalarDerivative S (fun q => metricTrace g q (B q)) p x = metricTrace g p D

/-- For the metric itself the covariant derivative and the differential of
its smooth metric trace both vanish. -/
def metric_trace_derivativeType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : PseudoMetric S) (C : Connection (tangentBundle S)), IsLeviCivita g C →
    (fun p => metricTrace g p (g.form p)) ∈ SmoothManifolds.globalSmoothAlgebra S ∧
    ∀ (p : M) (x : TangentSpace S p),
      (∀ y z, derivative C g.form p x y z = 0) ∧
      scalarDerivative S (fun q => metricTrace g q (g.form q)) p x = 0

/-- The Ricci tensor defined by the C02.13 contraction is smooth. -/
def ricci_smoothType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : PseudoMetric S) (C : Connection (tangentBundle S)), IsSmooth (ricci g C)

/-- The scalar curvature of the given metric and connection is smooth. -/
def scalar_smoothType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : PseudoMetric S) (C : Connection (tangentBundle S)),
    scalarCurvature g C ∈ SmoothManifolds.globalSmoothAlgebra S

/-- The scalar curvature differential is the metric trace of the
covariant derivative of Ricci. -/
def scalar_derivativeType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : PseudoMetric S) (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (p : M) (x : TangentSpace S p),
    ∃ D : LinearMap.BilinForm ℝ (TangentSpace S p),
      (∀ y z, D y z = derivative C (ricci g C) p x y z) ∧
      scalarDerivative S (scalarCurvature g C) p x = metricTrace g p D

end Geo0701.PseudoTraceDerivative.Specs
