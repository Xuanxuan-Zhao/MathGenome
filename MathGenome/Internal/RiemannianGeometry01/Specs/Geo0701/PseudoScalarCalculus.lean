import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.PseudoMetricData
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.ScalarCalculus

/-! Scalar calculus for the nondegenerate metrics of C02.13. -/

namespace Geo0701.PseudoScalarCalculus.Specs

open SmoothManifolds.AtlasData SmoothManifolds.MapData SmoothManifolds.TangentData
  SmoothManifolds.SectionExtensionData
open P202.ConnectionData
open Geo0701.PseudoMetricData.Specs

universe u

def gradient_smoothType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : PseudoMetric S) (f : GlobalSmooth S),
    SmoothSection (tangentBundle S) (gradient g f)

def gradient_actionType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : PseudoMetric S) (f : GlobalSmooth S) (X : Field S) (p : M),
    g.form p (gradient g f p) (X.val p) = (act S X f).val p

def hessian_derivationType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : PseudoMetric S) (C : Connection (tangentBundle S)), IsLeviCivita g C →
      ∀ (f : GlobalSmooth S) (X Y : Field S) (p : M),
        hessian g C f p (X.val p) (Y.val p) =
          (act S X (act S Y f)).val p - (act S (C.cov X Y) f).val p

def hessian_symmetricType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : PseudoMetric S) (C : Connection (tangentBundle S)), IsLeviCivita g C →
      ∀ (f : GlobalSmooth S) (p : M), (hessian g C f p).IsSymm

/-- Smooth covariant tensors are tested by evaluation on arbitrary smooth fields. -/
def hessian_smoothType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : PseudoMetric S) (C : Connection (tangentBundle S)) (f : GlobalSmooth S)
    (X Y : Field S),
    (fun p => hessian g C f p (X.val p) (Y.val p)) ∈ globalSmoothAlgebra S

def laplacian_eq_divergenceType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : PseudoMetric S) (C : Connection (tangentBundle S)) (f : GlobalSmooth S),
    ∃ G : Field S, G.val = gradient g f ∧
      ∀ p, laplacian g C f p = P202.ScalarData.divergence C G p

def gradientSquare_smoothType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : PseudoMetric S) (f : GlobalSmooth S), gradientSquare g f ∈ globalSmoothAlgebra S

def gradientSquare_derivativeType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : PseudoMetric S) (C : Connection (tangentBundle S)), IsLeviCivita g C →
      ∀ (f : GlobalSmooth S) (p : M) (v : TangentSpace S p),
        scalarDerivative S (gradientSquare g f) p v =
          2 * hessian g C f p v (gradient g f p)

def metricTrace_differentialSquareType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : PseudoMetric S) (f : GlobalSmooth S) (p : M),
    metricTrace g p ((differential f p).smulRight (differential f p)) = gradientSquare g f p

def conformalCorrection_symmetricType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : PseudoMetric S) (C : Connection (tangentBundle S)), IsLeviCivita g C →
      ∀ (f : GlobalSmooth S) (p : M), (conformalCorrection g C f p).IsSymm

def conformalCorrection_smoothType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : PseudoMetric S) (C : Connection (tangentBundle S)) (f : GlobalSmooth S)
    (X Y : Field S),
    (fun p => conformalCorrection g C f p (X.val p) (Y.val p)) ∈ globalSmoothAlgebra S

def metricTrace_conformalCorrectionType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : PseudoMetric S) (C : Connection (tangentBundle S)) (f : GlobalSmooth S) (p : M),
    metricTrace g p (conformalCorrection g C f p) =
      laplacian g C f p + ((n : ℝ) - 2) * gradientSquare g f p / 2

end Geo0701.PseudoScalarCalculus.Specs
