import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.C0102
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.PseudoCovariantForms
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.PseudoScalarCalculus

set_option autoImplicit false

namespace Geo0701.CottonHessian.Specs

open SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.ConnectionData P202.InducedConnectionData
open Geo0701.PseudoMetricData.Specs
open Geo0701.PseudoCovariantForms.Specs (FormFamily exteriorDerivative)
open Geo0701.MetricTensorAlgebra.Specs (kulkarniNomizu)

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}

/-- Insert the raised differential in the last slot of the Kulkarni–Nomizu product. -/
noncomputable def gradientWedge (g : PseudoMetric S) (f : GlobalSmooth S)
    (A : FormFamily S) (p : M) (x y t : TangentSpace S p) : ℝ :=
  kulkarniNomizu (A p) (g.form p) ![x, y, t, gradient g f p]

abbrev gradientWedgeType := type_of% (@gradientWedge)

def hessian_dualType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : PseudoMetric S) (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (f : GlobalSmooth S) (K : Connection (cotangentBundle S)),
      DualRule C (cotangentDual S) K →
      ∀ (df : Section (cotangentBundle S)), df.val = differential f →
        ∀ (X Y : Field S) (p : M),
          hessian g C f p (X.val p) (Y.val p) = ((K.cov X df).val p) (Y.val p)

def exteriorDerivative_hessianType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : PseudoMetric S) (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (f : GlobalSmooth S) (p : M) (x y t : TangentSpace S p),
      exteriorDerivative C (hessian g C f) p x y t =
        curvatureForm g C p ![x, y, t, gradient g f p]

def gradientWedge_differentialSquareType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : PseudoMetric S) (f : GlobalSmooth S) (p : M) (x y t : TangentSpace S p),
    gradientWedge g f (fun q => (differential f q).smulRight (differential f q)) p x y t =
      (gradientSquare g f p / 2) * gradientWedge g f g.form p x y t

def gradientWedge_conformalCorrectionType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : PseudoMetric S) (C : Connection (tangentBundle S)) (f : GlobalSmooth S)
    (p : M) (x y t : TangentSpace S p),
    gradientWedge g f (conformalCorrection g C f) p x y t =
      gradientWedge g f (hessian g C f) p x y t

def exteriorDerivative_conformalCorrectionType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : PseudoMetric S) (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (f : GlobalSmooth S) (p : M) (x y t : TangentSpace S p),
      exteriorDerivative C (conformalCorrection g C f) p x y t =
        exteriorDerivative C (hessian g C f) p x y t -
          gradientWedge g f (hessian g C f) p x y t

end Geo0701.CottonHessian.Specs
