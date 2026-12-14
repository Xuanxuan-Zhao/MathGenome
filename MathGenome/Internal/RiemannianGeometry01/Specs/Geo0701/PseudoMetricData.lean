import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.MetricTensorAlgebra
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.CurvatureAlgebra
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch05.MetricSplittings
import Mathlib.Tactic.FinCases

/-! Intrinsic metric, curvature, and scalar-function data for GEO-07-01, C02.13. -/

namespace Geo0701.PseudoMetricData.Specs

open SmoothManifolds.AtlasData SmoothManifolds.TangentData SmoothManifolds.BundleData
open P202.ConnectionData P202.MetricData P202.CurvatureData
open LinearMap (BilinForm)

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M}

/-- Smoothness is measured in the canonical tangent trivializations used by P202. -/
structure PseudoMetric (S : SmoothManifold n .euclidean M) where
  form : (p : M) → BilinForm ℝ (TangentSpace S p)
  symmetric : ∀ p x y, form p x y = form p y x
  nondegenerate : ∀ p, (form p).Nondegenerate
  smooth : ∀ (i : SmoothManifolds.BundleOperationsData.TangentIndex S) (j k : Fin n),
    SmoothOnBase S
      (fun p => form p (((tangentBundle S).trivialization i).symm p (Pi.single j 1))
        (((tangentBundle S).trivialization i).symm p (Pi.single k 1)))
      ((tangentBundle S).baseSet i)

/-- Forget positivity while preserving the entire metric pairing. -/
def ofRiemannian (g : RiemannianMetric S) : PseudoMetric S where
  form := g.form
  symmetric := g.symmetric
  nondegenerate := SmoothManifolds.MetricSplittings.metric_nondegenerate (tangentBundle S) g
  smooth := g.smooth

/-- The left-hand side uses the intrinsic scalar derivative, which evaluates
the P202 action of a vector field on a smooth function. -/
def IsMetricCompatible (g : PseudoMetric S) (C : Connection (tangentBundle S)) : Prop :=
  ∀ (X Y Z : Field S) (p : M),
    scalarDerivative S (fun q => g.form q (Y.val q) (Z.val q)) p (X.val p) =
      g.form p ((C.cov X Y).val p) (Z.val p) +
        g.form p (Y.val p) ((C.cov X Z).val p)

/-- Torsion uses the intrinsic bracket of P202. -/
def IsLeviCivita (g : PseudoMetric S) (C : Connection (tangentBundle S)) : Prop :=
  P202.LeviCivitaData.IsTorsionFree C ∧ IsMetricCompatible g C

noncomputable def curvatureTensor (C : Connection (tangentBundle S)) : CurvatureTensor S :=
  P202.Geometry.CurvatureAlgebra.curvatureTensor C

open Geo0701.MetricTensorAlgebra.Specs (CovariantFour)

/-- The covariant curvature uses the order `g(R(X,Y)T,Z)` of C02.13. -/
noncomputable def curvatureForm (g : PseudoMetric S) (C : Connection (tangentBundle S))
    (p : M) : CovariantFour (TangentSpace S p) :=
  MultilinearMap.mk'
    (fun v => g.form p ((curvatureTensor C).val p (v 0) (v 1) (v 3)) (v 2))
    (by
      intro v i x y
      fin_cases i <;> simp [Function.update, LinearMap.add_apply, map_add])
    (by
      intro v i a x
      fin_cases i <;> simp [Function.update, LinearMap.smul_apply, map_smul])

local instance tangentFiniteDimensional (p : M) : FiniteDimensional ℝ (TangentSpace S p) :=
  (SmoothManifolds.tangent_dimension S p).1

/-- Metric trace on one tangent fiber. -/
noncomputable def metricTrace (g : PseudoMetric S) (p : M) :
    BilinForm ℝ (TangentSpace S p) →ₗ[ℝ] ℝ :=
  @MetricTensorAlgebra.Specs.metricTrace (TangentSpace S p) _ _ _ (g.form p) (g.nondegenerate p)

noncomputable def ricci (g : PseudoMetric S) (C : Connection (tangentBundle S))
    (p : M) : BilinForm ℝ (TangentSpace S p) :=
  MetricTensorAlgebra.Specs.ricci (g.form p) (g.nondegenerate p) (curvatureForm g C p)

noncomputable def scalarCurvature (g : PseudoMetric S) (C : Connection (tangentBundle S))
    (p : M) : ℝ :=
  MetricTensorAlgebra.Specs.scalarCurvature (g.form p) (g.nondegenerate p) (curvatureForm g C p)

/-- The ordered basis specifies a whole tangent plane in dimension two. -/
noncomputable def gaussianCurvature (g : PseudoMetric S) (C : Connection (tangentBundle S))
    (p : M) (b : Module.Basis (Fin 2) ℝ (TangentSpace S p)) : ℝ :=
  MetricTensorAlgebra.Specs.gaussianCurvature (g.form p) (curvatureForm g C p) b

noncomputable def schouten (g : PseudoMetric S) (C : Connection (tangentBundle S))
    (hn : 3 ≤ n) (p : M) : BilinForm ℝ (TangentSpace S p) :=
  MetricTensorAlgebra.Specs.schouten (g.form p) (g.nondegenerate p)
    ((SmoothManifolds.tangent_dimension S p).2.symm ▸ hn) (curvatureForm g C p)

noncomputable def weyl (g : PseudoMetric S) (C : Connection (tangentBundle S))
    (hn : 3 ≤ n) (p : M) : CovariantFour (TangentSpace S p) :=
  MetricTensorAlgebra.Specs.weyl (g.form p) (g.nondegenerate p)
    ((SmoothManifolds.tangent_dimension S p).2.symm ▸ hn) (curvatureForm g C p)

/-- The pointwise conformal metric pairing. Its smooth metric realization is
constructed by the conformal metric result. -/
noncomputable def conformalForm (g : PseudoMetric S) (f : GlobalSmooth S) (p : M) :
    BilinForm ℝ (TangentSpace S p) :=
  Real.exp (2 * f.val p) • g.form p

noncomputable def differential (f : GlobalSmooth S) (p : M) : Module.Dual ℝ (TangentSpace S p) :=
  scalarDerivative S f.val p

noncomputable def sharp (g : PseudoMetric S) (p : M) :
    Module.Dual ℝ (TangentSpace S p) ≃ₗ[ℝ] TangentSpace S p :=
  @MetricTensorAlgebra.Specs.sharp (TangentSpace S p) _ _ _ (g.form p) (g.nondegenerate p)

noncomputable def gradient (g : PseudoMetric S) (f : GlobalSmooth S) (p : M) :
    TangentSpace S p :=
  sharp g p (differential f p)

/-- The squared metric pairing can have either sign. -/
noncomputable def gradientSquare (g : PseudoMetric S) (f : GlobalSmooth S) (p : M) : ℝ :=
  g.form p (gradient g f p) (gradient g f p)

noncomputable def hessian (g : PseudoMetric S) (C : Connection (tangentBundle S))
    (f : GlobalSmooth S) (p : M) : BilinForm ℝ (TangentSpace S p) :=
  LinearMap.comp (g.form p) (pointDerivative C (gradient g f) p)

noncomputable def laplacian (g : PseudoMetric S) (C : Connection (tangentBundle S))
    (f : GlobalSmooth S) (p : M) : ℝ :=
  metricTrace g p (hessian g C f p)

/-- The conformal correction tensor. The connection is explicit throughout. -/
noncomputable def conformalCorrection (g : PseudoMetric S) (C : Connection (tangentBundle S))
    (f : GlobalSmooth S) (p : M) : BilinForm ℝ (TangentSpace S p) :=
  hessian g C f p - (differential f p).smulRight (differential f p) +
    (gradientSquare g f p / 2) • g.form p

abbrev PseudoMetricType := type_of% (@PseudoMetric)
abbrev PseudoMetricValue : PseudoMetricType := @PseudoMetric
abbrev ofRiemannianType := type_of% (@ofRiemannian)
abbrev IsMetricCompatibleType := type_of% (@IsMetricCompatible)
abbrev IsLeviCivitaType := type_of% (@IsLeviCivita)
abbrev curvatureTensorType := type_of% (@curvatureTensor)
abbrev curvatureFormType := type_of% (@curvatureForm)
abbrev metricTraceType := type_of% (@metricTrace)
abbrev ricciType := type_of% (@ricci)
abbrev scalarCurvatureType := type_of% (@scalarCurvature)
abbrev gaussianCurvatureType := type_of% (@gaussianCurvature)
abbrev schoutenType := type_of% (@schouten)
abbrev weylType := type_of% (@weyl)
abbrev conformalFormType := type_of% (@conformalForm)
abbrev differentialType := type_of% (@differential)
abbrev sharpType := type_of% (@sharp)
abbrev gradientType := type_of% (@gradient)
abbrev gradientSquareType := type_of% (@gradientSquare)
abbrev hessianType := type_of% (@hessian)
abbrev laplacianType := type_of% (@laplacian)
abbrev conformalCorrectionType := type_of% (@conformalCorrection)

/-- The inclusion agrees with the original P202 Levi–Civita predicate. -/
def ofRiemannian_isLeviCivitaType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : RiemannianMetric S) (C : Connection (tangentBundle S)),
    IsLeviCivita (ofRiemannian g) C ↔ P202.LeviCivitaData.IsLeviCivita g C

/-- The pointwise four-tensor evaluates in the required order. -/
def curvatureForm_applyType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : PseudoMetric S) (C : Connection (tangentBundle S))
    (p : M) (x y z t : TangentSpace S p),
    curvatureForm g C p ![x, y, z, t] = g.form p ((curvatureTensor C).val p x y t) z

/-- On smooth functions the scalar differential realizes the action of a field. -/
def differential_apply_fieldType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (f : GlobalSmooth S) (X : Field S) (p : M),
    differential f p (X.val p) = (act S X f).val p

/-- The gradient raises the differential using the given metric. -/
def gradient_pairingType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : PseudoMetric S) (f : GlobalSmooth S) (p : M) (x : TangentSpace S p),
    g.form p (gradient g f p) x = differential f p x

/-- The Hessian is the metric pairing of the point covariant derivative of the gradient. -/
def hessian_applyType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : PseudoMetric S) (C : Connection (tangentBundle S)) (f : GlobalSmooth S)
    (p : M) (x y : TangentSpace S p),
    hessian g C f p x y = g.form p (pointDerivative C (gradient g f) p x) y

/-- Component expansion of the conformal correction. -/
def conformalCorrection_applyType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : PseudoMetric S) (C : Connection (tangentBundle S)) (f : GlobalSmooth S)
    (p : M) (x y : TangentSpace S p),
    conformalCorrection g C f p x y =
      hessian g C f p x y - differential f p x * differential f p y +
        (gradientSquare g f p / 2) * g.form p x y

end Geo0701.PseudoMetricData.Specs
