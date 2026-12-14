import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.PseudoMetricData

/-! The common pseudo-Riemannian interfaces for the conformal curvature results. -/

namespace Geo0701.PseudoMetricData

abbrev PseudoMetric := @Specs.PseudoMetric
abbrev ofRiemannian := @Specs.ofRiemannian
abbrev IsMetricCompatible := @Specs.IsMetricCompatible
abbrev IsLeviCivita := @Specs.IsLeviCivita
noncomputable abbrev curvatureTensor := @Specs.curvatureTensor
noncomputable abbrev curvatureForm := @Specs.curvatureForm
noncomputable abbrev metricTrace := @Specs.metricTrace
noncomputable abbrev ricci := @Specs.ricci
noncomputable abbrev scalarCurvature := @Specs.scalarCurvature
noncomputable abbrev gaussianCurvature := @Specs.gaussianCurvature
noncomputable abbrev schouten := @Specs.schouten
noncomputable abbrev weyl := @Specs.weyl
noncomputable abbrev conformalForm := @Specs.conformalForm
noncomputable abbrev differential := @Specs.differential
noncomputable abbrev sharp := @Specs.sharp
noncomputable abbrev gradient := @Specs.gradient
noncomputable abbrev gradientSquare := @Specs.gradientSquare
noncomputable abbrev hessian := @Specs.hessian
noncomputable abbrev laplacian := @Specs.laplacian
noncomputable abbrev conformalCorrection := @Specs.conformalCorrection

open SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.ConnectionData P202.MetricData

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M}

@[simp] theorem ofRiemannian_isLeviCivita (g : RiemannianMetric S)
    (C : Connection (tangentBundle S)) :
    IsLeviCivita (ofRiemannian g) C ↔ P202.LeviCivitaData.IsLeviCivita g C :=
  Iff.rfl

@[simp] theorem curvatureForm_apply (g : PseudoMetric S) (C : Connection (tangentBundle S))
    (p : M) (x y z t : TangentSpace S p) :
    curvatureForm g C p ![x, y, z, t] = g.form p ((curvatureTensor C).val p x y t) z :=
  rfl

theorem differential_apply_field (f : GlobalSmooth S) (X : Field S) (p : M) :
    differential f p (X.val p) = (act S X f).val p :=
  P202.Geometry.ConnectionForms.scalarDerivative_global f X p

@[simp] theorem gradient_pairing (g : PseudoMetric S) (f : GlobalSmooth S)
    (p : M) (x : TangentSpace S p) :
    g.form p (gradient g f p) x = differential f p x := by
  let : FiniteDimensional ℝ (TangentSpace S p) := (SmoothManifolds.tangent_dimension S p).1
  exact LinearMap.BilinForm.apply_toDual_symm_apply
    (V := TangentSpace S p) (B := g.form p) (hB := g.nondegenerate p) (differential f p) x

@[simp] theorem hessian_apply (g : PseudoMetric S) (C : Connection (tangentBundle S))
    (f : GlobalSmooth S) (p : M) (x y : TangentSpace S p) :
    hessian g C f p x y = g.form p (pointDerivative C (gradient g f) p x) y :=
  rfl

theorem conformalCorrection_apply (g : PseudoMetric S) (C : Connection (tangentBundle S))
    (f : GlobalSmooth S) (p : M) (x y : TangentSpace S p) :
    conformalCorrection g C f p x y =
      hessian g C f p x y - differential f p x * differential f p y +
        (gradientSquare g f p / 2) * g.form p x y :=
  rfl

end Geo0701.PseudoMetricData
