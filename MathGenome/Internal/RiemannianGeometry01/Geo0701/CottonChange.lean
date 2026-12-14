import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.CottonChange
import MathGenome.Internal.RiemannianGeometry01.Geo0701.CottonHessian
import MathGenome.Internal.RiemannianGeometry01.Geo0701.PseudoTraceDerivative
import MathGenome.Internal.RiemannianGeometry01.Geo0701.ConformalConnection
import MathGenome.Internal.RiemannianGeometry01.Geo0701.MetricContractions
import Mathlib.Tactic.Ring

import MathGenome.Internal.RiemannianGeometry01.Geo0701.ConformalTraces
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Geo0701.CottonChange

open SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.ConnectionData
open P202.Geometry.CurvatureAlgebra (fieldLift fieldLift_value)
open P202.Geometry.LeviCivita (tangent_sub_as_add)
open Geo0701.PseudoMetricData.Specs
open Geo0701.PseudoCovariantForms.Specs (FormFamily IsSmooth derivative exteriorDerivative cotton)
open Geo0701.CottonHessian.Specs (gradientWedge)
open Geo0701.ConformalConnection.Specs (differenceTensor)
open LinearMap (BilinForm)

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}

private theorem pairing_gradient (g : PseudoMetric S) (f : GlobalSmooth S)
    (p : M) (x : TangentSpace S p) :
    g.form p x (gradient g f p) = differential f p x :=
  (g.symmetric p x _).trans (PseudoMetricData.gradient_pairing g f p x)

private theorem cov_rescale_apply (g : PseudoMetric S) (f : GlobalSmooth S)
    (C Ĉ : Connection (tangentBundle S)) (hC : IsLeviCivita g C)
    (hĈ : IsLeviCivita (ConformalMetric.Specs.rescale g f) Ĉ)
    (X Y : Field S) (p : M) :
    (Ĉ.cov X Y).val p =
      (C.cov X Y).val p + differenceTensor g f p (X.val p) (Y.val p) :=
  (sub_eq_iff_eq_add.mp (ConformalConnection.cov_sub g f C Ĉ hC hĈ X Y p)).trans
    (add_comm _ _)

private theorem derivative_rescale (g : PseudoMetric S) (f : GlobalSmooth S)
    (C Ĉ : Connection (tangentBundle S)) (hC : IsLeviCivita g C)
    (hĈ : IsLeviCivita (ConformalMetric.Specs.rescale g f) Ĉ)
    (B : FormFamily S) (p : M) (x y t : TangentSpace S p) :
    derivative Ĉ B p x y t = derivative C B p x y t -
      B p (differenceTensor g f p x y) t - B p y (differenceTensor g f p x t) := by
  dsimp only [derivative]
  simp only [cov_rescale_apply g f C Ĉ hC hĈ, fieldLift_value,
    BilinForm.add_left (B := B p), BilinForm.add_right (B := B p)]
  ring

theorem exteriorDerivative_rescale_conditional : Specs.exteriorDerivative_rescaleType.{u} := by
  intro n M _ S g f C Ĉ hC hĈ _ B _ hSym p x y t
  have hA (a b : TangentSpace S p) : differenceTensor g f p a b =
      differential f p a • b + differential f p b • a - g.form p a b • gradient g f p :=
    ConformalConnection.differenceTensor_apply g f p a b
  simp only [exteriorDerivative, derivative_rescale g f C Ĉ hC hĈ, hA,
    gradientWedge, MetricTensorAlgebra.kulkarniNomizu_apply, pairing_gradient,
    tangent_sub_as_add p, BilinForm.add_left (B := B p), BilinForm.add_right (B := B p),
    BilinForm.smul_left (B := B p), BilinForm.smul_right (B := B p),
    g.symmetric p y x, (hSym p).eq y x]
  ring

private theorem formFamily_sub_smooth (A B : FormFamily S) (hA : IsSmooth A)
    (hB : IsSmooth B) : IsSmooth (A - B) := fun Y Z => by
  exact (SmoothManifolds.globalSmoothAlgebra S).sub_mem (hA Y Z) (hB Y Z)

private theorem schouten_eq (g : PseudoMetric S) (C : Connection (tangentBundle S))
    (hn : 3 ≤ n) (p : M) :
    schouten g C hn p =
      ((n : ℝ) - 2)⁻¹ •
        (ricci g C p - (scalarCurvature g C p / (2 * ((n : ℝ) - 1))) • g.form p) := by
  unfold schouten MetricTensorAlgebra.Specs.schouten
  rw [(SmoothManifolds.tangent_dimension S p).2]
  rfl

private theorem schouten_smooth (g : PseudoMetric S) (C : Connection (tangentBundle S))
    (hn : 3 ≤ n) : IsSmooth (schouten g C hn) := by
  intro Y Z
  let A := SmoothManifolds.globalSmoothAlgebra S
  have hscale : (fun _ : M => (2 * ((n : ℝ) - 1))⁻¹) ∈ A := A.algebraMap_mem _
  have hconst : (fun _ : M => ((n : ℝ) - 2)⁻¹) ∈ A := A.algebraMap_mem _
  have h := A.mul_mem hconst (A.sub_mem (PseudoTraceDerivative.ricci_smooth g C Y Z)
    (A.mul_mem (A.mul_mem (PseudoTraceDerivative.scalar_smooth g C) hscale)
      (PseudoDuality.pairing_smooth g Y Z)))
  convert h using 1
  funext p
  rw [schouten_eq]
  simp only [LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul, Pi.mul_apply, Pi.sub_apply,
    div_eq_mul_inv]

private theorem ricci_symmetric (g : PseudoMetric S) (C : Connection (tangentBundle S))
    (hC : IsLeviCivita g C) (p : M) : (ricci g C p).IsSymm := by
  let : FiniteDimensional ℝ (TangentSpace S p) := (SmoothManifolds.tangent_dimension S p).1
  have hg : (g.form p).IsSymm := ⟨g.symmetric p⟩
  obtain ⟨b, ε, hε, hb⟩ := MetricContractions.exists_signedOrthonormalBasis (V := TangentSpace S p)
    (g.form p) (g.nondegenerate p) hg
  constructor
  intro y t
  change MetricTensorAlgebra.Specs.ricci (g.form p) (g.nondegenerate p) (curvatureForm g C p) y t =
    MetricTensorAlgebra.Specs.ricci (g.form p) (g.nondegenerate p) (curvatureForm g C p) t y
  simp only [MetricContractions.ricci_eq_sum_signed (V := TangentSpace S p) (g.form p) (g.nondegenerate p) b ε hε hb]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(PseudoCurvature.curvatureForm_algebraic g C hC p).2.2.1 (b i) y (b i) t]

theorem schouten_sub_correction_conditional : Specs.schouten_sub_correctionType.{u} := by
  intro n M _ S g f C hC hn
  refine ⟨formFamily_sub_smooth _ _ (schouten_smooth g C hn)
    (PseudoScalarCalculus.conformalCorrection_smooth g C f), ?_⟩
  intro p
  constructor
  intro y t
  simp only [Pi.sub_apply, schouten_eq, LinearMap.sub_apply, LinearMap.smul_apply,
    (ricci_symmetric g C hC p).eq y t, g.symmetric p y t,
    (PseudoScalarCalculus.conformalCorrection_symmetric g C hC f p).eq y t]

private theorem exteriorDerivative_sub (C : Connection (tangentBundle S))
    (A B : FormFamily S) (hA : IsSmooth A) (hB : IsSmooth B)
    (p : M) (x y t : TangentSpace S p) :
    exteriorDerivative C (A - B) p x y t =
      exteriorDerivative C A p x y t - exteriorDerivative C B p x y t := by
  have hneg : IsSmooth ((-1 : ℝ) • B) := fun Y Z => by
    exact (SmoothManifolds.globalSmoothAlgebra S).smul_mem (hB Y Z) (-1 : ℝ)
  have hAB : A - B = A + (-1 : ℝ) • B := by
    calc
      A - B = A + -B := sub_eq_add_neg A B
      _ = A + (-1 : ℝ) • B := congrArg (A + ·) (neg_one_smul ℝ B).symm
  rw [hAB]
  simp only [exteriorDerivative, PseudoCovariantForms.derivative_add C A _ hA hneg,
    PseudoCovariantForms.derivative_smul C B _ hB]
  ring

private theorem gradientWedge_sub (g : PseudoMetric S) (f : GlobalSmooth S)
    (A B : FormFamily S) (p : M) (x y t : TangentSpace S p) :
    gradientWedge g f (A - B) p x y t =
      gradientWedge g f A p x y t - gradientWedge g f B p x y t := by
  simp only [gradientWedge, MetricTensorAlgebra.kulkarniNomizu_apply, Pi.sub_apply, LinearMap.sub_apply]
  ring

theorem cotton_rescale_conditional
    (hSchouten : ConformalTraces.Specs.schouten_rescaleType.{u}) : Specs.cotton_rescaleType.{u} := by
  intro n M _ S g f C Ĉ hC hĈ hn p x y t
  have hP := schouten_smooth g C hn
  have hQ := PseudoScalarCalculus.conformalCorrection_smooth g C f
  have hPQ := schouten_sub_correction_conditional g f C hC hn
  have hEq : schouten (ConformalMetric.Specs.rescale g f) Ĉ hn =
      schouten g C hn - conformalCorrection g C f := funext (hSchouten g f C Ĉ hC hĈ hn)
  unfold cotton
  rw [hEq, exteriorDerivative_rescale_conditional g f C Ĉ hC hĈ hn _ hPQ.1 hPQ.2,
    exteriorDerivative_sub C _ _ hP hQ, gradientWedge_sub,
    CottonHessian.exteriorDerivative_conformalCorrection g C hC,
    CottonHessian.gradientWedge_conformalCorrection,
    CottonHessian.exteriorDerivative_hessian g C hC]
  change _ = _ - (curvatureForm g C p ![x, y, t, gradient g f p] -
    gradientWedge g f (schouten g C hn) p x y t)
  ring

end Geo0701.CottonChange

universe v8_closure_14a416db7bfd72c4_u0
theorem _root_.«Geo0701».«CottonChange».«cotton_rescale» : _root_.«Geo0701».«CottonChange».«Specs».«cotton_rescaleType».{v8_closure_14a416db7bfd72c4_u0} :=
  @_root_.«Geo0701».«CottonChange».«cotton_rescale_conditional».{v8_closure_14a416db7bfd72c4_u0} (@_root_.«Geo0701».«ConformalTraces».«schouten_rescale».{v8_closure_14a416db7bfd72c4_u0})
theorem _root_.«Geo0701».«CottonChange».«exteriorDerivative_rescale» : _root_.«Geo0701».«CottonChange».«Specs».«exteriorDerivative_rescaleType».{v8_closure_14a416db7bfd72c4_u0} :=
  @_root_.«Geo0701».«CottonChange».«exteriorDerivative_rescale_conditional».{v8_closure_14a416db7bfd72c4_u0}
theorem _root_.«Geo0701».«CottonChange».«schouten_sub_correction» : _root_.«Geo0701».«CottonChange».«Specs».«schouten_sub_correctionType».{v8_closure_14a416db7bfd72c4_u0} :=
  @_root_.«Geo0701».«CottonChange».«schouten_sub_correction_conditional».{v8_closure_14a416db7bfd72c4_u0}
