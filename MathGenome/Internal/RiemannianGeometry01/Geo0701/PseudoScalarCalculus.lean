import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.PseudoScalarCalculus
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.PseudoDuality
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.ConnectionForms
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.TorsionAndMetric
import Mathlib.Tactic.Ring

import MathGenome.Internal.RiemannianGeometry01.Geo0701.PseudoDuality
/-! Scalar calculus for C02.13, conditional on smooth metric duality. -/

namespace Geo0701.PseudoScalarCalculus

open SmoothManifolds.AtlasData SmoothManifolds.MapData SmoothManifolds.TangentData
  SmoothManifolds.SectionExtensionData
open P202.ConnectionData
open P202.Geometry
open Geo0701.PseudoMetricData.Specs

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}

local instance tangentFiniteDimensional (p : M) : FiniteDimensional ℝ (TangentSpace S p) :=
  (SmoothManifolds.tangent_dimension S p).1

local instance tangentFree (p : M) : Module.Free ℝ (TangentSpace S p) :=
  @Module.Free.of_divisionRing ℝ (TangentSpace S p) _ _ _

private theorem differential_smooth (f : GlobalSmooth S) :
    SmoothSection (cotangentBundle S) (differential f) := by
  classical
  let hf := (SmoothManifolds.mem_globalSmoothAlgebra_iff S f.val).mp f.property
  have he : differential f = SmoothManifolds.CovectorData.dFunction S f.val hf := by
    funext p
    unfold differential scalarDerivative scalarGerm
    rw [dite_eq_left (hf p)]
    rfl
  rw [he]
  exact SmoothManifolds.Covectors.differential_smooth S (P202.VolumeData.cotangentBundle S)
    f.val hf

theorem gradient_smooth_conditional
    (raiseSmooth : PseudoDuality.Specs.sharp_section_smoothType.{u}) :
    Specs.gradient_smoothType.{u} := by
  intro n M _ S g f
  let df : Section (cotangentBundle S) := ⟨differential f, differential_smooth f⟩
  exact raiseSmooth g df

private theorem flat_gradient (g : PseudoMetric S) (f : GlobalSmooth S) (p : M) :
    g.form p (gradient g f p) = differential f p := by
  let e : TangentSpace S p ≃ₗ[ℝ] Module.Dual ℝ (TangentSpace S p) :=
    LinearMap.BilinForm.toDual (K := ℝ) (V := TangentSpace S p) (g.form p) (g.nondegenerate p)
  change e (e.symm (differential f p)) = _
  exact e.apply_symm_apply _

theorem gradient_action_conditional : Specs.gradient_actionType.{u} := by
  intro n M _ S g f X p
  rw [flat_gradient]
  exact ConnectionForms.scalarDerivative_global f X p

private theorem hessian_covariant_apply (g : PseudoMetric S)
    (C : Connection (tangentBundle S)) (f : GlobalSmooth S)
    (G : Field S) (hG : G.val = gradient g f) (X Y : Field S) (p : M) :
    hessian g C f p (X.val p) (Y.val p) = g.form p ((C.cov X G).val p) (Y.val p) := by
  change g.form p (pointDerivative C (gradient g f) p (X.val p)) (Y.val p) = _
  rw [← hG, ConnectionForms.pointDerivative_global (tangentBundle S) C]

theorem hessian_derivation_conditional
    (raiseSmooth : PseudoDuality.Specs.sharp_section_smoothType.{u}) :
    Specs.hessian_derivationType.{u} := by
  intro n M _ S g C hC f X Y p
  let G : Field S := ⟨gradient g f, gradient_smooth_conditional raiseSmooth g f⟩
  have hG : G.val = gradient g f := rfl
  have he : (fun q => g.form q (G.val q) (Y.val q)) = (act S Y f).val :=
    funext (fun q => gradient_action_conditional g f Y q)
  have h := hC.2 X G Y p
  rw [he, ConnectionForms.scalarDerivative_global] at h
  rw [← hessian_covariant_apply g C f G hG X Y p] at h
  have hflat : g.form p (G.val p) ((C.cov X Y).val p) = (act S (C.cov X Y) f).val p :=
    gradient_action_conditional g f (C.cov X Y) p
  rw [hflat] at h
  exact (eq_sub_iff_add_eq).mpr h.symm

theorem hessian_symmetric_conditional
    (raiseSmooth : PseudoDuality.Specs.sharp_section_smoothType.{u}) :
    Specs.hessian_symmetricType.{u} := by
  intro n M _ S g C hC f p
  constructor
  intro v w
  obtain ⟨X, rfl⟩ := ConnectionForms.section_evaluation_surjective (tangentBundle S) p v
  obtain ⟨Y, rfl⟩ := ConnectionForms.section_evaluation_surjective (tangentBundle S) p w
  have hH := hessian_derivation_conditional raiseSmooth g C hC f
  rw [hH X Y, hH Y X]
  have ht := congrArg (fun Z : Field S => Z.val p) (hC.1 X Y)
  change (C.cov X Y).val p + (-1 : ℝ) • (C.cov Y X).val p +
    (-1 : ℝ) • (P202.TorsionMetricData.bracket X Y).val p = 0 at ht
  have hd := congrArg (scalarDerivative S f.val p) ht
  simp only [map_add, map_smul, map_zero, smul_eq_mul] at hd
  rw [TorsionAndMetric.bracket_act, ConnectionForms.scalarDerivative_global,
    ConnectionForms.scalarDerivative_global] at hd
  linarith

theorem hessian_smooth_conditional
    (raiseSmooth : PseudoDuality.Specs.sharp_section_smoothType.{u})
    (pairSmooth : PseudoDuality.Specs.pairing_smoothType.{u}) :
    Specs.hessian_smoothType.{u} := by
  intro n M _ S g C f X Y
  let G : Field S := ⟨gradient g f, gradient_smooth_conditional raiseSmooth g f⟩
  have he := funext (hessian_covariant_apply g C f G rfl X Y)
  rw [he]
  exact pairSmooth g (C.cov X G) Y

theorem laplacian_eq_divergence_conditional
    (raiseSmooth : PseudoDuality.Specs.sharp_section_smoothType.{u}) :
    Specs.laplacian_eq_divergenceType.{u} := by
  intro n M _ S g C f
  refine ⟨⟨gradient g f, gradient_smooth_conditional raiseSmooth g f⟩, rfl, fun p => ?_⟩
  let e : TangentSpace S p ≃ₗ[ℝ] Module.Dual ℝ (TangentSpace S p) :=
    LinearMap.BilinForm.toDual (K := ℝ) (V := TangentSpace S p) (g.form p) (g.nondegenerate p)
  let D := pointDerivative C (gradient g f) p
  change LinearMap.trace ℝ (TangentSpace S p) (e.symm.toLinearMap.comp (e.toLinearMap.comp D)) =
    LinearMap.trace ℝ (TangentSpace S p) D
  congr 1
  exact LinearMap.ext fun v => e.symm_apply_apply (D v)

theorem gradientSquare_smooth_conditional
    (raiseSmooth : PseudoDuality.Specs.sharp_section_smoothType.{u})
    (pairSmooth : PseudoDuality.Specs.pairing_smoothType.{u}) :
    Specs.gradientSquare_smoothType.{u} := by
  intro n M _ S g f
  let G : Field S := ⟨gradient g f, gradient_smooth_conditional raiseSmooth g f⟩
  exact pairSmooth g G G

theorem gradientSquare_derivative_conditional
    (raiseSmooth : PseudoDuality.Specs.sharp_section_smoothType.{u}) :
    Specs.gradientSquare_derivativeType.{u} := by
  intro n M _ S g C hC f p v
  let G : Field S := ⟨gradient g f, gradient_smooth_conditional raiseSmooth g f⟩
  obtain ⟨X, rfl⟩ := ConnectionForms.section_evaluation_surjective (tangentBundle S) p v
  have h := hC.2 X G G p
  rw [g.symmetric p (G.val p) ((C.cov X G).val p)] at h
  rw [hessian_covariant_apply g C f G rfl X G p]
  change scalarDerivative S (fun q => g.form q (G.val q) (G.val q)) p (X.val p) = _
  rw [h, two_mul]

theorem metricTrace_differentialSquare_conditional : Specs.metricTrace_differentialSquareType.{u} := by
  intro n M _ S g f p
  let e : TangentSpace S p ≃ₗ[ℝ] Module.Dual ℝ (TangentSpace S p) :=
    LinearMap.BilinForm.toDual (K := ℝ) (V := TangentSpace S p) (g.form p) (g.nondegenerate p)
  let df := differential f p
  change LinearMap.trace ℝ (TangentSpace S p) (e.symm.toLinearMap.comp (df.smulRight df)) = _
  have he : e.symm.toLinearMap.comp (df.smulRight df) = df.smulRight (e.symm df) := by
    ext v
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.smulRight_apply, map_smul]
  rw [he, LinearMap.trace_smulRight (R := ℝ) (M := TangentSpace S p) df (e.symm df)]
  change df (gradient g f p) = g.form p (gradient g f p) (gradient g f p)
  rw [flat_gradient]

private theorem conformalCorrection_apply (g : PseudoMetric S)
    (C : Connection (tangentBundle S)) (f : GlobalSmooth S) (p : M)
    (v w : TangentSpace S p) :
    conformalCorrection g C f p v w =
      hessian g C f p v w - differential f p v * differential f p w +
        (gradientSquare g f p / 2) * g.form p v w := rfl

theorem conformalCorrection_symmetric_conditional
    (raiseSmooth : PseudoDuality.Specs.sharp_section_smoothType.{u}) :
    Specs.conformalCorrection_symmetricType.{u} := by
  intro n M _ S g C hC f p
  constructor
  intro v w
  rw [conformalCorrection_apply, conformalCorrection_apply,
    (hessian_symmetric_conditional raiseSmooth g C hC f p).eq v w,
    g.symmetric p v w, mul_comm (differential f p v) (differential f p w)]

theorem conformalCorrection_smooth_conditional
    (raiseSmooth : PseudoDuality.Specs.sharp_section_smoothType.{u})
    (pairSmooth : PseudoDuality.Specs.pairing_smoothType.{u}) :
    Specs.conformalCorrection_smoothType.{u} := by
  intro n M _ S g C f X Y
  have hs : (fun _ : M => (2 : ℝ)⁻¹) ∈ globalSmoothAlgebra S :=
    (globalSmoothAlgebra S).algebraMap_mem _
  have hm := (globalSmoothAlgebra S).mul_mem
    (gradientSquare_smooth_conditional raiseSmooth pairSmooth g f) hs
  have hd : ∀ Z : Field S, (fun p => differential f p (Z.val p)) ∈ globalSmoothAlgebra S := by
    intro Z
    have he : (fun p => differential f p (Z.val p)) = (act S Z f).val :=
      funext (ConnectionForms.scalarDerivative_global f Z)
    rw [he]
    exact (act S Z f).property
  have h := (globalSmoothAlgebra S).add_mem
    ((globalSmoothAlgebra S).sub_mem (hessian_smooth_conditional raiseSmooth pairSmooth g C f X Y)
      ((globalSmoothAlgebra S).mul_mem (hd X) (hd Y)))
    ((globalSmoothAlgebra S).mul_mem hm (pairSmooth g X Y))
  convert h using 1
  funext p
  exact (conformalCorrection_apply g C f p (X.val p) (Y.val p)).trans (by rw [div_eq_mul_inv]; rfl)

private theorem metricTrace_metric (g : PseudoMetric S) (p : M) :
    metricTrace g p (g.form p) = (n : ℝ) := by
  let e : TangentSpace S p ≃ₗ[ℝ] Module.Dual ℝ (TangentSpace S p) :=
    LinearMap.BilinForm.toDual (K := ℝ) (V := TangentSpace S p) (g.form p) (g.nondegenerate p)
  change LinearMap.trace ℝ (TangentSpace S p) (e.symm.toLinearMap.comp e.toLinearMap) = _
  rw [e.symm_comp, LinearMap.trace_id ℝ (TangentSpace S p)]
  exact congrArg (fun k : ℕ => (k : ℝ)) (SmoothManifolds.tangent_dimension S p).2

theorem metricTrace_conformalCorrection_conditional :
    Specs.metricTrace_conformalCorrectionType.{u} := by
  intro n M _ S g C f p
  change metricTrace g p (hessian g C f p - (differential f p).smulRight (differential f p) +
    (gradientSquare g f p / 2) • g.form p) = _
  rw [map_add (metricTrace g p), map_sub (metricTrace g p), map_smul (metricTrace g p),
    metricTrace_differentialSquare_conditional, metricTrace_metric]
  change laplacian g C f p - gradientSquare g f p + (gradientSquare g f p / 2) * (n : ℝ) = _
  ring

end Geo0701.PseudoScalarCalculus

universe v8_closure_28c1afbbf49de409_u0
theorem _root_.«Geo0701».«PseudoScalarCalculus».«conformalCorrection_smooth» : _root_.«Geo0701».«PseudoScalarCalculus».«Specs».«conformalCorrection_smoothType».{v8_closure_28c1afbbf49de409_u0} :=
  @_root_.«Geo0701».«PseudoScalarCalculus».«conformalCorrection_smooth_conditional».{v8_closure_28c1afbbf49de409_u0} (@_root_.«Geo0701».«PseudoDuality».«sharp_section_smooth».{v8_closure_28c1afbbf49de409_u0}) (@_root_.«Geo0701».«PseudoDuality».«pairing_smooth».{v8_closure_28c1afbbf49de409_u0})
theorem _root_.«Geo0701».«PseudoScalarCalculus».«conformalCorrection_symmetric» : _root_.«Geo0701».«PseudoScalarCalculus».«Specs».«conformalCorrection_symmetricType».{v8_closure_28c1afbbf49de409_u0} :=
  @_root_.«Geo0701».«PseudoScalarCalculus».«conformalCorrection_symmetric_conditional».{v8_closure_28c1afbbf49de409_u0} (@_root_.«Geo0701».«PseudoDuality».«sharp_section_smooth».{v8_closure_28c1afbbf49de409_u0})
theorem _root_.«Geo0701».«PseudoScalarCalculus».«gradientSquare_derivative» : _root_.«Geo0701».«PseudoScalarCalculus».«Specs».«gradientSquare_derivativeType».{v8_closure_28c1afbbf49de409_u0} :=
  @_root_.«Geo0701».«PseudoScalarCalculus».«gradientSquare_derivative_conditional».{v8_closure_28c1afbbf49de409_u0} (@_root_.«Geo0701».«PseudoDuality».«sharp_section_smooth».{v8_closure_28c1afbbf49de409_u0})
theorem _root_.«Geo0701».«PseudoScalarCalculus».«gradientSquare_smooth» : _root_.«Geo0701».«PseudoScalarCalculus».«Specs».«gradientSquare_smoothType».{v8_closure_28c1afbbf49de409_u0} :=
  @_root_.«Geo0701».«PseudoScalarCalculus».«gradientSquare_smooth_conditional».{v8_closure_28c1afbbf49de409_u0} (@_root_.«Geo0701».«PseudoDuality».«sharp_section_smooth».{v8_closure_28c1afbbf49de409_u0}) (@_root_.«Geo0701».«PseudoDuality».«pairing_smooth».{v8_closure_28c1afbbf49de409_u0})
theorem _root_.«Geo0701».«PseudoScalarCalculus».«gradient_action» : _root_.«Geo0701».«PseudoScalarCalculus».«Specs».«gradient_actionType».{v8_closure_28c1afbbf49de409_u0} :=
  @_root_.«Geo0701».«PseudoScalarCalculus».«gradient_action_conditional».{v8_closure_28c1afbbf49de409_u0}
theorem _root_.«Geo0701».«PseudoScalarCalculus».«gradient_smooth» : _root_.«Geo0701».«PseudoScalarCalculus».«Specs».«gradient_smoothType».{v8_closure_28c1afbbf49de409_u0} :=
  @_root_.«Geo0701».«PseudoScalarCalculus».«gradient_smooth_conditional».{v8_closure_28c1afbbf49de409_u0} (@_root_.«Geo0701».«PseudoDuality».«sharp_section_smooth».{v8_closure_28c1afbbf49de409_u0})
theorem _root_.«Geo0701».«PseudoScalarCalculus».«hessian_derivation» : _root_.«Geo0701».«PseudoScalarCalculus».«Specs».«hessian_derivationType».{v8_closure_28c1afbbf49de409_u0} :=
  @_root_.«Geo0701».«PseudoScalarCalculus».«hessian_derivation_conditional».{v8_closure_28c1afbbf49de409_u0} (@_root_.«Geo0701».«PseudoDuality».«sharp_section_smooth».{v8_closure_28c1afbbf49de409_u0})
theorem _root_.«Geo0701».«PseudoScalarCalculus».«hessian_smooth» : _root_.«Geo0701».«PseudoScalarCalculus».«Specs».«hessian_smoothType».{v8_closure_28c1afbbf49de409_u0} :=
  @_root_.«Geo0701».«PseudoScalarCalculus».«hessian_smooth_conditional».{v8_closure_28c1afbbf49de409_u0} (@_root_.«Geo0701».«PseudoDuality».«sharp_section_smooth».{v8_closure_28c1afbbf49de409_u0}) (@_root_.«Geo0701».«PseudoDuality».«pairing_smooth».{v8_closure_28c1afbbf49de409_u0})
theorem _root_.«Geo0701».«PseudoScalarCalculus».«hessian_symmetric» : _root_.«Geo0701».«PseudoScalarCalculus».«Specs».«hessian_symmetricType».{v8_closure_28c1afbbf49de409_u0} :=
  @_root_.«Geo0701».«PseudoScalarCalculus».«hessian_symmetric_conditional».{v8_closure_28c1afbbf49de409_u0} (@_root_.«Geo0701».«PseudoDuality».«sharp_section_smooth».{v8_closure_28c1afbbf49de409_u0})
theorem _root_.«Geo0701».«PseudoScalarCalculus».«laplacian_eq_divergence» : _root_.«Geo0701».«PseudoScalarCalculus».«Specs».«laplacian_eq_divergenceType».{v8_closure_28c1afbbf49de409_u0} :=
  @_root_.«Geo0701».«PseudoScalarCalculus».«laplacian_eq_divergence_conditional».{v8_closure_28c1afbbf49de409_u0} (@_root_.«Geo0701».«PseudoDuality».«sharp_section_smooth».{v8_closure_28c1afbbf49de409_u0})
theorem _root_.«Geo0701».«PseudoScalarCalculus».«metricTrace_conformalCorrection» : _root_.«Geo0701».«PseudoScalarCalculus».«Specs».«metricTrace_conformalCorrectionType».{v8_closure_28c1afbbf49de409_u0} :=
  @_root_.«Geo0701».«PseudoScalarCalculus».«metricTrace_conformalCorrection_conditional».{v8_closure_28c1afbbf49de409_u0}
theorem _root_.«Geo0701».«PseudoScalarCalculus».«metricTrace_differentialSquare» : _root_.«Geo0701».«PseudoScalarCalculus».«Specs».«metricTrace_differentialSquareType».{v8_closure_28c1afbbf49de409_u0} :=
  @_root_.«Geo0701».«PseudoScalarCalculus».«metricTrace_differentialSquare_conditional».{v8_closure_28c1afbbf49de409_u0}
