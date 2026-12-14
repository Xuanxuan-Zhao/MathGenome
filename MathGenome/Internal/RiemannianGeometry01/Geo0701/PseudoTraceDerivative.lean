import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.PseudoTraceDerivative
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.PseudoDuality
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.RicciScalarBianchi

import MathGenome.Internal.RiemannianGeometry01.Geo0701.PseudoCovariantForms
import MathGenome.Internal.RiemannianGeometry01.Geo0701.PseudoDuality
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Geo0701.PseudoTraceDerivative

open SmoothManifolds.AtlasData SmoothManifolds.TangentData SmoothManifolds.SectionExtensionData
open P202.ConnectionData
open P202.Geometry
open P202.Geometry.CurvatureAlgebra (fieldLift fieldLift_value)
open Geo0701.PseudoMetricData.Specs
  (PseudoMetric IsLeviCivita sharp metricTrace ricci scalarCurvature curvatureForm curvatureTensor)
open Geo0701.PseudoCovariantForms.Specs
  (FormFamily IsSmooth derivative eval fieldDerivative derivative_applyType derivative_tensorType)
open Geo0701.PseudoDuality.Specs (sharp_section_smoothType pairing_smoothType)
open LinearMap (BilinForm)

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M}

private noncomputable def raise (g : PseudoMetric S) (p : M)
    (B : BilinForm ℝ (TangentSpace S p)) : TangentSpace S p →ₗ[ℝ] TangentSpace S p :=
  (sharp g p).toLinearMap.comp B

private theorem raise_pairing (g : PseudoMetric S) (p : M)
    (B : BilinForm ℝ (TangentSpace S p)) (y z : TangentSpace S p) :
    g.form p (raise g p B y) z = B y z := by
  let : FiniteDimensional ℝ (TangentSpace S p) := (SmoothManifolds.tangent_dimension S p).1
  exact LinearMap.BilinForm.apply_toDual_symm_apply (hB := g.nondegenerate p) (B y) z

private theorem raise_smooth (hsharp : sharp_section_smoothType.{u})
    (g : PseudoMetric S) (B : FormFamily S) (hB : IsSmooth B) (Y : Field S) :
    SmoothSection (tangentBundle S) (fun p => raise g p (B p) (Y.val p)) := by
  have hDual : SmoothSection (cotangentBundle S) (fun p => B p (Y.val p)) := by
    apply InducedConnections.dual_smooth_of_evaluations (tangentBundle S) (cotangentDual S)
    intro Z p
    exact (SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mp
      ((SmoothManifolds.mem_globalSmoothAlgebra_iff S _).mp (hB Y Z) p)
  exact hsharp g ⟨_, hDual⟩

theorem trace_smooth_conditional (hsharp : sharp_section_smoothType.{u}) :
    Specs.trace_smoothType.{u} := by
  intro n M _ S g B hB
  exact P202.Geometry.RicciScalarBianchi.trace_smooth
    (fun p => raise g p (B p)) (raise_smooth hsharp g B hB)

private theorem derivative_on_fields (hApply : derivative_applyType.{u})
    (C : Connection (tangentBundle S)) (B : FormFamily S) (hB : IsSmooth B)
    (X Y Z : Field S) (p : M) :
    derivative C B p (X.val p) (Y.val p) (Z.val p) =
      scalarDerivative S (fun q => B q (Y.val q) (Z.val q)) p (X.val p) -
        B p ((C.cov X Y).val p) (Z.val p) - B p (Y.val p) ((C.cov X Z).val p) := by
  rw [hApply C B hB X Y Z p, fieldDerivative]
  change (act S X (eval B hB Y Z)).val p - _ - _ = _
  rw [← ConnectionForms.scalarDerivative_global (eval B hB Y Z) X p]
  rfl

theorem trace_derivative_conditional (hsharp : sharp_section_smoothType.{u})
    (hApply : derivative_applyType.{u}) (hTensor : derivative_tensorType.{u}) :
    Specs.trace_derivativeType.{u} := by
  intro n M _ S g C hC B hB p x
  obtain ⟨T, hT, _⟩ := hTensor C B hB
  let X := fieldLift (S := S) p x
  have hX : X.val p = x := fieldLift_value p x
  let A := fun q => raise g q (B q)
  let K := fun q => raise g q (T.val q (X.val q))
  have hA := raise_smooth hsharp g B hB
  -- Metric compatibility identifies the raised slice with the endomorphism derivative.
  have hK (Y : Field S) (q : M) : K q (Y.val q) =
      (C.cov X ⟨fun r => A r (Y.val r), hA Y⟩).val q - A q ((C.cov X Y).val q) := by
    let AY : Field S := ⟨fun r => A r (Y.val r), hA Y⟩
    change raise g q (T.val q (X.val q)) (Y.val q) =
      (C.cov X AY).val q - raise g q (B q) ((C.cov X Y).val q)
    let : FiniteDimensional ℝ (TangentSpace S q) := (SmoothManifolds.tangent_dimension S q).1
    apply ((g.form q).toDual (g.nondegenerate q)).injective
    apply LinearMap.ext
    intro z
    let Z := fieldLift (S := S) q z
    have hZ : Z.val q = z := fieldLift_value q z
    rw [← hZ]
    change g.form q (raise g q (T.val q (X.val q)) (Y.val q)) (Z.val q) =
      g.form q ((C.cov X AY).val q - raise g q (B q) ((C.cov X Y).val q)) (Z.val q)
    rw [raise_pairing, LeviCivita.tangent_sub_as_add]
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      raise_pairing, hT]
    have he : (fun r => g.form r (AY.val r) (Z.val r)) =
        (fun r => B r (Y.val r) (Z.val r)) :=
      funext fun r => raise_pairing g r (B r) (Y.val r) (Z.val r)
    have hm := hC.2 X AY Z q
    rw [he] at hm
    change _ = _ + g.form q (raise g q (B q) (Y.val q)) ((C.cov X Z).val q) at hm
    rw [raise_pairing] at hm
    rw [derivative_on_fields hApply C B hB, hm]
    ring
  refine ⟨T.val p x, hT p x, ?_⟩
  rw [← hX]
  exact P202.Geometry.RicciScalarBianchi.trace_derivative C X A hA K hK p

theorem metric_trace_derivative_conditional (hsharp : sharp_section_smoothType.{u})
    (hPairing : pairing_smoothType.{u}) (hApply : derivative_applyType.{u})
    (hTensor : derivative_tensorType.{u}) : Specs.metric_trace_derivativeType.{u} := by
  intro n M _ S g C hC
  have hg : IsSmooth g.form := hPairing g
  refine ⟨trace_smooth_conditional hsharp g g.form hg, ?_⟩
  intro p x
  have hZero (y z : TangentSpace S p) : derivative C g.form p x y z = 0 := by
    let X := fieldLift (S := S) p x
    let Y := fieldLift (S := S) p y
    let Z := fieldLift (S := S) p z
    have he := derivative_on_fields hApply C g.form hg X Y Z p
    rw [hC.2 X Y Z p] at he
    have hs : derivative C g.form p (X.val p) (Y.val p) (Z.val p) = 0 := by
      rw [he]
      ring
    simpa only [X, Y, Z, fieldLift_value] using hs
  obtain ⟨D, hD, hTrace⟩ := trace_derivative_conditional hsharp hApply hTensor g C hC g.form hg p x
  have hDzero : D = 0 := by
    apply LinearMap.ext
    intro y
    apply LinearMap.ext
    intro z
    exact (hD y z).trans (hZero y z)
  exact ⟨hZero, by rw [hTrace, hDzero, map_zero]⟩

/-- The first and third slots of the covariant curvature give the ordinary
trace of `w ↦ R(w,y)z` after raising the first slot. -/
private theorem ricci_eq_trace (g : PseudoMetric S) (C : Connection (tangentBundle S))
    (p : M) (y z : TangentSpace S p) :
    ricci g C p y z = P202.RicciData.ricci (curvatureTensor C) p y z := by
  let T := curvatureTensor C
  let R : TangentSpace S p →ₗ[ℝ] TangentSpace S p :=
    P202.Geometry.RicciScalarBianchi.curvatureEndomorphism (T.val p) y z
  let B := MetricTensorAlgebra.Specs.contractionSlices MetricTensorAlgebra.Specs.ricciSlots
    (curvatureForm g C p) ![y, z]
  change LinearMap.trace ℝ (TangentSpace S p) (raise g p B) =
    LinearMap.trace ℝ (TangentSpace S p) R
  congr 1
  apply LinearMap.ext
  intro w
  let : FiniteDimensional ℝ (TangentSpace S p) := (SmoothManifolds.tangent_dimension S p).1
  apply ((g.form p).toDual (g.nondegenerate p)).injective
  apply LinearMap.ext
  intro v
  change g.form p (raise g p B w) v = g.form p (R w) v
  rw [raise_pairing]
  rfl

theorem ricci_smooth_conditional : Specs.ricci_smoothType.{u} := by
  intro n M _ S g C Y Z
  have h : (fun p => ricci g C p (Y.val p) (Z.val p)) =
      (fun p => P202.RicciData.ricci (curvatureTensor C) p (Y.val p) (Z.val p)) :=
    funext fun p => ricci_eq_trace g C p (Y.val p) (Z.val p)
  rw [h]
  exact P202.Geometry.RicciScalarBianchi.ricci_smooth (curvatureTensor C) Y Z

theorem scalar_smooth_conditional (hsharp : sharp_section_smoothType.{u}) :
    Specs.scalar_smoothType.{u} := by
  intro n M _ S g C
  exact trace_smooth_conditional hsharp g (ricci g C) (ricci_smooth_conditional g C)

theorem scalar_derivative_conditional (hsharp : sharp_section_smoothType.{u})
    (hApply : derivative_applyType.{u}) (hTensor : derivative_tensorType.{u}) :
    Specs.scalar_derivativeType.{u} := by
  intro n M _ S g C hC p x
  exact trace_derivative_conditional hsharp hApply hTensor g C hC (ricci g C)
    (ricci_smooth_conditional g C) p x

end Geo0701.PseudoTraceDerivative

universe v8_closure_531f97c11ff127ef_u0
theorem _root_.«Geo0701».«PseudoTraceDerivative».«metric_trace_derivative» : _root_.«Geo0701».«PseudoTraceDerivative».«Specs».«metric_trace_derivativeType».{v8_closure_531f97c11ff127ef_u0} :=
  @_root_.«Geo0701».«PseudoTraceDerivative».«metric_trace_derivative_conditional».{v8_closure_531f97c11ff127ef_u0} (@_root_.«Geo0701».«PseudoDuality».«sharp_section_smooth».{v8_closure_531f97c11ff127ef_u0}) (@_root_.«Geo0701».«PseudoDuality».«pairing_smooth».{v8_closure_531f97c11ff127ef_u0}) (@_root_.«Geo0701».«PseudoCovariantForms».«derivative_apply».{v8_closure_531f97c11ff127ef_u0}) (@_root_.«Geo0701».«PseudoCovariantForms».«derivative_tensor».{v8_closure_531f97c11ff127ef_u0})
theorem _root_.«Geo0701».«PseudoTraceDerivative».«ricci_smooth» : _root_.«Geo0701».«PseudoTraceDerivative».«Specs».«ricci_smoothType».{v8_closure_531f97c11ff127ef_u0} :=
  @_root_.«Geo0701».«PseudoTraceDerivative».«ricci_smooth_conditional».{v8_closure_531f97c11ff127ef_u0}
theorem _root_.«Geo0701».«PseudoTraceDerivative».«scalar_derivative» : _root_.«Geo0701».«PseudoTraceDerivative».«Specs».«scalar_derivativeType».{v8_closure_531f97c11ff127ef_u0} :=
  @_root_.«Geo0701».«PseudoTraceDerivative».«scalar_derivative_conditional».{v8_closure_531f97c11ff127ef_u0} (@_root_.«Geo0701».«PseudoDuality».«sharp_section_smooth».{v8_closure_531f97c11ff127ef_u0}) (@_root_.«Geo0701».«PseudoCovariantForms».«derivative_apply».{v8_closure_531f97c11ff127ef_u0}) (@_root_.«Geo0701».«PseudoCovariantForms».«derivative_tensor».{v8_closure_531f97c11ff127ef_u0})
theorem _root_.«Geo0701».«PseudoTraceDerivative».«scalar_smooth» : _root_.«Geo0701».«PseudoTraceDerivative».«Specs».«scalar_smoothType».{v8_closure_531f97c11ff127ef_u0} :=
  @_root_.«Geo0701».«PseudoTraceDerivative».«scalar_smooth_conditional».{v8_closure_531f97c11ff127ef_u0} (@_root_.«Geo0701».«PseudoDuality».«sharp_section_smooth».{v8_closure_531f97c11ff127ef_u0})
theorem _root_.«Geo0701».«PseudoTraceDerivative».«trace_derivative» : _root_.«Geo0701».«PseudoTraceDerivative».«Specs».«trace_derivativeType».{v8_closure_531f97c11ff127ef_u0} :=
  @_root_.«Geo0701».«PseudoTraceDerivative».«trace_derivative_conditional».{v8_closure_531f97c11ff127ef_u0} (@_root_.«Geo0701».«PseudoDuality».«sharp_section_smooth».{v8_closure_531f97c11ff127ef_u0}) (@_root_.«Geo0701».«PseudoCovariantForms».«derivative_apply».{v8_closure_531f97c11ff127ef_u0}) (@_root_.«Geo0701».«PseudoCovariantForms».«derivative_tensor».{v8_closure_531f97c11ff127ef_u0})
theorem _root_.«Geo0701».«PseudoTraceDerivative».«trace_smooth» : _root_.«Geo0701».«PseudoTraceDerivative».«Specs».«trace_smoothType».{v8_closure_531f97c11ff127ef_u0} :=
  @_root_.«Geo0701».«PseudoTraceDerivative».«trace_smooth_conditional».{v8_closure_531f97c11ff127ef_u0} (@_root_.«Geo0701».«PseudoDuality».«sharp_section_smooth».{v8_closure_531f97c11ff127ef_u0})
