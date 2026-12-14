import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.PseudoCovariantForms
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! Descent of the covariant derivative of a smooth bilinear form. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Geo0701.PseudoCovariantForms

open SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.ConnectionData
open P202.Geometry.ConnectionForms (scalarDerivative_global)
open P202.Geometry.CurvatureAlgebra (fieldLift fieldLift_value tensorOperator_congr)
open P202.Geometry.InducedConnections (act_add_field act_smul_field act_mul_field)
open Geo0701.PseudoCovariantForms.Specs

universe u

abbrev FormFamily_conditional : Specs.FormFamilyType.{u} := @Specs.FormFamily
abbrev IsSmooth_conditional : Specs.IsSmoothType.{u} := @Specs.IsSmooth
abbrev SmoothThreeForm_conditional : Specs.SmoothThreeFormType.{u} := @Specs.SmoothThreeForm
noncomputable def fieldDerivative_conditional : Specs.fieldDerivativeType.{u} := @Specs.fieldDerivative
noncomputable def derivative_conditional : Specs.derivativeType.{u} := @Specs.derivative
noncomputable def exteriorDerivative_conditional : Specs.exteriorDerivativeType.{u} :=
  @Specs.exteriorDerivative
noncomputable def divergence_conditional : Specs.divergenceType.{u} := @Specs.divergence
noncomputable def cotton_conditional : Specs.cottonType.{u} := @Specs.cotton

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M}

section FieldRules

variable (C : Connection (tangentBundle S)) (B : FormFamily S) (hB : IsSmooth B)

private theorem eval_add_left (Y U Z : Field S) :
    eval B hB (Y + U) Z = eval B hB Y Z + eval B hB U Z := by
  apply Subtype.ext
  funext p
  exact LinearMap.congr_fun (map_add (B p) (Y.val p) (U.val p)) (Z.val p)

private theorem eval_add_right (Y Z U : Field S) :
    eval B hB Y (Z + U) = eval B hB Y Z + eval B hB Y U := by
  apply Subtype.ext
  funext p
  exact map_add (B p (Y.val p)) (Z.val p) (U.val p)

private theorem eval_smul_left (a : ℝ) (Y Z : Field S) :
    eval B hB (a • Y) Z = a • eval B hB Y Z := by
  apply Subtype.ext
  funext p
  exact LinearMap.congr_fun (map_smul (B p) a (Y.val p)) (Z.val p)

private theorem eval_smul_right (a : ℝ) (Y Z : Field S) :
    eval B hB Y (a • Z) = a • eval B hB Y Z := by
  apply Subtype.ext
  funext p
  exact map_smul (B p (Y.val p)) a (Z.val p)

private theorem eval_mul_left (f : GlobalSmooth S) (Y Z : Field S) :
    eval B hB (mulSection f Y) Z = f * eval B hB Y Z := by
  apply Subtype.ext
  funext p
  exact LinearMap.congr_fun (map_smul (B p) (f.val p) (Y.val p)) (Z.val p)

private theorem eval_mul_right (f : GlobalSmooth S) (Y Z : Field S) :
    eval B hB Y (mulSection f Z) = f * eval B hB Y Z := by
  apply Subtype.ext
  funext p
  exact map_smul (B p (Y.val p)) (f.val p) (Z.val p)

private theorem field_add_first (X Y Z U : Field S) :
    fieldDerivative C B hB (X + U) Y Z =
      fieldDerivative C B hB X Y Z + fieldDerivative C B hB U Y Z := by
  simp only [fieldDerivative, act_add_field, map_add, LinearMap.add_apply, eval_add_left, eval_add_right]
  abel

private theorem field_add_second (X Y Z U : Field S) :
    fieldDerivative C B hB X (Y + U) Z =
      fieldDerivative C B hB X Y Z + fieldDerivative C B hB X U Z := by
  simp only [fieldDerivative, eval_add_left, map_add]
  abel

private theorem field_add_third (X Y Z U : Field S) :
    fieldDerivative C B hB X Y (Z + U) =
      fieldDerivative C B hB X Y Z + fieldDerivative C B hB X Y U := by
  simp only [fieldDerivative, eval_add_right, map_add]
  abel

private theorem field_smul_first (a : ℝ) (X Y Z : Field S) :
    fieldDerivative C B hB (a • X) Y Z =
      a • fieldDerivative C B hB X Y Z := by
  simp only [fieldDerivative, act_smul_field, map_smul, LinearMap.smul_apply, eval_smul_left,
    eval_smul_right, smul_sub]

private theorem field_smul_second (a : ℝ) (X Y Z : Field S) :
    fieldDerivative C B hB X (a • Y) Z =
      a • fieldDerivative C B hB X Y Z := by
  simp only [fieldDerivative, eval_smul_left, Derivation.map_smul, map_smul, smul_sub]

private theorem field_smul_third (a : ℝ) (X Y Z : Field S) :
    fieldDerivative C B hB X Y (a • Z) =
      a • fieldDerivative C B hB X Y Z := by
  simp only [fieldDerivative, eval_smul_right, Derivation.map_smul, map_smul, smul_sub]

private theorem field_mul_first (f : GlobalSmooth S) (X Y Z : Field S) :
    fieldDerivative C B hB (mulSection f X) Y Z =
      f * fieldDerivative C B hB X Y Z := by
  simp only [fieldDerivative, act_mul_field, C.linear_field, eval_mul_left, eval_mul_right, mul_sub]

private theorem field_mul_second (f : GlobalSmooth S) (X Y Z : Field S) :
    fieldDerivative C B hB X (mulSection f Y) Z =
      f * fieldDerivative C B hB X Y Z := by
  simp only [fieldDerivative, C.leibniz, eval_add_left, eval_mul_left, Derivation.leibniz, smul_eq_mul]
  ring

private theorem field_mul_third (f : GlobalSmooth S) (X Y Z : Field S) :
    fieldDerivative C B hB X Y (mulSection f Z) =
      f * fieldDerivative C B hB X Y Z := by
  simp only [fieldDerivative, C.leibniz, eval_add_right, eval_mul_right, Derivation.leibniz, smul_eq_mul]
  ring

private noncomputable def firstSlot (Y Z : Field S) (p : M) : Field S →ₗ[ℝ] ℝ where
  toFun U := (fieldDerivative C B hB U Y Z).val p
  map_add' U V := congrArg (fun f : GlobalSmooth S => f.val p)
    (field_add_first C B hB U Y Z V)
  map_smul' a U := congrArg (fun f : GlobalSmooth S => f.val p)
    (field_smul_first C B hB a U Y Z)

private theorem field_congr_first (X Y Z X' : Field S) (p : M)
    (h : X.val p = X'.val p) :
    (fieldDerivative C B hB X Y Z).val p =
      (fieldDerivative C B hB X' Y Z).val p := by
  exact tensorOperator_congr p (firstSlot C B hB Y Z p)
    (fun f U => congrArg (fun g : GlobalSmooth S => g.val p)
      (field_mul_first C B hB f U Y Z)) _ _ h

private noncomputable def secondSlot (X Z : Field S) (p : M) : Field S →ₗ[ℝ] ℝ where
  toFun U := (fieldDerivative C B hB X U Z).val p
  map_add' U V := congrArg (fun f : GlobalSmooth S => f.val p)
    (field_add_second C B hB X U Z V)
  map_smul' a U := congrArg (fun f : GlobalSmooth S => f.val p)
    (field_smul_second C B hB a X U Z)

private theorem field_congr_second (X Y Z Y' : Field S) (p : M)
    (h : Y.val p = Y'.val p) :
    (fieldDerivative C B hB X Y Z).val p =
      (fieldDerivative C B hB X Y' Z).val p := by
  exact tensorOperator_congr p (secondSlot C B hB X Z p)
    (fun f U => congrArg (fun g : GlobalSmooth S => g.val p)
      (field_mul_second C B hB f X U Z)) _ _ h

private noncomputable def thirdSlot (X Y : Field S) (p : M) : Field S →ₗ[ℝ] ℝ where
  toFun U := (fieldDerivative C B hB X Y U).val p
  map_add' U V := congrArg (fun f : GlobalSmooth S => f.val p)
    (field_add_third C B hB X Y U V)
  map_smul' a U := congrArg (fun f : GlobalSmooth S => f.val p)
    (field_smul_third C B hB a X Y U)

private theorem field_congr_third (X Y Z Z' : Field S) (p : M)
    (h : Z.val p = Z'.val p) :
    (fieldDerivative C B hB X Y Z).val p =
      (fieldDerivative C B hB X Y Z').val p := by
  exact tensorOperator_congr p (thirdSlot C B hB X Y p)
    (fun f U => congrArg (fun g : GlobalSmooth S => g.val p)
      (field_mul_third C B hB f X Y U)) _ _ h

private theorem derivative_lift (p : M) (x y z : TangentSpace S p) :
    derivative C B p x y z =
      (fieldDerivative C B hB (fieldLift (S := S) p x)
        (fieldLift (S := S) p y) (fieldLift (S := S) p z)).val p := by
  let X := fieldLift (S := S) p x
  let Y := fieldLift (S := S) p y
  let Z := fieldLift (S := S) p z
  change scalarDerivative S (eval B hB Y Z).val p x -
      B p ((C.cov X Y).val p) z - B p y ((C.cov X Z).val p) =
    (act S X (eval B hB Y Z)).val p -
      B p ((C.cov X Y).val p) (Z.val p) - B p (Y.val p) ((C.cov X Z).val p)
  rw [← scalarDerivative_global, show X.val p = x from fieldLift_value p x,
    show Y.val p = y from fieldLift_value p y, show Z.val p = z from fieldLift_value p z]

end FieldRules

theorem derivative_apply_conditional : Specs.derivative_applyType.{u} := by
  intro n M _ S C B hB X Y Z p
  rw [derivative_lift C B hB,
    field_congr_first C B hB _ _ _ X p (fieldLift_value p _),
    field_congr_second C B hB _ _ _ Y p (fieldLift_value p _),
    field_congr_third C B hB _ _ _ Z p (fieldLift_value p _)]

section FiberRules

variable (C : Connection (tangentBundle S)) (B : FormFamily S) (hB : IsSmooth B)
  (p : M)

/-- The trilinear map obtained by composing the three field slots with
linear right inverses to evaluation. -/
private noncomputable def derivativeFiber : ThreeForm (TangentSpace S p) where
  toFun x :=
    { toFun := fun y =>
        (thirdSlot C B hB (fieldLift (S := S) p x) (fieldLift (S := S) p y) p).comp
          (fieldLift (S := S) p)
      map_add' := fun y y' => LinearMap.ext fun z => by
        simp only [LinearMap.comp_apply, thirdSlot, LinearMap.coe_mk, AddHom.coe_mk,
          map_add, field_add_second, Subalgebra.coe_add, Pi.add_apply, LinearMap.add_apply]
      map_smul' := fun a y => LinearMap.ext fun z => by
        simp only [LinearMap.comp_apply, thirdSlot, LinearMap.coe_mk, AddHom.coe_mk,
          map_smul, field_smul_second, Subalgebra.coe_smul, Pi.smul_apply,
          RingHom.id_apply, LinearMap.smul_apply] }
  map_add' := fun x x' => LinearMap.ext fun y => LinearMap.ext fun z => by
    change (fieldDerivative C B hB (fieldLift (S := S) p (x + x'))
      (fieldLift (S := S) p y) (fieldLift (S := S) p z)).val p = _
    simp only [map_add, field_add_first, Subalgebra.coe_add, Pi.add_apply]
    rfl
  map_smul' := fun a x => LinearMap.ext fun y => LinearMap.ext fun z => by
    change (fieldDerivative C B hB (fieldLift (S := S) p (a • x))
      (fieldLift (S := S) p y) (fieldLift (S := S) p z)).val p = _
    simp only [map_smul, field_smul_first, Subalgebra.coe_smul, Pi.smul_apply]
    rfl

end FiberRules

private theorem smoothThreeForm_ext {T U : SmoothThreeForm S} (h : T.val = U.val) : T = U := by
  cases T
  cases U
  cases h
  rfl

theorem derivative_tensor_conditional : Specs.derivative_tensorType.{u} := by
  intro n M _ S C B hB
  have hval (p : M) (x y z : TangentSpace S p) :
      derivativeFiber C B hB p x y z = derivative C B p x y z :=
    (derivative_lift C B hB p x y z).symm
  let T : SmoothThreeForm S :=
    { val := derivativeFiber C B hB
      smooth := fun X Y Z => by
        have he : (fun p => derivativeFiber C B hB p (X.val p) (Y.val p) (Z.val p)) =
            (fieldDerivative C B hB X Y Z).val :=
          funext fun p => (hval _ _ _ _).trans (derivative_apply_conditional C B hB X Y Z p)
        exact he.symm ▸ (fieldDerivative C B hB X Y Z).property }
  refine ⟨T, hval, ?_⟩
  intro U hU
  have h : U.val = T.val := by
    funext p
    exact LinearMap.ext fun x => LinearMap.ext fun y => LinearMap.ext fun z =>
      (hU p x y z).trans (hval p x y z).symm
  exact smoothThreeForm_ext h

private def alternate {V : Type u} [AddCommGroup V] [Module ℝ V]
    (F : ThreeForm V) : ThreeForm V where
  toFun x :=
    { toFun := fun y => F x y - F y x
      map_add' := fun y z => LinearMap.ext fun w => by
        simp only [LinearMap.sub_apply, map_add, LinearMap.add_apply]
        abel
      map_smul' := fun a y => LinearMap.ext fun z => by
        simp only [LinearMap.sub_apply, map_smul, LinearMap.smul_apply, RingHom.id_apply, smul_sub] }
  map_add' := fun x y => LinearMap.ext fun z => LinearMap.ext fun w => by
    change F (x + y) z w - F z (x + y) w = (F x z w - F z x w) + (F y z w - F z y w)
    simp only [map_add, LinearMap.add_apply]
    abel
  map_smul' := fun a x => LinearMap.ext fun y => LinearMap.ext fun z => by
    change F (a • x) y z - F y (a • x) z = a • (F x y z - F y x z)
    simp only [map_smul, LinearMap.smul_apply, smul_sub]

theorem exteriorDerivative_tensor_conditional : Specs.exteriorDerivative_tensorType.{u} := by
  intro n M _ S C B hB
  obtain ⟨T, hT, _⟩ := derivative_tensor_conditional C B hB
  refine ⟨⟨fun p => alternate (T.val p), ?_⟩, ?_⟩
  · intro X Y Z
    exact (SmoothManifolds.globalSmoothAlgebra S).sub_mem (T.smooth X Y Z) (T.smooth Y X Z)
  · intro p x y z
    change T.val p x y z - T.val p y x z = _
    rw [hT, hT, exteriorDerivative]

theorem derivative_add_conditional : Specs.derivative_addType.{u} := by
  intro n M _ S C B B' hB hB' p x y z
  have hs : IsSmooth (B + B') := fun Y Z =>
    (SmoothManifolds.globalSmoothAlgebra S).add_mem (hB Y Z) (hB' Y Z)
  have he (Y Z : Field S) :
      eval (B + B') hs Y Z = eval B hB Y Z + eval B' hB' Y Z := rfl
  rw [derivative_lift C _ hs, derivative_lift C B hB, derivative_lift C B' hB']
  simp only [fieldDerivative, he, map_add, Subalgebra.coe_add, Subalgebra.coe_sub,
    Pi.add_apply, Pi.sub_apply]
  abel

theorem derivative_smul_conditional : Specs.derivative_smulType.{u} := by
  intro n M _ S C B a hB p x y z
  have hs : IsSmooth (a • B) := fun Y Z =>
    (SmoothManifolds.globalSmoothAlgebra S).smul_mem (hB Y Z) a
  have he (Y Z : Field S) : eval (a • B) hs Y Z = a • eval B hB Y Z := rfl
  rw [derivative_lift C _ hs, derivative_lift C B hB]
  simp only [fieldDerivative, he, Derivation.map_smul]
  rw [← smul_sub, ← smul_sub]
  rfl

theorem derivative_mul_conditional : Specs.derivative_mulType.{u} := by
  intro n M _ S C B f hB p x y z
  have hs : IsSmooth (fun q => f.val q • B q) := fun Y Z =>
    (SmoothManifolds.globalSmoothAlgebra S).mul_mem f.property (hB Y Z)
  have he (Y Z : Field S) :
      eval (fun q => f.val q • B q) hs Y Z = f * eval B hB Y Z := rfl
  rw [derivative_lift C _ hs, derivative_lift C B hB]
  have hf := scalarDerivative_global f (fieldLift (S := S) p x) p
  rw [fieldLift_value] at hf
  rw [show scalarDerivative S f.val p x = (act S (fieldLift (S := S) p x) f).val p from hf]
  have heval : (eval B hB (fieldLift (S := S) p y) (fieldLift (S := S) p z)).val p =
      B p y z := by
    change B p ((fieldLift (S := S) p y).val p) ((fieldLift (S := S) p z).val p) = _
    rw [fieldLift_value, fieldLift_value]
  simp only [fieldDerivative, he, Derivation.leibniz, smul_eq_mul, Subalgebra.coe_sub,
    Subalgebra.coe_add, Subalgebra.coe_mul, Pi.sub_apply, Pi.add_apply, Pi.mul_apply, heval]
  ring

open Geo0701.PseudoMetricData.Specs (PseudoMetric metricTrace sharp)

private theorem sharp_pairing (g : PseudoMetric S) (p : M)
    (l : Module.Dual ℝ (TangentSpace S p)) (x : TangentSpace S p) :
    g.form p (sharp g p l) x = l x := by
  have : FiniteDimensional ℝ (TangentSpace S p) := (SmoothManifolds.tangent_dimension S p).1
  exact LinearMap.congr_fun (LinearEquiv.apply_symm_apply ((g.form p).toDual (g.nondegenerate p)) l) x

theorem divergence_eq_trace_conditional : Specs.divergence_eq_traceType.{u} := by
  intro n M _ S g C B p T hT z
  have : FiniteDimensional ℝ (TangentSpace S p) := (SmoothManifolds.tangent_dimension S p).1
  have : Module.Free ℝ (TangentSpace S p) := Module.Free.of_divisionRing ℝ (TangentSpace S p)
  let b := Module.finBasis ℝ (TangentSpace S p)
  change (∑ i, derivative C B p (b i) (sharp g p (b.coord i)) z) =
    LinearMap.trace ℝ (TangentSpace S p) ((sharp g p).toLinearMap.comp (firstTwoSlice T z))
  rw [LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace]
  apply Finset.sum_congr rfl
  intro i _
  rw [← hT, Matrix.diag_apply, LinearMap.toMatrix_apply, ← Module.Basis.coord_apply]
  change T (b i) (sharp g p (b.coord i)) z =
    b.coord i (sharp g p (firstTwoSlice T z (b i)))
  calc
    T (b i) (sharp g p (b.coord i)) z = firstTwoSlice T z (b i) (sharp g p (b.coord i)) := rfl
    _ = g.form p (sharp g p (firstTwoSlice T z (b i))) (sharp g p (b.coord i)) :=
      (sharp_pairing g p _ _).symm
    _ = g.form p (sharp g p (b.coord i)) (sharp g p (firstTwoSlice T z (b i))) :=
      g.symmetric p _ _
    _ = b.coord i (sharp g p (firstTwoSlice T z (b i))) := sharp_pairing g p _ _

end Geo0701.PseudoCovariantForms

universe v8_closure_cb83225f2461564f_u0
abbrev _root_.«Geo0701».«PseudoCovariantForms».«FormFamily» : _root_.«Geo0701».«PseudoCovariantForms».«Specs».«FormFamilyType».{v8_closure_cb83225f2461564f_u0} :=
  @_root_.«Geo0701».«PseudoCovariantForms».«FormFamily_conditional».{v8_closure_cb83225f2461564f_u0}
abbrev _root_.«Geo0701».«PseudoCovariantForms».«IsSmooth» : _root_.«Geo0701».«PseudoCovariantForms».«Specs».«IsSmoothType».{v8_closure_cb83225f2461564f_u0} :=
  @_root_.«Geo0701».«PseudoCovariantForms».«IsSmooth_conditional».{v8_closure_cb83225f2461564f_u0}
abbrev _root_.«Geo0701».«PseudoCovariantForms».«SmoothThreeForm» : _root_.«Geo0701».«PseudoCovariantForms».«Specs».«SmoothThreeFormType».{v8_closure_cb83225f2461564f_u0} :=
  @_root_.«Geo0701».«PseudoCovariantForms».«SmoothThreeForm_conditional».{v8_closure_cb83225f2461564f_u0}
noncomputable def _root_.«Geo0701».«PseudoCovariantForms».«cotton» : _root_.«Geo0701».«PseudoCovariantForms».«Specs».«cottonType».{v8_closure_cb83225f2461564f_u0} :=
  @_root_.«Geo0701».«PseudoCovariantForms».«cotton_conditional».{v8_closure_cb83225f2461564f_u0}
noncomputable def _root_.«Geo0701».«PseudoCovariantForms».«derivative» : _root_.«Geo0701».«PseudoCovariantForms».«Specs».«derivativeType».{v8_closure_cb83225f2461564f_u0} :=
  @_root_.«Geo0701».«PseudoCovariantForms».«derivative_conditional».{v8_closure_cb83225f2461564f_u0}
theorem _root_.«Geo0701».«PseudoCovariantForms».«derivative_add» : _root_.«Geo0701».«PseudoCovariantForms».«Specs».«derivative_addType».{v8_closure_cb83225f2461564f_u0} :=
  @_root_.«Geo0701».«PseudoCovariantForms».«derivative_add_conditional».{v8_closure_cb83225f2461564f_u0}
theorem _root_.«Geo0701».«PseudoCovariantForms».«derivative_apply» : _root_.«Geo0701».«PseudoCovariantForms».«Specs».«derivative_applyType».{v8_closure_cb83225f2461564f_u0} :=
  @_root_.«Geo0701».«PseudoCovariantForms».«derivative_apply_conditional».{v8_closure_cb83225f2461564f_u0}
theorem _root_.«Geo0701».«PseudoCovariantForms».«derivative_mul» : _root_.«Geo0701».«PseudoCovariantForms».«Specs».«derivative_mulType».{v8_closure_cb83225f2461564f_u0} :=
  @_root_.«Geo0701».«PseudoCovariantForms».«derivative_mul_conditional».{v8_closure_cb83225f2461564f_u0}
theorem _root_.«Geo0701».«PseudoCovariantForms».«derivative_smul» : _root_.«Geo0701».«PseudoCovariantForms».«Specs».«derivative_smulType».{v8_closure_cb83225f2461564f_u0} :=
  @_root_.«Geo0701».«PseudoCovariantForms».«derivative_smul_conditional».{v8_closure_cb83225f2461564f_u0}
theorem _root_.«Geo0701».«PseudoCovariantForms».«derivative_tensor» : _root_.«Geo0701».«PseudoCovariantForms».«Specs».«derivative_tensorType».{v8_closure_cb83225f2461564f_u0} :=
  @_root_.«Geo0701».«PseudoCovariantForms».«derivative_tensor_conditional».{v8_closure_cb83225f2461564f_u0}
noncomputable def _root_.«Geo0701».«PseudoCovariantForms».«divergence» : _root_.«Geo0701».«PseudoCovariantForms».«Specs».«divergenceType».{v8_closure_cb83225f2461564f_u0} :=
  @_root_.«Geo0701».«PseudoCovariantForms».«divergence_conditional».{v8_closure_cb83225f2461564f_u0}
theorem _root_.«Geo0701».«PseudoCovariantForms».«divergence_eq_trace» : _root_.«Geo0701».«PseudoCovariantForms».«Specs».«divergence_eq_traceType».{v8_closure_cb83225f2461564f_u0} :=
  @_root_.«Geo0701».«PseudoCovariantForms».«divergence_eq_trace_conditional».{v8_closure_cb83225f2461564f_u0}
noncomputable def _root_.«Geo0701».«PseudoCovariantForms».«exteriorDerivative» : _root_.«Geo0701».«PseudoCovariantForms».«Specs».«exteriorDerivativeType».{v8_closure_cb83225f2461564f_u0} :=
  @_root_.«Geo0701».«PseudoCovariantForms».«exteriorDerivative_conditional».{v8_closure_cb83225f2461564f_u0}
theorem _root_.«Geo0701».«PseudoCovariantForms».«exteriorDerivative_tensor» : _root_.«Geo0701».«PseudoCovariantForms».«Specs».«exteriorDerivative_tensorType».{v8_closure_cb83225f2461564f_u0} :=
  @_root_.«Geo0701».«PseudoCovariantForms».«exteriorDerivative_tensor_conditional».{v8_closure_cb83225f2461564f_u0}
noncomputable def _root_.«Geo0701».«PseudoCovariantForms».«fieldDerivative» : _root_.«Geo0701».«PseudoCovariantForms».«Specs».«fieldDerivativeType».{v8_closure_cb83225f2461564f_u0} :=
  @_root_.«Geo0701».«PseudoCovariantForms».«fieldDerivative_conditional».{v8_closure_cb83225f2461564f_u0}
