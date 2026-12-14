import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.PseudoCurvature
import MathGenome.Internal.RiemannianGeometry01.Geo0701.PseudoDuality
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.RicciScalarBianchi
import Mathlib.Tactic.Linarith

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

namespace Geo0701.PseudoCurvature

open SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.ConnectionData P202.MetricData
open P202.CurvatureData (RepresentsCurvature curvature)
open P202.TorsionMetricData (bracket)
open P202.Geometry
open P202.Geometry.CurvatureAlgebra (fieldLift fieldLift_value)
open Geo0701.PseudoMetricData.Specs

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}

private theorem represents (C : Connection (tangentBundle S)) :
    RepresentsCurvature C (curvatureTensor C) :=
  CurvatureAlgebra.curvatureFiber_apply C

private theorem curvatureTensor_apply (C : Connection (tangentBundle S))
    (X Y Z : Field S) (p : M) :
    (curvatureTensor C).val p (X.val p) (Y.val p) (Z.val p) = (curvature C X Y Z).val p :=
  represents C X Y Z p

theorem curvatureForm_smooth : Specs.curvatureForm_smoothType.{u} := by
  intro n M inst S g C X Y Z T
  have h := PseudoDuality.pairing_smooth.{u} g (curvature C X Y T) Z
  convert h using 1
  funext p
  change g.form p ((curvatureTensor C).val p (X.val p) (Y.val p) (T.val p)) (Z.val p) = _
  rw [represents C X Y T p]

private theorem curvature_skew_first (C : Connection (tangentBundle S)) (p : M)
    (x y t : TangentSpace S p) :
    (curvatureTensor C).val p y x t = (-1 : ℝ) • (curvatureTensor C).val p x y t := by
  have h := congrArg (fun F : Field S => F.val p)
    (CurvatureAlgebra.curvature_skew C (fieldLift p y) (fieldLift p x) (fieldLift p t))
  simpa only [ConnectionForms.section_smul_apply, ← curvatureTensor_apply C, fieldLift_value] using h

private theorem curvature_skew_adjoint
    (g : PseudoMetric S) (C : Connection (tangentBundle S))
    (hC : IsMetricCompatible g C) (X Y Z T : Field S) (p : M) :
    g.form p ((curvature C X Y Z).val p) (T.val p) +
      g.form p (Z.val p) ((curvature C X Y T).val p) = 0 := by
  let G (U V : Field S) : GlobalSmooth S :=
    ⟨fun q => g.form q (U.val q) (V.val q), PseudoDuality.pairing_smooth.{u} g U V⟩
  have product (D U V : Field S) :
      act S D (G U V) = G (C.cov D U) V + G U (C.cov D V) := by
    apply Subtype.ext
    funext q
    rw [← ConnectionForms.scalarDerivative_global]
    exact hC D U V q
  have comm : act S (bracket X Y) (G Z T) =
      act S X (act S Y (G Z T)) - act S Y (act S X (G Z T)) := by
    apply Subtype.ext
    funext q
    exact (ConnectionForms.scalarDerivative_global _ _ _).symm.trans
      (TorsionAndMetric.bracket_act X Y (G Z T) q)
  simp only [product, map_add] at comm
  have h := congrArg (fun f : GlobalSmooth S => f.val p) comm
  simp only [Subalgebra.coe_add, Subalgebra.coe_sub, Pi.add_apply, Pi.sub_apply, G] at h
  simp only [CurvatureAlgebra.curvature_apply, LeviCivita.tangent_sub_as_add,
    LinearMap.BilinForm.add_left, LinearMap.BilinForm.smul_left,
    LinearMap.BilinForm.add_right, LinearMap.BilinForm.smul_right]
  linarith only [h]

theorem curvatureForm_algebraic : Specs.curvatureForm_algebraicType.{u} := by
  intro n M inst S g C hC p
  let A (x y z t : TangentSpace S p) := curvatureForm g C p ![x, y, z, t]
  change (∀ x y z t, A y x z t = -A x y z t) ∧
    (∀ x y z t, A x y t z = -A x y z t) ∧
    (∀ x y z t, A z t x y = A x y z t) ∧
    (∀ x y z t, A x y z t + A y z x t + A z x y t = 0)
  have first (x y z t : TangentSpace S p) : A y x z t = -A x y z t := by
    change g.form p ((curvatureTensor C).val p y x t) z =
      -g.form p ((curvatureTensor C).val p x y t) z
    rw [curvature_skew_first C p x y t]
    simp only [LinearMap.BilinForm.smul_left, neg_one_mul]
  have last (x y z t : TangentSpace S p) : A x y t z = -A x y z t := by
    have h := curvature_skew_adjoint g C hC.2
      (fieldLift p x) (fieldLift p y) (fieldLift p z) (fieldLift p t) p
    simp only [← curvatureTensor_apply C, fieldLift_value] at h
    rw [g.symmetric p z ((curvatureTensor C).val p x y t)] at h
    exact eq_neg_of_add_eq_zero_left h
  have cyclic (x y z t : TangentSpace S p) :
      A x y z t + A y z x t + A z x y t = 0 := by
    have h := congrArg (fun v => g.form p v t)
      (CurvatureAlgebra.tensor_first_bianchi C hC.1 (curvatureTensor C) (represents C) p x y z)
    have h' : A x y t z + A y z t x + A z x t y = 0 := by
      change g.form p ((curvatureTensor C).val p x y z) t +
        g.form p ((curvatureTensor C).val p y z x) t +
        g.form p ((curvatureTensor C).val p z x y) t = 0
      simpa only [map_add, LinearMap.add_apply, map_zero, LinearMap.zero_apply] using h
    rw [last x y z t, last y z x t, last z x y t] at h'
    linarith only [h']
  refine ⟨first, last, ?_, cyclic⟩
  intro x y z t
  have h₁ := cyclic x y z t
  have h₂ := cyclic x y t z
  have h₃ := cyclic x z t y
  have h₄ := cyclic y z t x
  rw [first x z y t] at h₁
  rw [last x y z t, first x t y z] at h₂
  rw [last x z y t, first x t z y, last x t y z] at h₃
  rw [last y z x t, last z t x y, first y t z x, last y t x z] at h₄
  linarith only [h₁, h₂, h₃, h₄]

theorem ricci_eq_curvatureTrace : Specs.ricci_eq_curvatureTraceType.{u} := by
  intro n M inst S g C p
  apply LinearMap.ext
  intro y
  apply LinearMap.ext
  intro t
  let P := (curvatureTensor C).val p
  let B : LinearMap.BilinForm ℝ (TangentSpace S p) :=
    MetricTensorAlgebra.Specs.contractionSlices MetricTensorAlgebra.Specs.ricciSlots
      (curvatureForm g C p) (Fin.cons y (Fin.cons t Fin.elim0))
  let A : TangentSpace S p →ₗ[ℝ] TangentSpace S p :=
    (LinearMap.applyₗ (R := ℝ) (M₂ := TangentSpace S p) t).comp
      ((LinearMap.applyₗ (R := ℝ) (M₂ := TangentSpace S p →ₗ[ℝ] TangentSpace S p) y).comp P)
  change LinearMap.trace ℝ _ ((sharp g p).toLinearMap.comp B) = LinearMap.trace ℝ _ A
  congr 1
  apply LinearMap.ext
  intro x
  change (sharp g p) (B x) = A x
  apply (sharp g p).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  apply LinearMap.ext
  intro z
  change B x z = g.form p (A x) z
  rfl

theorem ricci_smooth : Specs.ricci_smoothType.{u} := by
  intro n M inst S g C Y T
  have h := RicciScalarBianchi.ricci_smooth (curvatureTensor C) Y T
  convert h using 1
  funext p
  rw [ricci_eq_curvatureTrace g C p]

theorem curvatureForm_ofRiemannian : Specs.curvatureForm_ofRiemannianType.{u} := by
  intro n M inst S g C p x y z t
  rfl

theorem metricTrace_ofRiemannian : Specs.metricTrace_ofRiemannianType.{u} := by
  intro n M inst S g p B
  rfl

end Geo0701.PseudoCurvature
