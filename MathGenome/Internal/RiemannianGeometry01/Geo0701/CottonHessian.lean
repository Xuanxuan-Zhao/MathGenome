import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.CottonHessian
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0102
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0201
import MathGenome.Internal.RiemannianGeometry01.Geo0701.PseudoCurvature
import MathGenome.Internal.RiemannianGeometry01.Geo0701.PseudoCovariantForms
import MathGenome.Internal.RiemannianGeometry01.Geo0701.PseudoScalarCalculus
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Geo0701.CottonHessian

open SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.ConnectionData P202.InducedConnectionData P202.TensorCommutatorData
open P202.TorsionMetricData (bracket torsion)
open P202.Geometry
open P202.Geometry.ConnectionForms (scalarDerivative_global)
open P202.Geometry.CurvatureAlgebra (fieldLift fieldLift_value)
open Geo0701.PseudoMetricData.Specs
open Geo0701.PseudoCovariantForms.Specs (FormFamily IsSmooth eval exteriorDerivative)
open Geo0701.MetricTensorAlgebra.Specs (kulkarniNomizu)

open private differential_smooth flat_gradient from MathGenome.Internal.RiemannianGeometry01.Geo0701.PseudoScalarCalculus

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}

noncomputable abbrev gradientWedge : Specs.gradientWedgeType.{u} := @Specs.gradientWedge

theorem hessian_dual : Specs.hessian_dualType.{u} := by
  intro n M _ S g C hC f K hK df hdf X Y p
  rw [PseudoScalarCalculus.hessian_derivation g C hC f X Y p, hK X df Y p, hdf]
  have he : (fun q => differential f q (Y.val q)) = (act S Y f).val :=
    funext (scalarDerivative_global f Y)
  rw [he, scalarDerivative_global]
  exact congrArg ((act S X (act S Y f)).val p - ·)
    (scalarDerivative_global f (C.cov X Y) p).symm

private theorem derivative_hessian_field
    (g : PseudoMetric S) (C : Connection (tangentBundle S)) (hC : IsLeviCivita g C)
    (f : GlobalSmooth S) (K : Connection (cotangentBundle S))
    (hK : DualRule C (cotangentDual S) K) (df : Section (cotangentBundle S))
    (hdf : df.val = differential f) (X Y T : Field S) (p : M) :
    PseudoCovariantForms.Specs.derivative C (hessian g C f) p (X.val p) (Y.val p) (T.val p) =
      ((K.cov X (K.cov Y df)).val p) (T.val p) -
        ((K.cov (C.cov X Y) df).val p) (T.val p) := by
  have hH := hessian_dual g C hC f K hK df hdf
  have he : (fun q => hessian g C f q (Y.val q) (T.val q)) =
      fun q => (K.cov Y df).val q (T.val q) :=
    funext (hH Y T)
  rw [PseudoCovariantForms.derivative_apply C _ (PseudoScalarCalculus.hessian_smooth g C f)]
  change (act S X (eval (hessian g C f) _ Y T)).val p -
    hessian g C f p ((C.cov X Y).val p) (T.val p) -
    hessian g C f p (Y.val p) ((C.cov X T).val p) = _
  rw [← scalarDerivative_global]
  change scalarDerivative S (fun q => hessian g C f q (Y.val q) (T.val q)) p (X.val p) - _ - _ = _
  rw [he, hH (C.cov X Y) T, hH Y (C.cov X T), hK X (K.cov Y df) T]
  ring

private theorem exteriorDerivative_hessian_field
    (g : PseudoMetric S) (C : Connection (tangentBundle S)) (hC : IsLeviCivita g C)
    (f : GlobalSmooth S) (X Y T : Field S) (p : M) :
    exteriorDerivative C (hessian g C f) p (X.val p) (Y.val p) (T.val p) =
      curvatureForm g C p ![X.val p, Y.val p, T.val p, gradient g f p] := by
  obtain ⟨K, hK, _⟩ := Geo0701.C0102.dual_exists_unique
    (tangentBundle S) C (cotangentDual S)
  let df : Section (cotangentBundle S) := ⟨differential f, differential_smooth f⟩
  have hk := congrArg (fun U : Field S => ((K.cov U df).val p) (T.val p)) (hC.1 X Y)
  simp only [torsion, map_add, map_smul, map_zero, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.zero_apply, ConnectionForms.section_add_apply, ConnectionForms.section_smul_apply,
    ConnectionForms.section_zero_apply, smul_eq_mul, neg_one_mul, ← sub_eq_add_neg] at hk
  have hk := sub_eq_zero.mp hk
  have hDual := Geo0701.C0201.dual_commutator_evaluation
    (tangentBundle S) C (cotangentDual S) K hK X Y df T p
  rw [CurvatureTensorCommutators.tangent_commutator] at hDual
  change _ = -differential f p ((P202.CurvatureData.curvature C X Y T).val p) at hDual
  rw [← CurvatureAlgebra.curvatureFiber_apply C X Y T p, ← flat_gradient g f p] at hDual
  have hLast := (PseudoCurvature.curvatureForm_algebraic g C hC p).2.1
    (X.val p) (Y.val p) (T.val p) (gradient g f p)
  change g.form p ((curvatureTensor C).val p (X.val p) (Y.val p) (T.val p))
      (gradient g f p) =
    -curvatureForm g C p ![X.val p, Y.val p, T.val p, gradient g f p] at hLast
  change _ = -g.form p (gradient g f p)
    ((curvatureTensor C).val p (X.val p) (Y.val p) (T.val p)) at hDual
  rw [g.symmetric, hLast, neg_neg] at hDual
  unfold exteriorDerivative
  rw [derivative_hessian_field g C hC f K hK df rfl X Y T,
    derivative_hessian_field g C hC f K hK df rfl Y X T, ← hDual]
  rw [CurvatureTensorCommutators.commutator_apply]
  change _ = ((K.cov X (K.cov Y df)).val p) (T.val p) -
    ((K.cov Y (K.cov X df)).val p) (T.val p) -
      ((K.cov (bracket X Y) df).val p) (T.val p)
  rw [← hk]
  ring

theorem exteriorDerivative_hessian : Specs.exteriorDerivative_hessianType.{u} := by
  intro n M _ S g C hC f p x y t
  simpa only [fieldLift_value] using exteriorDerivative_hessian_field g C hC f
    (fieldLift p x) (fieldLift p y) (fieldLift p t) p

private theorem gradientWedge_apply
    (g : PseudoMetric S) (f : GlobalSmooth S) (A : FormFamily S)
    (p : M) (x y t : TangentSpace S p) :
    gradientWedge g f A p x y t =
      A p x t * g.form p y (gradient g f p) + g.form p x t * A p y (gradient g f p) -
      A p x (gradient g f p) * g.form p y t - g.form p x (gradient g f p) * A p y t :=
  rfl

theorem gradientWedge_differentialSquare :
    Specs.gradientWedge_differentialSquareType.{u} := by
  intro n M _ S g f p x y t
  simp only [gradientWedge_apply, LinearMap.smulRight_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [← flat_gradient g f p]
  simp only [gradientSquare, g.symmetric p (gradient g f p) y,
    g.symmetric p (gradient g f p) x]
  ring

theorem gradientWedge_conformalCorrection :
    Specs.gradientWedge_conformalCorrectionType.{u} := by
  intro n M _ S g C f p x y t
  have h := gradientWedge_differentialSquare g f p x y t
  simp only [gradientWedge_apply, LinearMap.smulRight_apply, LinearMap.smul_apply, smul_eq_mul] at h
  simp only [gradientWedge_apply, conformalCorrection, LinearMap.add_apply,
    LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smulRight_apply, smul_eq_mul]
  linear_combination -h

private theorem derivative_correction_field
    (g : PseudoMetric S) (C : Connection (tangentBundle S)) (hC : IsLeviCivita g C)
    (f : GlobalSmooth S) (X Y T : Field S) (p : M) :
    PseudoCovariantForms.Specs.derivative C (conformalCorrection g C f) p
        (X.val p) (Y.val p) (T.val p) =
      PseudoCovariantForms.Specs.derivative C (hessian g C f) p (X.val p) (Y.val p) (T.val p) -
        hessian g C f p (X.val p) (Y.val p) * differential f p (T.val p) -
        differential f p (Y.val p) * hessian g C f p (X.val p) (T.val p) +
        hessian g C f p (X.val p) (gradient g f p) * g.form p (Y.val p) (T.val p) := by
  let H := hessian g C f
  let Q := conformalCorrection g C f
  have hH : IsSmooth H := PseudoScalarCalculus.hessian_smooth g C f
  have hQ : IsSmooth Q := PseudoScalarCalculus.conformalCorrection_smooth g C f
  let G (U V : Field S) : GlobalSmooth S :=
    ⟨fun q => g.form q (U.val q) (V.val q), PseudoDuality.pairing_smooth g U V⟩
  let s : GlobalSmooth S := ⟨gradientSquare g f, PseudoScalarCalculus.gradientSquare_smooth g f⟩
  let half : GlobalSmooth S := (1 / 2 : ℝ) • s
  have half_val (q : M) : half.val q = gradientSquare g f q / 2 := by
    change (1 / 2 : ℝ) * gradientSquare g f q = _
    ring
  have half_derivative : (act S X half).val p = H p (X.val p) (gradient g f p) := by
    change (act S X ((1 / 2 : ℝ) • s)).val p = _
    rw [Derivation.map_smul]
    change (1 / 2 : ℝ) * (act S X s).val p = _
    rw [← scalarDerivative_global s X p]
    change (1 / 2 : ℝ) * scalarDerivative S (gradientSquare g f) p (X.val p) = _
    rw [PseudoScalarCalculus.gradientSquare_derivative g C hC f]
    ring
  have hEval (U V : Field S) :
      eval Q hQ U V = eval H hH U V - act S U f * act S V f + half * G U V := by
    apply Subtype.ext
    funext q
    change H q (U.val q) (V.val q) - differential f q (U.val q) * differential f q (V.val q) +
      (gradientSquare g f q / 2) * g.form q (U.val q) (V.val q) =
        H q (U.val q) (V.val q) - (act S U f).val q * (act S V f).val q +
        half.val q * g.form q (U.val q) (V.val q)
    rw [half_val,
      show differential f q (U.val q) = (act S U f).val q from scalarDerivative_global f U q,
      show differential f q (V.val q) = (act S V f).val q from scalarDerivative_global f V q]
  have hMetric : (act S X (G Y T)).val p =
      (G (C.cov X Y) T).val p + (G Y (C.cov X T)).val p := by
    rw [← scalarDerivative_global]
    exact hC.2 X Y T p
  have hDeriv (U : Field S) :
      (act S X (act S U f)).val p = H p (X.val p) (U.val p) + (act S (C.cov X U) f).val p :=
    (sub_eq_iff_eq_add.mp (PseudoScalarCalculus.hessian_derivation g C hC f X U p).symm)
  change PseudoCovariantForms.Specs.derivative C Q p _ _ _ =
    PseudoCovariantForms.Specs.derivative C H p _ _ _ - _ - _ + _
  rw [PseudoCovariantForms.derivative_apply C Q hQ, PseudoCovariantForms.derivative_apply C H hH]
  simp only [PseudoCovariantForms.Specs.fieldDerivative, hEval, map_add, map_sub,
    Derivation.leibniz, smul_eq_mul, Subalgebra.coe_sub, Subalgebra.coe_add,
    Subalgebra.coe_mul, Pi.sub_apply, Pi.add_apply, Pi.mul_apply, hMetric, hDeriv, half_derivative]
  rw [show differential f p (Y.val p) = (act S Y f).val p from scalarDerivative_global f Y p,
    show differential f p (T.val p) = (act S T f).val p from scalarDerivative_global f T p]
  change _ = _ - _ - _ + H p (X.val p) (gradient g f p) * (G Y T).val p
  ring

theorem exteriorDerivative_conformalCorrection :
    Specs.exteriorDerivative_conformalCorrectionType.{u} := by
  intro n M _ S g C hC f p x y t
  have h (X Y T : Field S) :
      exteriorDerivative C (conformalCorrection g C f) p (X.val p) (Y.val p) (T.val p) =
        exteriorDerivative C (hessian g C f) p (X.val p) (Y.val p) (T.val p) -
          gradientWedge g f (hessian g C f) p (X.val p) (Y.val p) (T.val p) := by
    unfold exteriorDerivative
    rw [derivative_correction_field g C hC, derivative_correction_field g C hC,
      gradientWedge_apply, (PseudoScalarCalculus.hessian_symmetric g C hC f p).eq
        (Y.val p) (X.val p),
      g.symmetric p (X.val p) (gradient g f p), g.symmetric p (Y.val p) (gradient g f p),
      flat_gradient]
    ring
  simpa only [fieldLift_value] using h (fieldLift p x) (fieldLift p y) (fieldLift p t)

end Geo0701.CottonHessian
