import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.RoughOperator
import Mathlib.LinearAlgebra.Dual.Lemmas

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

noncomputable section

namespace Geo0702

open SmoothManifolds (ModelKind)
open SmoothManifolds.AtlasData SmoothManifolds.TangentData
  SmoothManifolds.BundleData SmoothManifolds.SectionExtensionData
open P202.ConnectionData
open P202.Geometry.ConnectionForms (pointDerivative_global section_ext section_add_apply
  section_neg_apply section_smul_apply mulSection_apply)
open P202.Geometry.CurvatureAlgebra (fieldLift fieldLift_value tensorOperator_congr)
open P202.Geometry.InducedConnections (sectionEvaluation)
open P202.Geometry.RicciScalarBianchi (exists_orthonormal_basis metricTrace_orthonormal)
open RoughData
open Specs.Geo0702.Core.RoughOperator

universe u v w z

abbrev BundleOneForm := @RoughData.BundleOneForm
abbrev BundleTwoTensor := @RoughData.BundleTwoTensor
abbrev sectionDerivative := @RoughData.sectionDerivative
abbrev bundleFormDerivativeAt := @RoughData.derivativeAt
abbrev bundleMetricTrace := @RoughData.metricTrace
abbrev bundleOneFormPairing := @RoughData.oneFormPairing
abbrev connectionCodifferential := @RoughData.connectionCodifferential
abbrev roughLaplacian := @RoughData.roughLaplacian

section
variable {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M} {ι : Type v} {E : M → Type w}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (Bundle.TotalSpace (SmoothManifolds.ModelData.Euclidean r) E)]
  {B : SmoothVectorBundle S r ι E}

private theorem evaluate_mul (T : BundleOneForm B) (f : GlobalSmooth S) (Y : Field S) :
    T.evaluate (mulSection f Y) = mulSection f (T.evaluate Y) := by
  apply section_ext
  intro p
  simp only [evaluate_apply, mulSection_apply, map_smul]

private theorem evaluate_add (T : BundleOneForm B) (Y Z : Field S) :
    T.evaluate (Y + Z) = T.evaluate Y + T.evaluate Z :=
  T.evaluateLinear.map_add Y Z

private theorem derivative_mul_first (L : Connection (tangentBundle S)) (C : Connection B)
    (T : BundleOneForm B) (f : GlobalSmooth S) (X Y : Field S) (p : M) :
    (derivativeEvaluation L C T (mulSection f X) Y).val p =
      f.val p • (derivativeEvaluation L C T X Y).val p := by
  simp only [derivativeEvaluation, C.linear_field, L.linear_field, evaluate_mul,
    sub_eq_add_neg, section_add_apply, section_neg_apply, mulSection_apply, smul_add, smul_neg]

private theorem derivative_mul_second (L : Connection (tangentBundle S)) (C : Connection B)
    (T : BundleOneForm B) (f : GlobalSmooth S) (X Y : Field S) (p : M) :
    (derivativeEvaluation L C T X (mulSection f Y)).val p =
      f.val p • (derivativeEvaluation L C T X Y).val p := by
  simp only [derivativeEvaluation, evaluate_mul, C.leibniz, L.leibniz, evaluate_add,
    sub_eq_add_neg, section_add_apply, section_neg_apply, mulSection_apply, smul_add, smul_neg]
  abel

end

theorem bundleFormDerivativeAt_rule : DerivativeAtRuleType.{u, v, w} := by
  intro n r a M _ S ι E _ _ _ B L C T p X Y
  let D := derivativeEvaluationLinear L C T
  rw [derivativeAt_apply]
  have first :
      (derivativeEvaluation L C T (fieldLift p (X.val p)) (fieldLift p (Y.val p))).val p =
        (derivativeEvaluation L C T X (fieldLift p (Y.val p))).val p := by
    let H := (sectionEvaluation B p).comp (D.flip (fieldLift p (Y.val p)))
    exact tensorOperator_congr p H
      (fun f Z => by simpa only [H, LinearMap.comp_apply, LinearMap.flip_apply,
        D, derivativeEvaluationLinear_apply, sectionEvaluation, LinearMap.coe_mk,
        AddHom.coe_mk] using
          (derivative_mul_first L C T f Z (fieldLift p (Y.val p)) p))
      _ X (fieldLift_value p (X.val p))
  have second :
      (derivativeEvaluation L C T X (fieldLift p (Y.val p))).val p =
        (derivativeEvaluation L C T X Y).val p := by
    let H := (sectionEvaluation B p).comp (D X)
    exact tensorOperator_congr p H
      (fun f Z => by simpa only [H, LinearMap.comp_apply, D,
        derivativeEvaluationLinear_apply, sectionEvaluation, LinearMap.coe_mk,
        AddHom.coe_mk] using (derivative_mul_second L C T f X Z p))
      _ Y (fieldLift_value p (Y.val p))
  exact first.trans second

/-- The fiberwise operation gives a smooth two-tensor and is uniquely
characterized by the differentiation rule for evaluation. -/
theorem inducedBundleFormDerivative : InducedDerivativeType.{u, v, w} := by
  intro n r a M _ S ι E _ _ _ B L C T
  let D : BundleTwoTensor B := {
    val := derivativeAt L C T
    smooth := by
      intro X Y
      have h : SmoothSection B (derivativeEvaluation L C T X Y).val :=
        (derivativeEvaluation L C T X Y).property
      have rule : (fun p => derivativeAt L C T p (X.val p) (Y.val p)) =
          (derivativeEvaluation L C T X Y).val :=
        funext (fun p => bundleFormDerivativeAt_rule L C T p X Y)
      simpa only [rule] using h }
  refine ⟨D, bundleFormDerivativeAt_rule L C T, ?_⟩
  intro F hF
  have heq : F.val = D.val := by
    funext p
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    have h := (hF p (fieldLift p x) (fieldLift p y)).trans
      ((bundleFormDerivativeAt_rule L C T p (fieldLift p x) (fieldLift p y)).symm)
    simpa only [D, fieldLift_value] using h
  cases F with
  | mk val smooth =>
    change val = derivativeAt L C T at heq
    subst val
    rfl

/-- Vector-valued trace is checked against the scalar metric trace by pairing
with arbitrary algebraic linear functionals. -/
theorem bundleMetricTrace_orthonormal : MetricTraceOrthonormalType.{u, z} := by
  intro n a M _ S g p W _ _ A b hb
  let c := Classical.choose (exists_orthonormal_basis g p)
  have hc := Classical.choose_spec (exists_orthonormal_basis g p)
  change (∑ i, A (c i) (c i)) = ∑ i, A (b i) (b i)
  apply Module.eval_apply_injective ℝ
  apply LinearMap.ext
  intro f
  let F : LinearMap.BilinForm ℝ (TangentSpace S p) := A.compr₂ f
  change f (∑ i, A (c i) (c i)) = f (∑ i, A (b i) (b i))
  simp only [map_sum]
  exact (metricTrace_orthonormal g p c hc F).symm.trans
    (metricTrace_orthonormal g p b hb F)

theorem roughLaplacian_frame : RoughLaplacianFrameType.{u, v, w} := by
  intro n r a M _ S ι E _ _ _ B g L C s p b e hb he
  unfold RoughData.roughLaplacian RoughData.connectionCodifferential
  rw [bundleMetricTrace_orthonormal g p _ b hb]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← he i, bundleFormDerivativeAt_rule L C _ p (e i) (e i)]
  have eval (Y : Field S) : (RoughData.sectionDerivative C s).evaluate Y = C.cov Y s := by
    apply section_ext
    intro q
    exact pointDerivative_global B C s q Y
  rw [derivativeEvaluation, eval, eval]
  rfl

end Geo0702
