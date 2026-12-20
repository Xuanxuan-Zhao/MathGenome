import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Metric
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.RicciScalarBianchi

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.checkUnivs false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open SmoothManifolds (ModelKind)
open SmoothManifolds.AtlasData SmoothManifolds.TangentData
  SmoothManifolds.BundleData SmoothManifolds.BundleMetricData
open P202.ConnectionData P202.MetricData
open P202.RicciData (IsOrthonormalBasis)
open P202.Geometry.CurvatureAlgebra (fieldLift)
open P202.Geometry.ConnectionForms (pointDerivative_global section_ext section_add_apply
  section_neg_apply section_smul_apply)
open SmoothManifolds.SectionExtensionData (SmoothSection)
open P202.Geometry.RicciScalarBianchi (exists_orthonormal_basis)

namespace Geo0702.RoughData

universe u v w z

variable {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M} {ι : Type v} {E : M → Type w}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (Bundle.TotalSpace (SmoothManifolds.ModelData.Euclidean r) E)]
  {B : SmoothVectorBundle S r ι E}

/-- An E-valued one-form, in the linear-map realization of the tensor product.
Smoothness is tested by evaluation on smooth fields, as for P202 curvature tensors. -/
structure BundleOneForm (B : SmoothVectorBundle S r ι E) where
  val : (p : M) → TangentSpace S p →ₗ[ℝ] E p
  smooth : ∀ Y : Field S, SmoothSection B (fun p => val p (Y.val p))

/-- An E-valued covariant two-tensor, with the derivative slot first. -/
structure BundleTwoTensor (B : SmoothVectorBundle S r ι E) where
  val : (p : M) → TangentSpace S p →ₗ[ℝ] TangentSpace S p →ₗ[ℝ] E p
  smooth : ∀ X Y : Field S, SmoothSection B (fun p => val p (X.val p) (Y.val p))

def BundleOneForm.evaluate (T : BundleOneForm B) (Y : Field S) : Section B :=
  ⟨fun p => T.val p (Y.val p), T.smooth Y⟩

@[simp] theorem evaluate_apply (T : BundleOneForm B) (Y : Field S) (p : M) :
    (T.evaluate Y).val p = T.val p (Y.val p) := rfl

/-- The first covariant derivative of a smooth section as a smooth one-form. -/
def sectionDerivative (C : Connection B) (s : Section B) : BundleOneForm B where
  val p := pointDerivative C s.val p
  smooth Y := by
    have h : SmoothSection B (C.cov Y s).val := (C.cov Y s).property
    simpa only [pointDerivative_global B C] using h

/-- Differentiate evaluation and subtract the contribution of the tangent slot. -/
def derivativeEvaluation (L : Connection (tangentBundle S)) (C : Connection B)
    (T : BundleOneForm B) (X Y : Field S) : Section B :=
  C.cov X (T.evaluate Y) - T.evaluate (L.cov X Y)

private theorem eval_add (T : BundleOneForm B) (Y Z : Field S) :
    T.evaluate (Y + Z) = T.evaluate Y + T.evaluate Z := by
  apply section_ext
  intro p
  simp only [evaluate_apply, section_add_apply, map_add]

private theorem eval_smul (T : BundleOneForm B) (c : ℝ) (Y : Field S) :
    T.evaluate (c • Y) = c • T.evaluate Y := by
  apply section_ext
  intro p
  simp only [evaluate_apply, section_smul_apply, map_smul]

def BundleOneForm.evaluateLinear (T : BundleOneForm B) : Field S →ₗ[ℝ] Section B where
  toFun := T.evaluate
  map_add' := eval_add T
  map_smul' := eval_smul T

def derivativeEvaluationLinear (L : Connection (tangentBundle S)) (C : Connection B)
    (T : BundleOneForm B) : Field S →ₗ[ℝ] Field S →ₗ[ℝ] Section B :=
  LinearMap.mk₂ ℝ (derivativeEvaluation L C T)
    (by intros; simp only [derivativeEvaluation, map_add, LinearMap.add_apply, eval_add,
          add_sub_add_comm])
    (by intros; simp only [derivativeEvaluation, map_smul, LinearMap.smul_apply, eval_smul,
          smul_sub])
    (by intros; simp only [derivativeEvaluation, map_add, eval_add, add_sub_add_comm])
    (by intros; simp only [derivativeEvaluation, map_smul, eval_smul, smul_sub])

@[simp] theorem derivativeEvaluationLinear_apply (L : Connection (tangentBundle S))
    (C : Connection B) (T : BundleOneForm B) (X Y : Field S) :
    derivativeEvaluationLinear L C T X Y = derivativeEvaluation L C T X Y := rfl

/-- The fiberwise derivative uses linear extensions of tangent vectors.
The evaluation theorem states its intrinsic Leibniz rule for arbitrary fields. -/
def derivativeAt (L : Connection (tangentBundle S)) (C : Connection B)
    (T : BundleOneForm B) (p : M) :
    TangentSpace S p →ₗ[ℝ] TangentSpace S p →ₗ[ℝ] E p :=
  ((derivativeEvaluationLinear L C T).compl₁₂ (fieldLift (S := S) p)
    (fieldLift (S := S) p)).compr₂ (P202.Geometry.InducedConnections.sectionEvaluation B p)

@[simp] theorem derivativeAt_apply (L : Connection (tangentBundle S)) (C : Connection B)
    (T : BundleOneForm B) (p : M) (x y : TangentSpace S p) :
    derivativeAt L C T p x y =
      (derivativeEvaluation L C T (fieldLift (S := S) p x) (fieldLift (S := S) p y)).val p := rfl

def DerivativeRule (L : Connection (tangentBundle S)) (C : Connection B)
    (T : BundleOneForm B) (D : BundleTwoTensor B) : Prop :=
  ∀ (p : M) (X Y : Field S), D.val p (X.val p) (Y.val p) =
    (derivativeEvaluation L C T X Y).val p

/-- Trace of an arbitrary vector-valued bilinear map in the base metric. -/
def metricTrace (g : RiemannianMetric S) (p : M)
    {W : Type z} [AddCommGroup W] [Module ℝ W]
    (A : TangentSpace S p →ₗ[ℝ] TangentSpace S p →ₗ[ℝ] W) : W :=
  let b := Classical.choose (exists_orthonormal_basis g p)
  ∑ i, A (b i) (b i)

/-- Fiberwise product of E-valued one-forms induced by the two metrics. -/
def oneFormPairing (g : RiemannianMetric S) (h : SmoothFiberMetric B)
    (p : M) (T U : TangentSpace S p →ₗ[ℝ] E p) : ℝ :=
  P202.ScalarData.metricTrace g p ((h.form p).compl₁₂ T U)

/-- The negative metric trace, with the sign of the formal adjoint. -/
def connectionCodifferential (g : RiemannianMetric S) (L : Connection (tangentBundle S))
    (C : Connection B) (T : BundleOneForm B) (p : M) : E p :=
  -metricTrace g p (derivativeAt L C T p)

/-- The connection Laplacian is the codifferential of the covariant derivative. -/
def roughLaplacian (g : RiemannianMetric S) (L : Connection (tangentBundle S))
    (C : Connection B) (s : Section B) (p : M) : E p :=
  connectionCodifferential g L C (sectionDerivative C s) p

end Geo0702.RoughData

namespace Specs.Geo0702.Core.RoughOperator

open _root_.Geo0702.RoughData

universe u v w z

abbrev BundleOneFormType := type_of% (@BundleOneForm.{u, v, w})
abbrev bundleOneFormValue : BundleOneFormType.{u, v, w} := @BundleOneForm
abbrev BundleTwoTensorType := type_of% (@BundleTwoTensor.{u, v, w})
abbrev bundleTwoTensorValue : BundleTwoTensorType.{u, v, w} := @BundleTwoTensor
abbrev SectionDerivativeType := type_of% (@sectionDerivative.{u, v, w})
def sectionDerivativeValue : SectionDerivativeType.{u, v, w} := @sectionDerivative
abbrev DerivativeAtType := type_of% (@derivativeAt.{u, v, w})
def derivativeAtValue : DerivativeAtType.{u, v, w} := @derivativeAt
abbrev MetricTraceType := type_of% (@metricTrace.{u, z})
def metricTraceValue : MetricTraceType.{u, z} := @metricTrace
abbrev OneFormPairingType := type_of% (@oneFormPairing.{u, v, w})
def oneFormPairingValue : OneFormPairingType.{u, v, w} := @oneFormPairing
abbrev ConnectionCodifferentialType := type_of% (@connectionCodifferential.{u, v, w})
def connectionCodifferentialValue : ConnectionCodifferentialType.{u, v, w} :=
  @connectionCodifferential
abbrev RoughLaplacianType := type_of% (@roughLaplacian.{u, v, w})
def roughLaplacianValue : RoughLaplacianType.{u, v, w} := @roughLaplacian

variable {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M} {ι : Type v} {E : M → Type w}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (Bundle.TotalSpace (SmoothManifolds.ModelData.Euclidean r) E)]
  {B : SmoothVectorBundle S r ι E}

def DerivativeAtRule (L : Connection (tangentBundle S)) (C : Connection B)
    (T : BundleOneForm B) : Prop :=
  ∀ (p : M) (X Y : Field S), derivativeAt L C T p (X.val p) (Y.val p) =
    (derivativeEvaluation L C T X Y).val p

def InducedDerivative (L : Connection (tangentBundle S)) (C : Connection B)
    (T : BundleOneForm B) : Prop :=
  ∃! D : BundleTwoTensor B, DerivativeRule L C T D

def MetricTraceOrthonormal (g : RiemannianMetric S) (p : M)
    {W : Type z} [AddCommGroup W] [Module ℝ W]
    (A : TangentSpace S p →ₗ[ℝ] TangentSpace S p →ₗ[ℝ] W)
    (b : Module.Basis (Fin n) ℝ (TangentSpace S p)) : Prop :=
  IsOrthonormalBasis g p b → metricTrace g p A = ∑ i, A (b i) (b i)

def RoughLaplacianFrame (g : RiemannianMetric S) (L : Connection (tangentBundle S))
    (C : Connection B) (s : Section B) (p : M)
    (b : Module.Basis (Fin n) ℝ (TangentSpace S p)) (e : Fin n → Field S) : Prop :=
  IsOrthonormalBasis g p b → (∀ i, (e i).val p = b i) →
    roughLaplacian g L C s p =
      -∑ i, ((C.cov (e i) (C.cov (e i) s)).val p - (C.cov (L.cov (e i) (e i)) s).val p)

def DerivativeAtRuleType : Prop :=
  ∀ {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {ι : Type v} {E : M → Type w}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (SmoothManifolds.ModelData.Euclidean r) E)]
    {B : SmoothVectorBundle S r ι E}
    (L : Connection (tangentBundle S)) (C : Connection B) (T : BundleOneForm B),
    DerivativeAtRule L C T

def InducedDerivativeType : Prop :=
  ∀ {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {ι : Type v} {E : M → Type w}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (SmoothManifolds.ModelData.Euclidean r) E)]
    {B : SmoothVectorBundle S r ι E}
    (L : Connection (tangentBundle S)) (C : Connection B) (T : BundleOneForm B),
    InducedDerivative L C T

def RoughLaplacianFrameType : Prop :=
  ∀ {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {ι : Type v} {E : M → Type w}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (SmoothManifolds.ModelData.Euclidean r) E)]
    {B : SmoothVectorBundle S r ι E}
    (g : RiemannianMetric S) (L : Connection (tangentBundle S)) (C : Connection B)
    (s : Section B) (p : M) (b : Module.Basis (Fin n) ℝ (TangentSpace S p))
    (e : Fin n → Field S), RoughLaplacianFrame g L C s p b e


def MetricTraceOrthonormalType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} (g : RiemannianMetric S) (p : M)
    {W : Type z} [AddCommGroup W] [Module ℝ W]
    (A : TangentSpace S p →ₗ[ℝ] TangentSpace S p →ₗ[ℝ] W)
    (b : Module.Basis (Fin n) ℝ (TangentSpace S p)), MetricTraceOrthonormal g p A b

end Specs.Geo0702.Core.RoughOperator
