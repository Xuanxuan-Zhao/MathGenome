import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.BundleCalculus

/-! Curvature of a connection on a smooth real or realified complex bundle. -/

noncomputable section

namespace Specs.Geo0702.Core.BundleCurvature

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.TangentData
  _root_.SmoothManifolds.BundleData _root_.SmoothManifolds.FrameData _root_.SmoothManifolds.SectionExtensionData
  _root_.P202.ConnectionData _root_.P202.MetricData _root_.P202.TorsionMetricData

universe u v w

variable {n r k : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M} {ι : Type v} {E : M → Type w}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]

/-- An alternating, endomorphism-valued tensor. Smoothness is tested on
smooth sections of the three input bundles. -/
structure Tensor (B : SmoothVectorBundle S r ι E) where
  val : (p : M) → TangentSpace S p →ₗ[ℝ] TangentSpace S p →ₗ[ℝ] E p →ₗ[ℝ] E p
  alternating : ∀ p x z, val p x x z = 0
  smooth : ∀ (X Y : Field S) (s : Section B),
    SmoothSection B (fun p => val p (X.val p) (Y.val p) (s.val p))

variable
  {B : SmoothVectorBundle S r ι E}

def Represents (C : Connection B) (R : Tensor B) : Prop :=
  ∀ (X Y : Field S) (s : Section B) (p : M),
    R.val p (X.val p) (Y.val p) (s.val p) = (_root_.Geo0702.BundleData.bundleCurvature C X Y s).val p

def tensor_exists_uniqueType : Prop :=
  ∀ {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {ι : Type v} {E : M → Type w}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
    {B : SmoothVectorBundle S r ι E} (C : Connection B),
    ∃! R : Tensor B, Represents C R

/-- The evaluated exterior derivative of an entry of the connection form
is X(A(Y)) - Y(A(X)) - A([X,Y]). Totalization only supplies scalar germ
representatives on the open frame domain. The sum is the matrix wedge. -/
def FrameFormula (C : Connection B) (R : Tensor B) : Prop :=
  ∀ {U : Set M} {hU : IsOpen U} (b : LocalFrame B U hU)
    (X Y : Field S) (p : U) (i j : Fin r),
    let A := connectionForm C b
    let AX := fun q : U => A q i j (X.val q.val)
    let AY := fun q : U => A q i j (Y.val q.val)
    (b.basis p).equivFun (R.val p.val (X.val p.val) (Y.val p.val) (b.basis p j)) i =
      scalarDerivative S (totalize AY) p.val (X.val p.val) -
        scalarDerivative S (totalize AX) p.val (Y.val p.val) -
        A p i j ((bracket X Y).val p.val) +
        ∑ l, (A p i l (X.val p.val) * A p l j (Y.val p.val) -
          A p i l (Y.val p.val) * A p l j (X.val p.val))

def frame_formulaType : Prop :=
  ∀ {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {ι : Type v} {E : M → Type w}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
    {B : SmoothVectorBundle S r ι E} (C : Connection B) (R : Tensor B),
    Represents C R → FrameFormula C R

def skew_adjointType : Prop :=
  ∀ {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {ι : Type v} {E : M → Type w}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
    {B : SmoothVectorBundle S r ι E} (C : Connection B) (R : Tensor B),
    Represents C R →
    ∀ (g : (p : M) → LinearMap.BilinForm ℝ (E p)),
      (∀ (s t : Section B), (fun p => g p (s.val p) (t.val p)) ∈ _root_.SmoothManifolds.globalSmoothAlgebra S) →
      _root_.Geo0702.BundleData.IsMetricCompatible C g →
      ∀ (p : M) (x y : TangentSpace S p) (s t : E p),
        g p (R.val p x y s) t + g p s (R.val p x y t) = 0

def complex_linearType : Prop :=
  ∀ {n k : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {ι : Type v} {E : M → Type w}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean (k + k)) E)]
    {B : SmoothVectorBundle S (k + k) ι E} (J : _root_.Geo0702.BundleData.ComplexStructure B)
    (C : Connection B) (R : Tensor B),
    Represents C R → _root_.Geo0702.BundleData.IsComplexConnection J C →
    (∀ (p : M) (x y : TangentSpace S p) (s : E p),
      R.val p x y (J.mulI p s) = J.mulI p (R.val p x y s)) ∧ FrameFormula C R

def hermitian_skew_adjointType : Prop :=
  ∀ {n k : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {ι : Type v} {E : M → Type w}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean (k + k)) E)]
    {B : SmoothVectorBundle S (k + k) ι E} {J : _root_.Geo0702.BundleData.ComplexStructure B}
    (C : Connection B) (R : Tensor B),
    Represents C R →
    ∀ (g : _root_.Geo0702.BundleData.HermitianMetric J), _root_.Geo0702.BundleData.IsHermitianConnection J g C →
      ∀ (p : M) (x y : TangentSpace S p) (s t : E p),
        g.form p (R.val p x y s) t + g.form p s (R.val p x y t) = 0

def tangent_representsType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} (C : Connection (tangentBundle S))
    (R : Tensor (tangentBundle S)) (T : _root_.P202.CurvatureData.CurvatureTensor S),
    Represents C R →
    (P202.CurvatureData.RepresentsCurvature C T ↔ T.val = R.val)

end Specs.Geo0702.Core.BundleCurvature
