import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.TransportLaws

set_option autoImplicit false

namespace Specs.Geo0702.Core.Transport

open Set Filter
open scoped Topology ContDiff
open _root_.Geo0702 (PiecewiseSmoothPath)
open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
open _root_.SmoothManifolds.BundleData _root_.SmoothManifolds.BundleMetricData
open _root_.SmoothManifolds.PathIntegrationData (SmoothOnInterval)

universe u v w z

/-- Smoothness up to the indicated piece, by an ambient extension at the point. -/
def HasSmoothExtensionAt {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : X → Y) (D : Set X) (x : X) : Prop :=
  ∃ W : Set X, IsOpen W ∧ x ∈ W ∧
    ∃ F : X → Y, ContDiffOn ℝ ∞ F W ∧ F =ᶠ[𝓝[D] x] f

section Family
variable {n : ℕ} {kind : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n kind M} {a b : ℝ}
  {P : Type z} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Test a family in every base chart on a fixed closed time piece.
Clamping only supplies values outside the original path interval. -/
def SmoothFamilyPiece (γ : P → PiecewiseSmoothPath S a b)
    (U : Set P) (l h : ℝ) : Prop :=
  ∀ p ∈ U, ∀ t ∈ Icc l h, ∀ e ∈ S.smoothStructure.val,
    IccExtend (γ p).ordered (γ p).toFun t ∈ e.source →
      HasSmoothExtensionAt
        (fun q : P × ℝ => (e (IccExtend (γ q.1).ordered (γ q.1).toFun q.2)).val)
        (U ×ˢ Icc l h) (p, t)

end Family

section Transport

variable {n r : ℕ} {kind : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n kind M} {ι : Type v} {E : M → Type w}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
  {B : SmoothVectorBundle S r ι E}

/-- Allow a common subdivision with repeated nodes, including the point interval.
The starting time is fixed and can lie anywhere in the path interval. -/
def SmoothTransportOnBundle (B : SmoothVectorBundle S r ι E) : Prop :=
  ∀ {P : Type z} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {a b : ℝ} (C : Geo0702.BundleData.BundleConnection B)
    (γ : P → PiecewiseSmoothPath S a b) (U : Set P) (_ : IsOpen U)
    (_ : ContinuousOn (fun q : P × Icc a b => γ q.1 q.2) (U ×ˢ univ))
    {m : ℕ} (node : Fin (m + 2) → ℝ) (_ : Monotone node)
    (_ : node 0 = a) (_ : node (Fin.last (m + 1)) = b)
    (_ : ∀ i : Fin (m + 1), SmoothFamilyPiece γ U (node i.castSucc) (node i.succ))
    (s : Icc a b) (i : Fin (m + 1)) (j k : ι)
    (p : P) (_ : p ∈ U) (t : Icc a b) (_ : (t : ℝ) ∈ Icc (node i.castSucc) (node i.succ))
    (_ : γ p s ∈ B.baseSet j) (_ : γ p t ∈ B.baseSet k) (x : Euclidean r),
    HasSmoothExtensionAt
      (fun q : (P × ℝ) × Euclidean r =>
        let path := γ q.1.1
        let τ := projIcc a b path.ordered q.1.2
        ((B.trivialization k) ⟨path τ, TransportData.transportAtValue C path s τ
          ((B.trivialization j).symm (path s) q.2)⟩).2)
      ((U ×ˢ Icc (node i.castSucc) (node i.succ)) ×ˢ univ) ((p, (t : ℝ)), x)

/-- An ordered frame is smooth along the curve when its vectors have smooth
extensions in each local trivialization, including at the interval ends. -/
def SmoothFrameAlong {a b : ℝ} (γ : PiecewiseSmoothPath S a b)
    (f : (t : Icc a b) → Module.Basis (Fin r) ℝ (E (γ t))) : Prop :=
  ∀ (t : Icc a b) (k : ι), γ t ∈ B.baseSet k → ∀ j : Fin r,
    HasSmoothExtensionAt (fun v : ℝ =>
      let s := projIcc a b γ.ordered v
      ((B.trivialization k) ⟨γ s, f s j⟩).2) (Icc a b) (t : ℝ)

def ParallelFrameOnBundle (B : SmoothVectorBundle S r ι E) : Prop :=
  ∀ {a b : ℝ} (C : Geo0702.BundleData.BundleConnection B)
    (γ : PiecewiseSmoothPath S a b)
    (_ : SmoothOnInterval S (IccExtend γ.ordered γ.toFun) a b)
    (s : Icc a b) (e : Module.Basis (Fin r) ℝ (E (γ s))),
    ∃ f : (t : Icc a b) → Module.Basis (Fin r) ℝ (E (γ t)),
      f s = e ∧ SmoothFrameAlong (B := B) γ f ∧
      ∀ (t : Icc a b) (j : Fin r), f t j = TransportData.transportAtValue C γ s t (e j)

def OrthonormalFramePreservedOnBundle (B : SmoothVectorBundle S r ι E) : Prop :=
  ∀ {a b : ℝ} (C : Geo0702.BundleData.BundleConnection B)
    (g : SmoothFiberMetric B) (_ : Geo0702.BundleData.IsMetricCompatible C g.form)
    (γ : PiecewiseSmoothPath S a b) (s t : Icc a b)
    (e : Module.Basis (Fin r) ℝ (E (γ s))),
    (∀ i j : Fin r, g.form (γ s) (e i) (e j) = if i = j then 1 else 0) →
    ∀ i j : Fin r, g.form (γ t)
      (TransportData.transportAtValue C γ s t (e i))
      (TransportData.transportAtValue C γ s t (e j)) = if i = j then 1 else 0

end Transport

def SmoothTransportStatement : Prop :=
  ∀ {n r : ℕ} {kind : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n kind M} {ι : Type v} {E : M → Type w}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
    {B : SmoothVectorBundle S r ι E}, SmoothTransportOnBundle.{u,v,w,z} B

def ParallelFrameStatement : Prop :=
  ∀ {n r : ℕ} {kind : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n kind M} {ι : Type v} {E : M → Type w}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
    {B : SmoothVectorBundle S r ι E}, ParallelFrameOnBundle B

def OrthonormalFramePreservedStatement : Prop :=
  ∀ {n r : ℕ} {kind : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n kind M} {ι : Type v} {E : M → Type w}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
    {B : SmoothVectorBundle S r ι E}, OrthonormalFramePreservedOnBundle B

end Specs.Geo0702.Core.Transport
