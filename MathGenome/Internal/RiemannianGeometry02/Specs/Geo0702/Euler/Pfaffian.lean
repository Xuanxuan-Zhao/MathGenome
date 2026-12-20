import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Euler.ExteriorCalculus
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Frames
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Bundles
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! The polarized Pfaffian and the local Euler form with column curvature matrices. -/

set_option autoImplicit false
set_option linter.checkUnivs false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000

noncomputable section

namespace Specs.Geo0702.Euler.Pfaffian

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.AtlasData SmoothManifolds.ModelData SmoothManifolds.ExteriorData
  SmoothManifolds.DeRhamData
open Specs.Geo0702.Euler.ExteriorCalculus
open scoped BigOperators Topology

universe u v w

variable {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M}

/-- The exterior unit, as the smooth scalar function with constant value one. -/
def unitFormValue (S : SmoothManifold n a M) : smoothFormValue S 0 := by
  let K := (canonicalCalculusValue S).val
  refine ⟨SmoothManifolds.FormPullbackData.scalarField S (fun _ => 1),
    (K.mem_forms _ _).mpr ?_⟩
  apply (Geo06.DifferentialForms.scalar_smooth (cotangentValue S) (formBundleValue S 0) _).mpr
  have he : Specs.Geo06.DifferentialForms.scalarEquivValue S
      (SmoothManifolds.FormPullbackData.scalarField S (fun _ => 1)) = fun _ => 1 := by
    funext p
    exact (exteriorPower.zeroEquiv ℝ
      (Module.Dual ℝ (SmoothManifolds.TangentData.TangentSpace S p))).apply_symm_apply 1
  rw [he]
  exact fun p => SmoothManifolds.scalarContDiff_const (⊤ : ℕ∞) S.smoothStructure.val 1 p

/-- Ordered wedge of homogeneous forms, of possibly different degrees. -/
def wedgeProductValue : {m : ℕ} → (k : Fin m → ℕ) →
    ((i : Fin m) → smoothFormValue S (k i)) → smoothFormValue S (∑ i, k i)
  | 0, k, _ => cast (congrArg (smoothFormValue S) (by simp : 0 = ∑ i, k i)) (unitFormValue S)
  | m+1, k, ω => cast (congrArg (smoothFormValue S) (Fin.sum_univ_succ k).symm)
      (wedgeValue (ω 0) (wedgeProductValue (fun i : Fin m => k i.succ) (fun i => ω i.succ)))

def isSkewValue {k r : ℕ} (F : formMatrixValue S k (Fin r) (Fin r)) : Prop :=
  ∀ i j, F i j = -F j i

private def rowOfPair {m : ℕ} (i : Fin m) : Fin (2*m) := ⟨2*i.val, by omega⟩
private def columnOfPair {m : ℕ} (i : Fin m) : Fin (2*m) := ⟨2*i.val+1, by omega⟩

/-- The graded polarization, using the order of the slots for the wedge. -/
def polarizedPfaffianValue {m : ℕ} (k : Fin m → ℕ)
    (F : (i : Fin m) → formMatrixValue S (k i) (Fin (2*m)) (Fin (2*m))) :
    smoothFormValue S (∑ i, k i) :=
  ((2 : ℝ)^m * (m.factorial : ℝ))⁻¹ •
    ∑ σ : Equiv.Perm (Fin (2*m)), (↑(↑(Equiv.Perm.sign σ) : ℤ) : ℝ) •
      wedgeProductValue k (fun i => (F i) (σ (rowOfPair i)) (σ (columnOfPair i)))

/-- The Pfaffian of an even-rank skew matrix of curvature two-forms. -/
def pfaffianValue {m : ℕ} (F : formMatrixValue S 2 (Fin (2*m)) (Fin (2*m))) :
    smoothFormValue S (2*m) :=
  cast (congrArg (smoothFormValue S) (show (∑ _ : Fin m, 2) = 2*m by simp [Nat.mul_comm]))
    (polarizedPfaffianValue (fun _ : Fin m => 2) (fun _ => F))

/-- Form-valued second structure expression in the column convention. -/
def curvatureMatrixValue {r : ℕ} (A : formMatrixValue S 1 (Fin r) (Fin r)) :
    formMatrixValue S 2 (Fin r) (Fin r) :=
  Matrix.of (fun i j => exteriorDerivativeValue S 1 (A i j)) + matrixWedgeValue A A

/-- Euler differential form in a positive orthonormal frame. -/
def eulerFormValue {m : ℕ} (Ω : formMatrixValue S 2 (Fin (2*m)) (Fin (2*m))) :
    smoothFormValue S (2*m) :=
  ((2 * Real.pi)^m)⁻¹ • pfaffianValue Ω

section Connection
open _root_.SmoothManifolds.MapData SmoothManifolds.TangentData SmoothManifolds.BundleData
  SmoothManifolds.CovectorData SmoothManifolds.BundleOperationsData
open P202.ConnectionData

/-- The manifold of an actual open frame domain, with the induced smooth atlas. -/
def frameDomainValue (S : SmoothManifold n a M) (U : Set M) (hU : IsOpen U) :=
  _root_.Geo06.DeRhamComplex.openSubset S U hU

private def connectionCotangent (S : SmoothManifold n a M) : CotangentBundle S :=
  ⟨P202.MetricData.tangentStructure S, P202.MetricData.tangentRealization S, cotangentDual S⟩

variable {r : ℕ} {ι : Type v} {E : M → Type w}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
  {B : SmoothVectorBundle S r ι E} {U : Set M} {hU : IsOpen U}

private theorem localConnectionCovector_smooth (C : Connection B) (b : LocalFrame B U hU)
    (i j : Fin r) :
    let O := frameDomainValue S U hU
    let T := O.manifold
    IsOneForm (cotangentValue T) (fun p => (connectionForm C b p i j).comp
      (SmoothManifolds.differential T S Subtype.val O.smooth_inclusion p)) := by
  let O := frameDomainValue S U hU
  let T := O.manifold
  let D := connectionCotangent S
  let L := SmoothManifolds.differential T S Subtype.val O.smooth_inclusion
  let α : CovectorField S := SmoothManifolds.SectionExtension.totalSection
    (fun p : U => connectionForm C b p i j)
  letI : TopologicalSpace (Bundle.TotalSpace (Euclidean n) (CotangentFiber T)) :=
    (cotangentSpace (cotangentValue T)).topology
  change IsSmoothMap T (cotangentSpace (cotangentValue T)).bundle.totalManifold
    (fun p : U => (⟨p, (connectionForm C b p i j).comp (L p)⟩ :
      Bundle.TotalSpace (Euclidean n) (CotangentFiber T)))
  intro p
  have hα := P202.Geometry.ConnectionForms.connectionForm_smooth B C hU b i j
  obtain ⟨s, hs⟩ := P202.Geometry.ConnectionForms.exists_section_representative
    (cotangentBundle S) U hU α hα p.val p.property
  have hβ := SmoothManifolds.Covectors.pullback_smooth S T D (cotangentValue T)
    Subtype.val O.smooth_inclusion L
    (SmoothManifolds.differential_spec T S Subtype.val O.smooth_inclusion) s.val s.property
  apply SmoothManifolds.manifoldContDiffAt_congr (hβ p)
  have hsp : ∀ᶠ q : U in 𝓝 p, s.val q.val = α q.val :=
    Filter.Tendsto.eventually continuous_subtype_val.continuousAt hs
  filter_upwards [hsp] with q hq
  change s.val q.val = SmoothManifolds.SectionExtension.totalSection
    (E := fun p => Module.Dual ℝ (TangentSpace S p)) (fun z : U => connectionForm C b z i j) q.val at hq
  rw [SmoothManifolds.SectionExtension.totalSection_of_mem _ _ q.property] at hq
  change (⟨q, (s.val q.val).comp (L q)⟩ : Bundle.TotalSpace (Euclidean n)
    (CotangentFiber T)) = ⟨q, (connectionForm C b q i j).comp (L q)⟩
  rw [hq]

/-- Matrix of smooth one-forms on the open domain of the frame. Column j
consists of the coefficients of the covariant derivative of frame member j. -/
def connectionMatrixValue (C : Connection B) (b : LocalFrame B U hU) :
    formMatrixValue (frameDomainValue S U hU).manifold 1 (Fin r) (Fin r) :=
  let O := frameDomainValue S U hU
  let T := O.manifold
  Matrix.of fun i j => ⟨fun p =>
    (exteriorPower.oneEquiv ℝ (CotangentFiber T p)).symm
      ((connectionForm C b p i j).comp
        (SmoothManifolds.differential T S Subtype.val O.smooth_inclusion p)),
    ((canonicalCalculusValue T).val.mem_forms _ _).mpr
      (SmoothManifolds.ExteriorDerivativeResults.oneForm_isForm (cotangentValue T)
        (formBundleValue T 1) _ (localConnectionCovector_smooth C b i j))⟩

abbrev frameDomainType := type_of% @frameDomainValue
abbrev connectionMatrixType := type_of% @connectionMatrixValue

end Connection

section Orthonormal
open _root_.SmoothManifolds.TangentData _root_.SmoothManifolds.BundleData
  _root_.SmoothManifolds.CovectorData _root_.SmoothManifolds.BundleOperationsData
  _root_.SmoothManifolds.BundleMetricData
open P202.ConnectionData
open _root_.Geo0702.FrameData (BundleOrientation)
open _root_.Geo0702.BundleData (IsMetricCompatible)

variable {r : ℕ} {ι : Type v} {E : M → Type u}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
  {B : SmoothVectorBundle S r ι E} {U : Set M} {hU : IsOpen U}

/-- A positive orthonormal local frame for the metric and the given bundle
orientation. -/
def isPositiveOrthonormalValue (g : SmoothFiberMetric B) (o : BundleOrientation B)
    (b : LocalFrame B U hU) : Prop :=
  ∀ p : U, (∀ i j, g.form p.val (b.basis p i) (b.basis p j) =
    if i = j then 1 else 0) ∧ (b.basis p).orientation = o.fiber p.val

/-- The local Euler form for a metric connection in a positive orthonormal frame. -/
def localEulerFormValue {m : ℕ} {ι : Type v} {E : M → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean (2*m)) E)]
    {B : SmoothVectorBundle S (2*m) ι E} (_hm : 0 < m)
    (g : SmoothFiberMetric B) (o : BundleOrientation B)
    (C : Connection B) (_hC : IsMetricCompatible C g.form)
    (b : LocalFrame B U hU) (_hb : isPositiveOrthonormalValue g o b) :
    smoothFormValue (frameDomainValue S U hU).manifold (2*m) :=
  eulerFormValue (curvatureMatrixValue (connectionMatrixValue C b))

/-- Evaluation agrees with the metric column formula on every tangent vector
of the frame domain, identified in the ambient manifold by inclusion. -/
def connectionMatrix_applyType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {r : ℕ} {ι : Type v} {E : M → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
    {B : SmoothVectorBundle S r ι E} {U : Set M} {hU : IsOpen U},
  ∀ (g : SmoothFiberMetric B) (o : BundleOrientation B)
    (C : Connection B) (b : LocalFrame B U hU), isPositiveOrthonormalValue g o b →
    ∀ (p : U) (i j : Fin r)
      (X : TangentSpace (frameDomainValue S U hU).manifold p),
    let O := frameDomainValue S U hU
    let T := O.manifold
    (exteriorPower.oneEquiv ℝ (CotangentFiber T p)
      ((connectionMatrixValue C b i j).val p)) X =
      g.form p.val
        (pointDerivative C (SmoothManifolds.SectionExtension.totalSection (b.section_ j)) p.val
          (SmoothManifolds.differential T S Subtype.val O.smooth_inclusion p X))
        (b.basis p i)

/-- Compatibility yields a skew matrix of connection one-forms. -/
def connectionMatrix_skewType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {r : ℕ} {ι : Type v} {E : M → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
    {B : SmoothVectorBundle S r ι E} {U : Set M} {hU : IsOpen U},
  ∀ (g : SmoothFiberMetric B) (o : BundleOrientation B) (C : Connection B),
    IsMetricCompatible C g.form → ∀ (b : LocalFrame B U hU),
    isPositiveOrthonormalValue g o b → isSkewValue (connectionMatrixValue C b)

abbrev isPositiveOrthonormalType := type_of% @isPositiveOrthonormalValue
abbrev localEulerFormType := type_of% @localEulerFormValue

end Orthonormal

abbrev unitFormType := type_of% @unitFormValue
abbrev wedgeProductType := type_of% @wedgeProductValue
abbrev isSkewType := type_of% @isSkewValue
abbrev polarizedPfaffianType := type_of% @polarizedPfaffianValue
abbrev pfaffianType := type_of% @pfaffianValue
abbrev curvatureMatrixType := type_of% @curvatureMatrixValue
abbrev eulerFormType := type_of% @eulerFormValue

/-- The curvature matrix of a skew connection matrix is skew. -/
def curvatureMatrix_skewType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M},
  ∀ {r : ℕ} (A : formMatrixValue S 1 (Fin r) (Fin r)), isSkewValue A →
    isSkewValue (curvatureMatrixValue A)

/-- In rank two, the connection form for the first frame vector is the
lower-left entry. The upper-right curvature entry is its negative derivative. -/
def curvatureMatrix_rankTwoType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M},
  ∀ (A : formMatrixValue S 1 (Fin 2) (Fin 2)), isSkewValue A →
    curvatureMatrixValue A 0 1 = -exteriorDerivativeValue S 1 (A 1 0)

end Specs.Geo0702.Euler.Pfaffian
