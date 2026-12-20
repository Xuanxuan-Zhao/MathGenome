import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Euler.PfaffianAlgebra
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.DeRhamCoverExactSequence

/-! Actual open-domain frame comparison and gluing of Euler forms. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

noncomputable section

namespace Specs.Geo0702.Euler.EulerFrameComparison

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.MapData _root_.SmoothManifolds.ModelData
  _root_.SmoothManifolds.DeRhamData _root_.SmoothManifolds.ExteriorData _root_.SmoothManifolds.MayerVietorisData
  _root_.SmoothManifolds.BundleOperationsData _root_.SmoothManifolds.CovectorData _root_.SmoothManifolds.BundleData
  _root_.SmoothManifolds.TangentData _root_.SmoothManifolds.BundleMetricData _root_.SmoothManifolds.ExteriorDerivativeData
open Specs.Geo06.DeRhamComplex (OpenSubset)
open _root_.Geo06.DeRhamCoverExactSequence (openFieldEquiv)
open Specs.Geo0702.Euler.ExteriorCalculus Specs.Geo0702.Euler.Pfaffian
open Specs.Geo0702.Euler.PfaffianAlgebra (SquareForms matrixDValue valueAt)
open _root_.Geo0702.FrameData (BundleOrientation)
open _root_.Geo0702.BundleData (IsMetricCompatible)
open P202.ConnectionData
open scoped BigOperators

universe u v

variable {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M}

def ambientFieldValue {U : TopologicalSpace.Opens M} (O : OpenSubset S U U.isOpen)
    {k : ℕ} (ω : smoothFormValue O.manifold k) : RestrictedField S U k :=
  (openFieldEquiv O (cotangentValue S) (cotangentValue O.manifold) k).symm ω.val

abbrev ambientFieldType := type_of% @ambientFieldValue

def ambientField_pullbackType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M}
    {U : TopologicalSpace.Opens M} (O : OpenSubset S U U.isOpen)
    {k : ℕ} (ω : smoothFormValue S k),
    ambientFieldValue O (pullbackValue Subtype.val O.smooth_inclusion k ω) = fun p : U => ω.val p.val

def glue_formsType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M}
    {I : Type v} (U : I → TopologicalSpace.Opens M)
    (O : ∀ i, OpenSubset S (U i) (U i).isOpen) (_cover : ∀ p : M, ∃ i, p ∈ U i)
    {k : ℕ} (ω : ∀ i, smoothFormValue (O i).manifold k)
    (_compat : ∀ (i j : I) (p : M) (hi : p ∈ U i) (hj : p ∈ U j),
      ambientFieldValue (O i) (ω i) ⟨p, hi⟩ = ambientFieldValue (O j) (ω j) ⟨p, hj⟩),
    ∃! α : smoothFormValue S k,
      ∀ i, pullbackValue Subtype.val (O i).smooth_inclusion k α = ω i

def pullback_comp_equalityType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M}
    {n₁ n₂ : ℕ} {a₁ a₂ : ModelKind}
    {N P : Type u} [TopologicalSpace N] [TopologicalSpace P]
    {T : SmoothManifold n₁ a₁ N} {D : SmoothManifold n₂ a₂ P}
    (f : M → N) (g : N → P) (hf : IsSmoothMap S T f) (hg : IsSmoothMap T D g)
    (hgf : IsSmoothMap S D (g ∘ f)) (k : ℕ) (ω : smoothFormValue D k),
    pullbackValue f hf k (pullbackValue g hg k ω) = pullbackValue (g ∘ f) hgf k ω

def inclusValue {U V : Set M} (h : U ⊆ V) (p : U) : V := ⟨p.val, h p.property⟩

abbrev inclusType := type_of% @inclusValue

theorem inclusSmooth {U V : Set M} (hU : IsOpen U) (hV : IsOpen V) (h : U ⊆ V) :
    IsSmoothMap (frameDomainValue S U hU).manifold (frameDomainValue S V hV).manifold
      (inclusValue h) :=
  _root_.Geo06.DeRhamCoverExactSequence.open_subset_map_smooth
    (U := ⟨U,hU⟩) (V := ⟨V,hV⟩) (frameDomainValue S U hU) (frameDomainValue S V hV)
    id (_root_.SmoothManifolds.manifoldContDiff_id _ _ S.smoothStructure.property.1) h

def inclus_smoothType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {U V : Set M} (hU : IsOpen U) (hV : IsOpen V) (h : U ⊆ V),
    IsSmoothMap (frameDomainValue S U hU).manifold (frameDomainValue S V hV).manifold
      (inclusValue h)

def inclus_differentialType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M}
    {U V : Set M} (hU : IsOpen U) (hV : IsOpen V) (h : U ⊆ V)
    (p : U),
    let R := frameDomainValue S U hU
    let O := frameDomainValue S V hV
    (_root_.SmoothManifolds.differential O.manifold S Subtype.val O.smooth_inclusion (inclusValue h p)).comp
      (_root_.SmoothManifolds.differential R.manifold O.manifold (inclusValue h) (inclusSmooth hU hV h) p) =
      _root_.SmoothManifolds.differential R.manifold S Subtype.val R.smooth_inclusion p

section Restriction

variable {r : ℕ} {ι : Type v} {E : M → Type u}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
  {B : SmoothVectorBundle S r ι E}

def connectionMatrix_restrictType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {r : ℕ} {ι : Type v} {E : M → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
    {B : SmoothVectorBundle S r ι E}
    {U V : Set M} (hU : IsOpen U) (hV : IsOpen V)
    (h : U ⊆ V) (C : Connection B) (e : LocalFrame B V hV),
    Matrix.of (fun i j => pullbackValue (inclusValue h) (inclusSmooth hU hV h) 1
      (connectionMatrixValue C e i j)) =
      connectionMatrixValue C (restrictFrame (hU := hU) e h)

end Restriction

def scalarFormValue {T : SmoothManifold n a M} (f : M → ℝ)
    (hf : _root_.SmoothManifolds.PartitionData.ScalarSmooth T.smoothStructure.val f) :
    smoothFormValue T 0 :=
  ⟨_root_.SmoothManifolds.FormPullbackData.scalarField T f,
    ((canonicalCalculusValue T).val.mem_forms _ _).mpr
      (_root_.SmoothManifolds.ExteriorDerivativeResults.scalarField_form (cotangentValue T)
        (formBundleValue T 0) f hf)⟩

section Gauge

variable {r : ℕ} {ι : Type v} {E : M → Type u}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
  {B : SmoothVectorBundle S r ι E}

variable {U : Set M} {hU : IsOpen U}

/-- Smoothness of the actual entries of the matrix expressing the second frame in the first. -/
def SmoothTransition (e e' : LocalFrame B U hU) : Prop :=
  ∀ i j : Fin r,
    _root_.SmoothManifolds.PartitionData.ScalarSmooth (frameDomainValue S U hU).manifold.smoothStructure.val
      (fun p => localTransition e e' p i j)

def transition_smoothType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {r : ℕ} {ι : Type v} {E : M → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
    {B : SmoothVectorBundle S r ι E} {U : Set M} {hU : IsOpen U}
    (e e' : LocalFrame B U hU), SmoothTransition e e'

/-- The actual transition entries viewed as homogeneous forms of degree zero. -/
def transitionFormsValue (e e' : LocalFrame B U hU) (hs : SmoothTransition e e') :
    SquareForms (frameDomainValue S U hU).manifold r 0 :=
  Matrix.of fun i j => scalarFormValue (fun p => localTransition e e' p i j) (hs i j)

abbrev transitionFormsType := type_of% @transitionFormsValue

def transition_dFunctionType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {r : ℕ} {ι : Type v} {E : M → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
    {B : SmoothVectorBundle S r ι E} {U : Set M} {hU : IsOpen U}
    (e e' : LocalFrame B U hU) (hs : SmoothTransition e e') (p : U) (i j : Fin r)
    (v : TangentSpace (Specs.Geo0702.Euler.Pfaffian.frameDomainValue S U hU).manifold p),
    let O := Specs.Geo0702.Euler.Pfaffian.frameDomainValue S U hU
    dFunction O.manifold (fun q => localTransition e e' q i j) (hs i j) p v =
      localTransitionDerivative e e' p
        (_root_.SmoothManifolds.differential O.manifold S Subtype.val O.smooth_inclusion p v) i j

def gaugeFormsType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {r : ℕ} {ι : Type v} {E : M → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
    {B : SmoothVectorBundle S r ι E} {U : Set M} {hU : IsOpen U}
    (C : Connection B) (e e' : LocalFrame B U hU) (hs : SmoothTransition e e'),
    matrixWedgeValue (connectionMatrixValue C e) (transitionFormsValue e e' hs) +
      matrixDValue (transitionFormsValue e e' hs) =
      matrixWedgeValue (transitionFormsValue e e' hs) (connectionMatrixValue C e')

def transition_orthogonalType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {r : ℕ} {ι : Type v} {E : M → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
    {B : SmoothVectorBundle S r ι E} {U : Set M} {hU : IsOpen U}
    (g : SmoothFiberMetric B) (o : BundleOrientation B)
    (e e' : LocalFrame B U hU)
    (_he : isPositiveOrthonormalValue g o e) (_he' : isPositiveOrthonormalValue g o e') (p : U),
    (localTransition e e' p).transpose * localTransition e e' p = 1 ∧
      (localTransition e e' p).det = 1

def curvature_local_conjugationType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {r : ℕ} {ι : Type v} {E : M → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
    {B : SmoothVectorBundle S r ι E} {U : Set M} {hU : IsOpen U}
    (g : SmoothFiberMetric B) (o : BundleOrientation B)
    (C : Connection B) (e e' : LocalFrame B U hU)
    (_he : isPositiveOrthonormalValue g o e) (_he' : isPositiveOrthonormalValue g o e') (p : U)
    (i j : Fin r),
    valueAt p (curvatureMatrixValue (connectionMatrixValue C e') i j) =
      ∑ x, ∑ y, (localTransition e e' p x i * localTransition e e' p y j) •
        valueAt p (curvatureMatrixValue (connectionMatrixValue C e) x y)

end Gauge

section Euler

variable {m : ℕ} {ι : Type v} {E : M → Type u}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean (2*m)) E)]
  {B : SmoothVectorBundle S (2*m) ι E}

def localEuler_same_domainType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {m : ℕ} {ι : Type v} {E : M → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean (2*m)) E)]
    {B : SmoothVectorBundle S (2*m) ι E}
    {U : Set M} {hU : IsOpen U}
    (hm : 0 < m) (g : SmoothFiberMetric B) (o : BundleOrientation B)
    (C : Connection B) (hC : IsMetricCompatible C g.form)
    (e e' : LocalFrame B U hU) (he : isPositiveOrthonormalValue g o e)
    (he' : isPositiveOrthonormalValue g o e'),
    localEulerFormValue hm g o C hC e he = localEulerFormValue hm g o C hC e' he'

def localEuler_restrictType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {m : ℕ} {ι : Type v} {E : M → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean (2*m)) E)]
    {B : SmoothVectorBundle S (2*m) ι E}
    {U V : Set M} (hU : IsOpen U) (hV : IsOpen V) (h : U ⊆ V)
    (hm : 0 < m) (g : SmoothFiberMetric B) (o : BundleOrientation B)
    (C : Connection B) (hC : IsMetricCompatible C g.form)
    (e : LocalFrame B V hV) (he : isPositiveOrthonormalValue g o e),
    pullbackValue (inclusValue h) (inclusSmooth hU hV h) (2*m) (localEulerFormValue hm g o C hC e he) =
      localEulerFormValue hm g o C hC (restrictFrame (hU := hU) e h) (fun p => he (inclusValue h p))

end Euler

end Specs.Geo0702.Euler.EulerFrameComparison
