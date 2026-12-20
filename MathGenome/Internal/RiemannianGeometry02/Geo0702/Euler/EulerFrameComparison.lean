import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Euler.EulerFrameComparison
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Euler.PfaffianLocalAlgebra
import Batteries.Tactic.OpenPrivate

/-! Restriction and frame change of the local Euler form, and smooth gluing. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

noncomputable section

namespace Geo0702.Euler.EulerFrameComparison

open Specs.Geo0702.Euler.EulerFrameComparison
open Geo0702.Euler.PfaffianLocalAlgebra (ExteriorAt evalForm eval_injective evalMatrix
  evalMatrix_apply evalMatrix_wedge eval_unit curvature_gauge_product eulerForm_invariant
  eulerForm_pullback curvature_pullback)
open scoped BigOperators

universe u v

open SmoothManifolds (ModelKind)
open SmoothManifolds.AtlasData

variable {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M}

open SmoothManifolds (ModelKind)
open SmoothManifolds.AtlasData SmoothManifolds.MapData SmoothManifolds.ModelData
  SmoothManifolds.DeRhamData SmoothManifolds.ExteriorData SmoothManifolds.MayerVietorisData
  SmoothManifolds.BundleOperationsData SmoothManifolds.CovectorData
open Specs.Geo0702.Euler.ExteriorCalculus
open _root_.Specs.Geo06.DeRhamComplex (OpenSubset)
open Geo06.DeRhamCoverExactSequence (openFieldEquiv)
open private openFieldEquiv_apply openFieldEquiv_smooth_reflect zeroExtend_at_open from MathGenome.Internal.SmoothManifoldCalculus.Geo06.DeRhamCoverExactSequence
open Filter
open scoped Topology


/-- Express a form on an open submanifold in the tangent fibers of the ambient manifold. -/
def ambientField {U : TopologicalSpace.Opens M} (O : OpenSubset S U U.isOpen)
    {k : ℕ} (ω : smoothFormValue O.manifold k) : RestrictedField S U k :=
  ambientFieldValue O ω

private theorem ambientField_smooth {U : TopologicalSpace.Opens M} (O : OpenSubset S U U.isOpen)
    {k : ℕ} (ω : smoothFormValue O.manifold k) :
    IsRestrictedForm (formBundleValue S k) U (ambientField O ω) := by
  apply openFieldEquiv_smooth_reflect (E := formBundleValue O.manifold) O
  unfold ambientField ambientFieldValue
  rw [LinearEquiv.apply_symm_apply]
  exact ((canonicalCalculusValue O.manifold).val.mem_forms _ _).mp ω.property

theorem ambientField_pullback {U : TopologicalSpace.Opens M} (O : OpenSubset S U U.isOpen)
    {k : ℕ} (ω : smoothFormValue S k) :
    ambientField O (pullbackValue Subtype.val O.smooth_inclusion k ω) = fun p : U => ω.val p.val := by
  unfold ambientField ambientFieldValue
  apply (openFieldEquiv O (cotangentValue S) (cotangentValue O.manifold) k).injective
  rw [LinearEquiv.apply_symm_apply]
  funext p
  rw [openFieldEquiv_apply]
  rfl

/-- Smooth forms that agree on overlapping open sets glue uniquely. In this
statement overlap agreement is expressed in the original tangent fibers. -/
theorem glue_forms {I : Type v} (U : I → TopologicalSpace.Opens M)
    (O : ∀ i, OpenSubset S (U i) (U i).isOpen) (cover : ∀ p : M, ∃ i, p ∈ U i)
    {k : ℕ} (ω : ∀ i, smoothFormValue (O i).manifold k)
    (compat : ∀ (i j : I) (p : M) (hi : p ∈ U i) (hj : p ∈ U j),
      ambientField (O i) (ω i) ⟨p, hi⟩ = ambientField (O j) (ω j) ⟨p, hj⟩) :
    ∃! α : smoothFormValue S k,
      ∀ i, pullbackValue Subtype.val (O i).smooth_inclusion k α = ω i := by
  let F : Field S k := fun p => ambientField (O (cover p).choose) (ω (cover p).choose)
    ⟨p, (cover p).choose_spec⟩
  have hF (i : I) (p : U i) : F p.val = ambientField (O i) (ω i) p :=
    compat _ _ p.val _ p.property
  have hFs : IsForm (formBundleValue S k) F := by
    letI := (cotangentSpace (cotangentValue S)).topology
    letI := (formBundleValue S k).space.topology
    intro p
    obtain ⟨i, hi⟩ := cover p
    obtain ⟨β, hβ, he⟩ := OpenForms.exists_global_germ (formBundleValue S k) (U i)
      (ambientField (O i) (ω i)) (ambientField_smooth (O i) (ω i)) ⟨p, hi⟩
    apply SmoothManifolds.manifoldContDiffAt_congr (hβ p)
    filter_upwards [he, (U i).isOpen.mem_nhds hi] with q hq hu
    rw [zeroExtend_at_open k _ ⟨q, hu⟩] at hq
    exact congrArg (fun z => (⟨q, z⟩ : Bundle.TotalSpace (Euclidean (n.choose k))
      (fun r => Fiber (SmoothManifolds.TangentData.TangentSpace S r) k)))
      (hq.trans (hF i ⟨q, hu⟩).symm)
  let α : smoothFormValue S k := ⟨F, ((canonicalCalculusValue S).val.mem_forms _ _).mpr hFs⟩
  refine ⟨α, ?_, ?_⟩
  · intro i
    apply Subtype.ext
    apply (openFieldEquiv (O i) (cotangentValue S) (cotangentValue (O i).manifold) k).symm.injective
    change ambientField (O i) _ = ambientField (O i) (ω i)
    rw [ambientField_pullback]
    funext p
    exact hF i p
  · intro β hβ
    apply Subtype.ext
    funext p
    obtain ⟨i, hi⟩ := cover p
    have h := congrArg (fun z => ambientField (O i) z ⟨p, hi⟩) (hβ i)
    change ambientField (O i) _ ⟨p, hi⟩ = _ at h
    rw [ambientField_pullback] at h
    exact h.trans (hF i ⟨p, hi⟩).symm

section TransitionScalars

open SmoothManifolds.BundleData SmoothManifolds.BundleOperationsData SmoothManifolds.TangentData
  SmoothManifolds.CovectorData SmoothManifolds.ExteriorDerivativeData
open P202.ConnectionData
open P202.Geometry.ConnectionForms (local_coefficients_representative scalarDerivative_representative)

variable {r : ℕ} {ι : Type v} {E : M → Type u}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
  {B : SmoothVectorBundle S r ι E} {U : Set M} {hU : IsOpen U}

private theorem transition_representative (e e' : LocalFrame B U hU) (p : U) (i j : Fin r) :
    ∃ f : SmoothManifolds.GlobalSmooth S, f.val =ᶠ[𝓝 p.val]
      SmoothManifolds.FrameData.totalize (fun q : U => localTransition e e' q i j) := by
  obtain ⟨f,hf⟩ := local_coefficients_representative B e (e'.section_ j) (e'.smooth j) p
  exact ⟨f i, hf i⟩

private theorem representative_on_domain (e e' : LocalFrame B U hU) (p : U) (i j : Fin r)
    (f : SmoothManifolds.GlobalSmooth S) (hf : f.val =ᶠ[𝓝 p.val]
      SmoothManifolds.FrameData.totalize (fun q : U => localTransition e e' q i j)) :
    (fun q : U => f.val q.val) =ᶠ[𝓝 p] fun q => localTransition e e' q i j := by
  filter_upwards [continuous_subtype_val.continuousAt.eventually hf] with q hq
  exact hq.trans (SmoothManifolds.FrameData.totalize_of_mem _ q.val q.property)

theorem transition_smooth (e e' : LocalFrame B U hU) (i j : Fin r) :
    let O := Specs.Geo0702.Euler.Pfaffian.frameDomainValue S U hU
    SmoothManifolds.PartitionData.ScalarSmooth O.manifold.smoothStructure.val
      (fun p => localTransition e e' p i j) := by
  let O := Specs.Geo0702.Euler.Pfaffian.frameDomainValue S U hU
  change SmoothManifolds.PartitionData.ScalarSmooth O.manifold.smoothStructure.val _
  intro p
  obtain ⟨f,hf⟩ := transition_representative e e' p i j
  have h := ((SmoothManifolds.mem_globalSmoothAlgebra_iff S f.val).mp f.property) p.val
  have hg := (SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mp h
  have hc := SmoothManifolds.FrameData.VectorSmoothAt.comp
    (g := Subtype.val) S.smoothStructure.property.1.1 hg (O.smooth_inclusion p)
  exact (SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mpr
    (hc.congr (representative_on_domain e e' p i j f hf))

private theorem scalarForm_d {T : SmoothManifold n a M} (f : M → ℝ)
    (hf : SmoothManifolds.PartitionData.ScalarSmooth T.smoothStructure.val f) (p : M) :
    exteriorPower.oneEquiv ℝ _ ((exteriorDerivativeValue T 0 (scalarFormValue f hf)).val p) =
      dFunction T f hf p := by
  let K := (canonicalCalculusValue T).val
  exact (congrArg (exteriorPower.oneEquiv ℝ _) (K.axioms.function_rule f hf p)).trans
    (LinearEquiv.apply_symm_apply _ _)

theorem transition_dFunction (e e' : LocalFrame B U hU)
    (hs : SmoothTransition e e') (p : U) (i j : Fin r)
    (v : TangentSpace (Specs.Geo0702.Euler.Pfaffian.frameDomainValue S U hU).manifold p) :
    let O := Specs.Geo0702.Euler.Pfaffian.frameDomainValue S U hU
    dFunction O.manifold (fun q => localTransition e e' q i j) (hs i j) p v =
      localTransitionDerivative e e' p
        (SmoothManifolds.differential O.manifold S Subtype.val O.smooth_inclusion p v) i j := by
  let O := Specs.Geo0702.Euler.Pfaffian.frameDomainValue S U hU
  let L := SmoothManifolds.differential O.manifold S Subtype.val O.smooth_inclusion p
  obtain ⟨f,hf⟩ := transition_representative e e' p i j
  change v.val (functionGerm O.manifold _ (hs i j) p) =
    scalarDerivative S _ p.val (L v)
  rw [scalarDerivative_representative _ f p.val hf]
  symm
  exact SmoothManifolds.differential_spec O.manifold S Subtype.val O.smooth_inclusion p v
    (SmoothManifolds.globalToGerm S p.val f)
    (functionGerm O.manifold _ (hs i j) p) f.val rfl
    (Germ.coe_eq.mpr (representative_on_domain e e' p i j f hf))

end TransitionScalars

section Restriction

open Specs.Geo0702.Euler.Pfaffian
open Specs.Geo0702.Euler.PfaffianAlgebra (SquareForms)
open SmoothManifolds.BundleData SmoothManifolds.TangentData SmoothManifolds.CovectorData
open P202.ConnectionData

theorem pullback_comp_equality {n₁ n₂ : ℕ} {a₁ a₂ : ModelKind}
    {N P : Type u} [TopologicalSpace N] [TopologicalSpace P]
    {T : SmoothManifold n₁ a₁ N} {D : SmoothManifold n₂ a₂ P}
    (f : M → N) (g : N → P) (hf : IsSmoothMap S T f) (hg : IsSmoothMap T D g)
    (hgf : IsSmoothMap S D (g ∘ f)) (k : ℕ) (ω : smoothFormValue D k) :
    pullbackValue f hf k (pullbackValue g hg k ω) = pullbackValue (g ∘ f) hgf k ω := by
  apply Subtype.ext
  exact (SmoothManifolds.FormPullbackResults.pullback_comp S T D f g hf hg
    (SmoothManifolds.differential S T f hf) (SmoothManifolds.differential T D g hg)
    (SmoothManifolds.differential S D (g ∘ f) hgf)
    (SmoothManifolds.differential_spec S T f hf)
    (SmoothManifolds.differential_spec T D g hg)
    (SmoothManifolds.differential_spec S D (g ∘ f) hgf) k ω.val).symm

/-- Inclusion between nested open domains. -/
def inclus {U V : Set M} (h : U ⊆ V) (p : U) : V := inclusValue h p

theorem inclus_smooth {U V : Set M} (hU : IsOpen U) (hV : IsOpen V) (h : U ⊆ V) :
    IsSmoothMap (frameDomainValue S U hU).manifold (frameDomainValue S V hV).manifold
      (inclus h) :=
  Geo06.DeRhamCoverExactSequence.open_subset_map_smooth
    (U := ⟨U,hU⟩) (V := ⟨V,hV⟩) (frameDomainValue S U hU) (frameDomainValue S V hV)
    id (SmoothManifolds.manifoldContDiff_id _ _ S.smoothStructure.property.1) h

theorem inclus_differential {U V : Set M} (hU : IsOpen U) (hV : IsOpen V) (h : U ⊆ V)
    (p : U) :
    let R := frameDomainValue S U hU
    let O := frameDomainValue S V hV
    (SmoothManifolds.differential O.manifold S Subtype.val O.smooth_inclusion (inclus h p)).comp
      (SmoothManifolds.differential R.manifold O.manifold (inclus h) (inclus_smooth hU hV h) p) =
      SmoothManifolds.differential R.manifold S Subtype.val R.smooth_inclusion p := by
  dsimp only
  let R := frameDomainValue S U hU
  let O := frameDomainValue S V hV
  let H := SmoothManifolds.differential_comp R.manifold O.manifold S (inclus h) Subtype.val
    (inclus_smooth hU hV h) O.smooth_inclusion p _ _
    (SmoothManifolds.differential_spec R.manifold O.manifold (inclus h) (inclus_smooth hU hV h) p)
    (SmoothManifolds.differential_spec O.manifold S Subtype.val O.smooth_inclusion (inclus h p))
  obtain ⟨L, _, hu⟩ := SmoothManifolds.differential_exists R.manifold S Subtype.val R.smooth_inclusion p
  exact (hu _ H).trans (hu _ (SmoothManifolds.differential_spec R.manifold S Subtype.val R.smooth_inclusion p)).symm

variable {r : ℕ} {ι : Type v} {E : M → Type u}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
  {B : SmoothVectorBundle S r ι E}

theorem connectionMatrix_restrict {U V : Set M} (hU : IsOpen U) (hV : IsOpen V)
    (h : U ⊆ V) (C : Connection B) (e : LocalFrame B V hV) :
    Matrix.of (fun i j => pullbackValue (inclus h) (inclus_smooth hU hV h) 1
      (connectionMatrixValue C e i j)) =
      connectionMatrixValue C (restrictFrame (hU := hU) e h) := by
  let R := frameDomainValue S U hU
  let O := frameDomainValue S V hV
  let f := inclus h
  let hf := inclus_smooth (S := S) hU hV h
  apply Matrix.ext
  intro i j
  apply Subtype.ext
  funext p
  apply (exteriorPower.oneEquiv ℝ (CotangentFiber R.manifold p)).injective
  change exteriorPower.oneEquiv ℝ (CotangentFiber R.manifold p)
    (SmoothManifolds.FormPullbackData.pullbackField R.manifold O.manifold f
      (SmoothManifolds.differential R.manifold O.manifold f hf) (connectionMatrixValue C e i j).val p) = _
  rw [Geo06.FormPullback.pullback_one_conditional]
  change (exteriorPower.oneEquiv ℝ _ ((exteriorPower.oneEquiv ℝ _).symm
      ((connectionForm C e (f p) i j).comp _))).comp _ =
    exteriorPower.oneEquiv ℝ _ ((exteriorPower.oneEquiv ℝ _).symm
      ((connectionForm C (restrictFrame (hU := hU) e h) p i j).comp _))
  have hr : connectionForm C (restrictFrame (hU := hU) e h) p i j =
      connectionForm C e (f p) i j :=
    P202.Geometry.ConnectionForms.connectionForm_restriction B C h e p i j
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, hr, LinearMap.comp_assoc]
  exact congrArg ((connectionForm C e (f p) i j).comp ·) (inclus_differential hU hV h p)

end Restriction

section GaugeInFrames

open Specs.Geo0702.Euler.Pfaffian
open Specs.Geo0702.Euler.PfaffianAlgebra (SquareForms matrixDValue)
open SmoothManifolds.BundleData SmoothManifolds.BundleOperationsData SmoothManifolds.TangentData
  SmoothManifolds.CovectorData SmoothManifolds.BundleMetricData
open P202.ConnectionData
open P202.Geometry.ConnectionForms (local_frame_transformation_product)
open _root_.Geo0702.FrameData (BundleOrientation)

variable {r : ℕ} {ι : Type v} {E : M → Type u}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
  {B : SmoothVectorBundle S r ι E} {U : Set M} {hU : IsOpen U}

/-- Regard the smooth transition matrix as a matrix of zero-forms. -/
def transitionForms (e e' : LocalFrame B U hU) (hs : SmoothTransition e e') :
    SquareForms (frameDomainValue S U hU).manifold r 0 :=
  transitionFormsValue e e' hs

private theorem eval_scalarFormValue (f : M → ℝ)
    (hf : SmoothManifolds.PartitionData.ScalarSmooth S.smoothStructure.val f) (p : M) :
    evalForm p 0 (scalarFormValue f hf) = algebraMap ℝ (ExteriorAt S p) (f p) := by
  let L := exteriorPower.zeroEquiv ℝ (Module.Dual ℝ (TangentSpace S p))
  have he : L.symm (f p) = (f p) • L.symm 1 := by
    rw [← map_smul, smul_eq_mul, mul_one]
  change ((L.symm (f p) : Fiber (TangentSpace S p) 0) : ExteriorAt S p) = _
  rw [he]
  change (f p) • evalForm p 0 (unitFormValue S) = _
  rw [eval_unit, Algebra.algebraMap_eq_smul_one]

private theorem mul_algebraMap_eq_smul {R : Type*} [Ring R] [Algebra ℝ R] (r : ℝ) (x : R) :
    x * algebraMap ℝ R r = r • x := by
  rw [← Algebra.commutes r x, Algebra.smul_def]

private def covectorEmbedding {p : M} :
    Module.Dual ℝ (TangentSpace S p) →ₗ[ℝ] ExteriorAt S p :=
  Submodule.subtype _ ∘ₗ (exteriorPower.oneEquiv ℝ (Module.Dual ℝ (TangentSpace S p))).symm.toLinearMap

theorem gaugeForms (C : Connection B) (e e' : LocalFrame B U hU)
    (hs : SmoothTransition e e') :
    matrixWedgeValue (connectionMatrixValue C e) (transitionForms e e' hs) +
      matrixDValue (transitionForms e e' hs) =
      matrixWedgeValue (transitionForms e e' hs) (connectionMatrixValue C e') := by
  let O := frameDomainValue S U hU
  let T := O.manifold
  let L := SmoothManifolds.differential T S Subtype.val O.smooth_inclusion
  let Q := transitionForms e e' hs
  let A := connectionMatrixValue C e
  let C' := connectionMatrixValue C e'
  apply Matrix.ext
  intro i j
  apply eval_injective
  intro p
  change evalMatrix p (matrixWedgeValue A Q + matrixDValue Q) i j =
    evalMatrix p (matrixWedgeValue Q C') i j
  rw [map_add, evalMatrix_wedge p A Q, evalMatrix_wedge p Q C']
  simp only [Matrix.add_apply, Matrix.mul_apply, evalMatrix_apply]
  have hQ (i j : Fin r) :
      evalForm p 0 (Q i j) = algebraMap ℝ (ExteriorAt T p) (localTransition e e' p i j) :=
    eval_scalarFormValue (fun q => localTransition e e' q i j) (hs i j) p
  have hA (i j : Fin r) :
      evalForm p 1 (A i j) = covectorEmbedding ((connectionForm C e p i j).comp (L p)) := rfl
  have hC (i j : Fin r) :
      evalForm p 1 (C' i j) = covectorEmbedding ((connectionForm C e' p i j).comp (L p)) := rfl
  let dQ := fun i j => dFunction T (fun p => localTransition e e' p i j)
    (hs i j) p
  have hdQ : evalForm p 1 (matrixDValue Q i j) = covectorEmbedding (dQ i j) := by
    let u := fun x : U => localTransition e e' x i j
    let hu := hs i j
    let δ := (exteriorDerivativeValue T 0 (scalarFormValue u hu)).val p
    change (δ : ExteriorAt T p) = covectorEmbedding (dQ i j)
    calc
      _ = covectorEmbedding (exteriorPower.oneEquiv ℝ _ δ) := by
        change (δ : ExteriorAt T p) = ↑((exteriorPower.oneEquiv ℝ _).symm
          (exteriorPower.oneEquiv ℝ _ δ))
        rw [LinearEquiv.symm_apply_apply]
      _ = _ := congrArg (covectorEmbedding (S := T) (p := p)).toFun (scalarForm_d u hu p)
  simp only [hQ, hA, hC, hdQ, mul_algebraMap_eq_smul, ← Algebra.smul_def,
    ← map_smul, ← map_sum, ← map_add]
  apply congrArg covectorEmbedding
  apply LinearMap.ext
  intro v
  have h := congrArg (fun K : Matrix (Fin r) (Fin r) ℝ => K i j)
    (local_frame_transformation_product B C e e' p (L p v))
  simp only [Matrix.mul_apply, Matrix.add_apply, LinearMap.add_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.comp_apply, smul_eq_mul, dQ]
  rw [transition_dFunction e e' hs p i j v]
  simp only [P202.ConnectionData.connectionMatrix, Matrix.mul_apply, Matrix.add_apply] at h
  refine Eq.trans (congrArg (· + _) (Finset.sum_congr rfl ?_)) h.symm
  intro x _
  exact mul_comm _ _

end GaugeInFrames

section OrthogonalTransition

open private coefficient_eq_pairing from MathGenome.Internal.RiemannianGeometry02.Geo0702.Euler.Pfaffian

open Specs.Geo0702.Euler.Pfaffian
open Specs.Geo0702.Euler.PfaffianAlgebra (SquareForms valueAt)
open SmoothManifolds.BundleData SmoothManifolds.BundleMetricData
open P202.ConnectionData
open _root_.Geo0702.FrameData (BundleOrientation)

variable {r : ℕ} {ι : Type v} {E : M → Type u}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
  {B : SmoothVectorBundle S r ι E} {U : Set M} {hU : IsOpen U}

theorem transition_orthogonal (g : SmoothFiberMetric B) (o : BundleOrientation B)
    (e e' : LocalFrame B U hU)
    (he : isPositiveOrthonormalValue g o e) (he' : isPositiveOrthonormalValue g o e') (p : U) :
    (localTransition e e' p).transpose * localTransition e e' p = 1 ∧
      (localTransition e e' p).det = 1 := by
  let Q := localTransition e e' p
  have happ (i j : Fin r) : Q i j = (e.basis p).equivFun (e'.basis p j) i := by
    change (e.basis p).equivFun (e'.section_ j p) i = _
    rw [e'.basis_eq]
  have hQ : Q.transpose * Q = 1 := by
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hprod : ∑ x, Q x i * Q x j = g.form p.val (e'.basis p i) (e'.basis p j) := calc
      _ = g.form p.val (∑ x, Q x i • e.basis p x) (e'.basis p j) := by
        simp only [LinearMap.BilinForm.sum_left, LinearMap.BilinForm.smul_left]
        apply Finset.sum_congr rfl
        intro x _
        rw [happ x j]
        congr 1
        exact (coefficient_eq_pairing g e p (he p).1 (e'.basis p j) x).trans
          (g.symmetric p.val _ _)
      _ = _ := by
        simp_rw [happ]
        rw [(e.basis p).sum_equivFun (e'.basis p i)]
    exact hprod.trans ((he' p).1 i j)
  refine ⟨hQ, ?_⟩
  have hd : 0 < Q.det := by
    have ho := (Module.Basis.orientation_eq_iff_det_pos (e.basis p) (e'.basis p)).mp
      ((he p).2.trans (he' p).2.symm)
    rw [Module.Basis.det_apply] at ho
    convert ho using 2
    apply Matrix.ext
    intro i j
    exact happ i j
  have hSq := congrArg Matrix.det hQ
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at hSq
  nlinarith

theorem curvature_local_conjugation (g : SmoothFiberMetric B) (o : BundleOrientation B)
    (C : Connection B) (e e' : LocalFrame B U hU)
    (he : isPositiveOrthonormalValue g o e) (he' : isPositiveOrthonormalValue g o e') (p : U)
    (i j : Fin r) :
    valueAt p (curvatureMatrixValue (connectionMatrixValue C e') i j) =
      ∑ x, ∑ y, (localTransition e e' p x i * localTransition e e' p y j) •
        valueAt p (curvatureMatrixValue (connectionMatrixValue C e) x y) := by
  let O := frameDomainValue S U hU
  let Q := localTransition e e' p
  let F := evalMatrix p (curvatureMatrixValue (connectionMatrixValue C e))
  let G := evalMatrix p (curvatureMatrixValue (connectionMatrixValue C e'))
  let R := algebraMap ℝ (ExteriorAt O.manifold p)
  have hQ := (transition_orthogonal g o e e' he he' p).1
  have hEval : evalMatrix p (transitionForms e e' (transition_smooth e e')) = Q.map R := by
    apply Matrix.ext
    intro x y
    exact eval_scalarFormValue (fun q => localTransition e e' q x y) (transition_smooth e e' x y) p
  have hGauge := curvature_gauge_product _ _ _ (gaugeForms C e e' (transition_smooth e e')) p
  rw [hEval] at hGauge
  change F * Q.map R = Q.map R * G at hGauge
  have hInv : Q.transpose.map R * Q.map R = 1 := by
    rw [← Matrix.map_mul (f := R), hQ]
    exact Matrix.map_one R (map_zero R) (map_one R)
  have hEq : G = Q.transpose.map R * (F * Q.map R) := by
    rw [hGauge, ← Matrix.mul_assoc, hInv, Matrix.one_mul]
  change G i j = ∑ x, ∑ y, (Q x i * Q y j) • F x y
  rw [hEq]
  simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.transpose_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  change (algebraMap ℝ (ExteriorAt O.manifold p) (Q x i)) *
    (F x y * algebraMap ℝ (ExteriorAt O.manifold p) (Q y j)) = _
  rw [mul_algebraMap_eq_smul, ← Algebra.smul_def, smul_smul]

end OrthogonalTransition

section LocalEuler

open Specs.Geo0702.Euler.Pfaffian
open SmoothManifolds.BundleData SmoothManifolds.BundleMetricData SmoothManifolds.TangentData
open SmoothManifolds.FormPullbackData SmoothManifolds.MayerVietorisData.OpenForms
open _root_.Geo0702.FrameData (BundleOrientation)
open _root_.Geo0702.BundleData (IsMetricCompatible)
open P202.ConnectionData

variable {m : ℕ} {ι : Type v} {E : M → Type u}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean (2*m)) E)]
  {B : SmoothVectorBundle S (2*m) ι E}

theorem localEuler_same_domain {U : Set M} {hU : IsOpen U}
    (hm : 0 < m) (g : SmoothFiberMetric B) (o : BundleOrientation B)
    (C : Connection B) (hC : IsMetricCompatible C g.form)
    (e e' : LocalFrame B U hU) (he : isPositiveOrthonormalValue g o e)
    (he' : isPositiveOrthonormalValue g o e') :
    localEulerFormValue hm g o C hC e he = localEulerFormValue hm g o C hC e' he' := by
  apply Eq.symm
  apply eulerForm_invariant
  · exact _root_.Geo0702.Euler.Pfaffian.curvatureMatrix_skew _
      (_root_.Geo0702.Euler.Pfaffian.connectionMatrix_skew g o C hC e he)
  · intro p
    exact ⟨localTransition e e' p, (transition_orthogonal g o e e' he he' p).1,
      (transition_orthogonal g o e e' he he' p).2, curvature_local_conjugation g o C e e' he he' p⟩

theorem localEuler_restrict {U V : Set M} (hU : IsOpen U) (hV : IsOpen V) (h : U ⊆ V)
    (hm : 0 < m) (g : SmoothFiberMetric B) (o : BundleOrientation B)
    (C : Connection B) (hC : IsMetricCompatible C g.form)
    (e : LocalFrame B V hV) (he : isPositiveOrthonormalValue g o e) :
    pullbackValue (inclus h) (inclus_smooth hU hV h) (2*m) (localEulerFormValue hm g o C hC e he) =
      localEulerFormValue hm g o C hC (restrictFrame (hU := hU) e h) (fun p => he (inclus h p)) := by
  unfold localEulerFormValue
  rw [eulerForm_pullback, curvature_pullback, connectionMatrix_restrict]

end LocalEuler

end Geo0702.Euler.EulerFrameComparison
