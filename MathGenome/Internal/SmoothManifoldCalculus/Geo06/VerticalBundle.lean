import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.VerticalBundle
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.CotangentBundles
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.TangentFunctor
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.ConstantRankBundleMorphisms
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.RegularLevelSubmanifolds
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch05.MetricSplittings
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Vertical tangents and covectors of a smooth submersion. -/

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1000000

namespace Geo06.VerticalBundle

open SmoothManifolds (ModelKind manifoldContDiffAt_comp)
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.TangentData SmoothManifolds.DifferentialData SmoothManifolds.BundleData
  SmoothManifolds.BundleOperationsData SmoothManifolds.ConstantRankData
  SmoothManifolds.CovectorData SmoothManifolds.BoundaryData SmoothManifolds.MapClassData
  SmoothManifolds.FrameData Bundle Set Filter
open Specs.Geo06.VerticalBundle
open Specs.Geo06.TangentDifferential (differentialValue)
open Specs.Geo06.CotangentBundles (dualDifferentialValue)
open scoped Topology

universe u

section Tangent

variable {m n : ℕ} {a b : ModelKind} {M N : Type u}
  [TopologicalSpace M] [TopologicalSpace N]
  {S : SmoothManifold m a M} {T : SmoothManifold n b N}
  {SM : SmoothManifolds.TangentBundleData.TangentBundleStructure S}
  {TN : SmoothManifolds.TangentBundleData.TangentBundleStructure T}

private theorem tangent_map_smooth (A : TangentRealization SM) (B : TangentRealization TN)
    (p : M → N) (hp : IsSmoothMap S T p) :
    letI := A.space.topology
    letI := B.space.topology
    IsSmoothMap A.space.bundle.totalManifold B.space.bundle.totalManifold
      (fun q => ⟨p q.proj, differentialValue S T p hp q.proj q.snd⟩) := by
  letI := A.space.topology
  letI := B.space.topology
  letI := SM.topology
  letI := TN.topology
  have hmap := Geo06.TangentFunctor.map_smooth S T SM TN p hp
  intro q
  exact manifoldContDiffAt_comp TN.manifold.smoothStructure.property.1.1
    (manifoldContDiffAt_comp SM.manifold.smoothStructure.property.1.1
      (A.smooth_to_original q) (hmap ⟨q.proj, q.snd⟩))
    (B.smooth_from_original ⟨p q.proj, differentialValue S T p hp q.proj q.snd⟩)

private theorem tangent_rank (TN : SmoothManifolds.TangentBundleData.TangentBundleStructure T)
    (x : N) : Module.finrank ℝ (TangentSpace T x) = n := by
  obtain ⟨c, hc, hx⟩ := T.smoothStructure.property.1.1 x
  let e := TN.fiberCoordinates.equiv c hc x hx
  simpa [SmoothManifolds.ModelData.Euclidean, Module.finrank_pi] using e.finrank_eq

end Tangent

/-- The differential onto the pulled-back tangent bundle has a smooth kernel. -/
theorem exists_verticalBundle.{base} : exists_verticalBundleType.{base} := by
  intro m n a b M N _ _ S T p _ hp hsub
  obtain ⟨C⟩ := Geo06.CotangentBundles.exists_cotangent S
  obtain ⟨D⟩ := Geo06.CotangentBundles.exists_cotangent T
  letI := C.realization.space.topology
  letI := D.realization.space.topology
  obtain ⟨F⟩ := Geo06.SmoothBundleOperations.exists_pullback D.realization.space.bundle S p hp
  letI := F.space.topology
  let P := C.realization.space.bundle
  let Q := D.realization.space.bundle
  let L := differentialValue S T p hp
  have hdiff := SmoothManifolds.BundleOperations.pullback_smooth_lift Q F
    P.totalManifold TotalSpace.proj (fun q => L q.proj q.snd) P.projection_smooth
    (tangent_map_smooth C.realization D.realization p hp)
  let A : SmoothBundleMorphism P F.space.bundle := ⟨L, hdiff⟩
  have hsurj (x : M) : Function.Surjective (L x) :=
    (Geo06.ManifoldMapClasses.smooth_tangent_invariants S T p hp x).2.2.mp (hsub x)
  have hrank (x : M) : Module.finrank ℝ (LinearMap.range (A.linearMap x)) = n := by
    change Module.finrank ℝ (LinearMap.range (L x)) = n
    rw [LinearMap.range_eq_top.mpr (hsurj x), finrank_top]
    exact tangent_rank D.tangent (p x)
  have hkernel : IsSmoothSubbundle P (m - n) (verticalSpace S T p hp) :=
    (Geo06.ConstantRankBundleMorphisms.kernel_image_subbundles P F.space.bundle A n hrank).1
  let cover := SmoothManifolds.MetricSplittings.subbundleCover P (verticalSpace S T p hp) hkernel
  obtain ⟨K, hinc⟩ := cover.exists_induced_bundle
  letI := K.topology
  exact ⟨{
    source := C
    target := D
    pullback := F
    space := K
    kernel_smooth := hkernel
    inclusion := ⟨fun x => (verticalSpace S T p hp x).subtype, hinc⟩
    differential := A
    inclusion_eq := fun _ => rfl
    differential_eq := fun _ => rfl
    exact := fun x => ⟨(verticalSpace S T p hp x).injective_subtype,
      (verticalSpace S T p hp x).range_subtype, hsurj x⟩ }⟩

/-- The dual differential and covector restriction form a smooth exact sequence. -/
theorem exists_dualSequence.{base} : exists_dualSequenceType.{base} := by
  intro m n a b M N _ _ S T p hp V
  letI := V.space.topology
  letI := V.source.realization.space.topology
  letI := V.target.realization.space.topology
  letI := V.pullback.space.topology
  letI := (cotangentSpace V.source).topology
  letI := (cotangentSpace V.target).topology
  obtain ⟨F⟩ := Geo06.SmoothBundleOperations.exists_pullback
    (cotangentSpace V.target).bundle S p hp
  letI := F.space.topology
  obtain ⟨D⟩ := Geo06.SmoothBundleOperations.exists_dual V.space.bundle
  letI := D.space.topology
  obtain ⟨P, hP⟩ := Geo06.CotangentBundles.pullback_morphism T S V.target V.source p hp F
  have hrestrict := SmoothManifolds.MetricSplittings.dual_map_smooth
    V.space.bundle V.source.realization.space.bundle V.inclusion D V.source.dual
  let R : SmoothBundleMorphism (cotangentSpace V.source).bundle D.space.bundle :=
    ⟨fun x => (V.inclusion.linearMap x).dualMap, hrestrict⟩
  have hR (x : M) : R.linearMap x = (verticalSpace S T p hp x).subtype.dualMap := by
    change (V.inclusion.linearMap x).dualMap = _
    rw [V.inclusion_eq]
  refine ⟨{
    pullback := F
    dual := D
    pull := P
    restrict := R
    pull_eq := hP
    restrict_eq := hR
    exact := ?_ }⟩
  intro x
  have hsurj : Function.Surjective (differentialValue S T p hp x) :=
    V.differential_eq x ▸ (V.exact x).2.2
  rw [hP, hR]
  change Function.Injective (differentialValue S T p hp x).dualMap ∧ _ ∧ _
  exact ⟨LinearMap.dualMap_injective_of_surjective hsurj,
    by
      change LinearMap.range (differentialValue S T p hp x).dualMap = _
      calc
        _ = (verticalSpace S T p hp x).dualAnnihilator := by
          unfold verticalSpace
          exact @LinearMap.range_dualMap_eq_dualAnnihilator_ker_of_surjective
            ℝ (TangentSpace S x) (TangentSpace T (p x))
            _ inferInstance inferInstance inferInstance inferInstance
            (differentialValue S T p hp x) hsurj
        _ = _ := by
          have hker := LinearMap.ker_dualMap_eq_dualAnnihilator_range
            (verticalSpace S T p hp x).subtype
          rw [Submodule.range_subtype] at hker
          exact hker.symm,
    @LinearMap.dualMap_surjective_of_injective
      ℝ ↥(verticalSpace S T p hp x) (TangentSpace S x)
      _ inferInstance inferInstance inferInstance inferInstance
      (verticalSpace S T p hp x).subtype (verticalSpace S T p hp x).injective_subtype⟩

section Factorization

variable {d r s t : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold d a M} {ι κ τ : Type u}
  {E F G : M → Type u}
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [∀ x, AddCommGroup (F x)] [∀ x, Module ℝ (F x)]
  [∀ x, AddCommGroup (G x)] [∀ x, Module ℝ (G x)]
  [TopologicalSpace (TotalSpace (Euclidean r) E)]
  [TopologicalSpace (TotalSpace (Euclidean s) F)]
  [TopologicalSpace (TotalSpace (Euclidean t) G)]

/-- A fiberwise factorization through an injective smooth bundle map is smooth.
In local coordinates a left inverse at the center yields left inverses nearby
by inverting a smooth square matrix. -/
private theorem smooth_factor_through_inclusion
    (A : SmoothVectorBundle S r ι E) (B : SmoothVectorBundle S s κ F)
    (C : SmoothVectorBundle S t τ G)
    (I : SmoothBundleMorphism B C) (J : SmoothBundleMorphism A C)
    (hI : ∀ x, Function.Injective (I.linearMap x))
    (L : ∀ x, E x →ₗ[ℝ] F x)
    (hL : ∀ x v, I.linearMap x (L x v) = J.linearMap x v) :
    IsSmoothMap A.totalManifold B.totalManifold
      (fun q => ⟨q.proj, L q.proj q.snd⟩) := by
  classical
  apply SmoothManifolds.MetricSplittings.smooth_of_columns A B L
  intro x
  obtain ⟨i, hi⟩ := A.covers x
  obtain ⟨j, hj⟩ := B.covers x
  obtain ⟨k, hk⟩ := C.covers x
  let I₀ := SmoothManifolds.ConstantRankBundles.morphismMatrix B C I j k
  let J₀ := SmoothManifolds.ConstantRankBundles.morphismMatrix A C J i k
  have hIs := SmoothManifolds.ConstantRankBundles.morphismMatrix_smoothAt B C I j k x hj hk
  have hJs := SmoothManifolds.ConstantRankBundles.morphismMatrix_smoothAt A C J i k x hi hk
  have hIx : Function.Injective (I₀ x) := by
    intro v w hvw
    change SmoothManifolds.ConstantRankBundles.morphismMatrix B C I j k x v =
      SmoothManifolds.ConstantRankBundles.morphismMatrix B C I j k x w at hvw
    simp only [SmoothManifolds.ConstantRankBundles.morphismMatrix_apply _ _ _ _ _ _ hj hk] at hvw
    exact (B.fiberCoordinates j x hj).symm.injective
      (hI x ((C.fiberCoordinates k x hk).injective hvw))
  obtain ⟨P, hP⟩ := (I₀ x).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hIx)
  let Q : Euclidean t →L[ℝ] Euclidean s := P.toContinuousLinearMap
  let U : M → Euclidean s →L[ℝ] Euclidean s := fun y => Q.comp (I₀ y)
  have hU : VectorSmoothAt S.smoothStructure.val U x :=
    hIs.postcomp (contDiff_const.clm_comp contDiff_id)
  have hUx : U x = ContinuousLinearMap.id ℝ (Euclidean s) := by
    apply ContinuousLinearMap.ext
    intro v
    exact LinearMap.congr_fun hP v
  have hInv : (U x).IsInvertible := by
    rw [hUx]
    exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩
  refine ⟨i, j, hi, hj, fun l => ?_⟩
  have hcol : VectorSmoothAt S.smoothStructure.val
      (fun y => (U y).inverse (Q (J₀ y (Pi.single l 1)))) x :=
    (hU.inverse hInv).clm_apply
      ((hJs.clm_apply (SmoothManifolds.FrameData.VectorSmoothAt.const _ (Pi.single l 1) x)).postcomp Q.contDiff)
  apply hcol.congr
  have hiOpen : IsOpen (A.baseSet i) := A.trivialization_baseSet i ▸ (A.trivialization i).open_baseSet
  have hjOpen : IsOpen (B.baseSet j) := B.trivialization_baseSet j ▸ (B.trivialization j).open_baseSet
  have hkOpen : IsOpen (C.baseSet k) := C.trivialization_baseSet k ▸ (C.trivialization k).open_baseSet
  filter_upwards [hiOpen.mem_nhds hi, hjOpen.mem_nhds hj, hkOpen.mem_nhds hk,
    hU.1.preimage_mem_nhds hInv.eventually_nhds] with y hyi hyj hyk hUinv
  let v := (A.fiberCoordinates i y hyi).symm (Pi.single l 1)
  change (U y).inverse (Q (J₀ y (Pi.single l 1))) = B.fiberCoordinates j y hyj (L y v)
  apply hUinv.inverse_apply_eq.mpr
  change Q (SmoothManifolds.ConstantRankBundles.morphismMatrix A C J i k y (Pi.single l 1)) =
    Q (SmoothManifolds.ConstantRankBundles.morphismMatrix B C I j k y
      (B.fiberCoordinates j y hyj (L y v)))
  rw [SmoothManifolds.ConstantRankBundles.morphismMatrix_apply A C J i k y hyi hyk,
    SmoothManifolds.ConstantRankBundles.morphismMatrix_apply B C I j k y hyj hyk,
    LinearEquiv.symm_apply_apply, hL]

end Factorization

/-- The differential of the fiber inclusion identifies its tangent bundle with
the restriction of the vertical bundle as smooth vector bundles. -/
theorem fiber_tangent.{base} : fiber_tangentType.{base} := by
  intro m n a b M N _ _ S T p hp V hS hT y _
  letI := V.space.topology
  letI := V.source.realization.space.topology
  letI := V.target.realization.space.topology
  letI := V.pullback.space.topology
  obtain ⟨hclosed, B, _, hlevel⟩ :=
    Geo06.RegularLevelSubmanifolds.smooth_fiber S T p hT hp y
  have hregular : IsRegularValue S T p y := by
    intro x _
    apply (Geo06.ManifoldMapClasses.smooth_tangent_invariants S T p hp x).2.2.mpr
    exact V.differential_eq x ▸ (V.exact x).2.2
  have hboundary : IsRegularValue B T (fun x => p x.val) y := by
    intro x _
    exact (Set.eq_empty_iff_forall_notMem.mp hS x.val x.property).elim
  obtain ⟨_, _, R, _, _, hEmbedded, _, hface, htangent, _⟩ := hlevel hregular hboundary
  have hR : intrinsicBoundary R = ∅ := by rw [hface, hS, preimage_empty]
  let hi := hEmbedded.1
  obtain ⟨RT⟩ := Geo06.TangentBundleStructure.exists_bundle R
  obtain ⟨A⟩ := Geo06.TangentBundleRealization.exists_tangentRealization R RT
  letI := A.space.topology
  obtain ⟨K⟩ := Geo06.SmoothBundleOperations.exists_pullback V.space.bundle R Subtype.val hi
  obtain ⟨F⟩ := Geo06.SmoothBundleOperations.exists_pullback
    V.source.realization.space.bundle R Subtype.val hi
  letI := K.space.topology
  letI := F.space.topology
  let V₀ := V.source.realization.space.bundle
  let L := differentialValue R S Subtype.val hi
  have hL (x : _) : Function.Injective (L x) ∧
      LinearMap.range (L x) = verticalSpace S T p hp x.val :=
    htangent x (differentialValue S T p hp x.val) (L x)
      (Geo06.TangentDifferential.differential_spec S T p hp x.val)
      (Geo06.TangentDifferential.differential_spec R S Subtype.val hi x)
  let e (x : _) : TangentSpace R x ≃ₗ[ℝ] verticalSpace S T p hp x.val :=
    (LinearEquiv.ofInjective (L x) (hL x).1).trans
      (LinearEquiv.ofEq _ _ (hL x).2)
  have he (x : _) (v : TangentSpace R x) : (e x v).val = L x v := by
    simp [e, LinearEquiv.coe_ofEq_apply]
  have hJ := SmoothManifolds.BundleOperations.pullback_smooth_lift V₀ F
    A.space.bundle.totalManifold TotalSpace.proj (fun q => L q.proj q.snd)
    A.space.bundle.projection_smooth (tangent_map_smooth A V.source.realization Subtype.val hi)
  let J : SmoothBundleMorphism A.space.bundle F.space.bundle := ⟨L, hJ⟩
  have hI : IsSmoothMap K.space.bundle.totalManifold F.space.bundle.totalManifold
      (fun q => ⟨q.proj, V.inclusion.linearMap q.proj.val q.snd⟩) := by
    apply SmoothManifolds.BundleOperations.pullback_smooth_lift V₀ F _ TotalSpace.proj
      (fun q => V.inclusion.linearMap q.proj.val q.snd) K.space.bundle.projection_smooth
    intro q
    exact manifoldContDiffAt_comp V.space.bundle.totalManifold.smoothStructure.property.1.1
      (K.canonical_smooth q) (V.inclusion.smooth ⟨q.proj.val, q.snd⟩)
  let I : SmoothBundleMorphism K.space.bundle F.space.bundle :=
    ⟨fun x => V.inclusion.linearMap x.val, hI⟩
  have heSmooth : IsSmoothMap A.space.bundle.totalManifold K.space.bundle.totalManifold
      (fun q => ⟨q.proj, e q.proj q.snd⟩) := by
    apply smooth_factor_through_inclusion A.space.bundle K.space.bundle F.space.bundle I J
      (fun x => (V.exact x.val).1) (fun x => (e x).toLinearMap)
    intro x v
    change V.inclusion.linearMap x.val (e x v) = L x v
    rw [V.inclusion_eq]
    exact he x v
  exact ⟨hclosed, R, hR, hEmbedded, ⟨{
    tangent := RT
    realization := A
    pullback := K
    inclusion_smooth := hi
    equiv := e
    equiv_eq := he
    smooth := heSmooth
    inverse_smooth := SmoothManifolds.MetricSplittings.inverse_smooth A.space.bundle
      K.space.bundle e heSmooth }⟩⟩

/-- The vertical fiber is the kernel of the full differential. -/
abbrev verticalSpace.{base} : verticalSpaceType.{base} :=
  @Specs.Geo06.VerticalBundle.verticalSpace.{base}

end Geo06.VerticalBundle
