import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.FramePullback
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.FrameConnectionForm
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.PrincipalGluing
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch03.CoveringStructure
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
noncomputable section

namespace Geo0702.Holonomy.FramePullback

open Set Bundle Filter
open Geo0701.Specs.UniversalDeck (Total projection)
open SmoothManifolds (ModelKind differential differential_spec differential_comp)
open SmoothManifolds.AtlasData SmoothManifolds.ModelData SmoothManifolds.MapData
  SmoothManifolds.TangentData SmoothManifolds.CoveringData SmoothManifolds.ProductData
  SmoothManifolds.BundleData SmoothManifolds.BundleMetricData SmoothManifolds.LieBracketData
open SmoothManifolds.FrameData (VectorSmoothAt totalize totalize_of_mem)
open P202.ConnectionData
open Geo0702.FrameData Specs.Geo0702.Core.Frames Specs.Geo0702.Core.Principal
open Specs.Geo0702.Core.OrthogonalGroup (Mat O dim)
open Specs.Geo0702.Holonomy.Horizontal Specs.Geo0702.Holonomy.FramePullback
open Specs.Geo0702.Holonomy.LiftPlaques (frameProjection)
open scoped Topology Matrix

universe u v

theorem differential_comp_apply : DifferentialCompApply.{u} := by
  intro l m n a b c X Y Z _ _ _ SX SY SZ f g hf hg hgf x v
  have h := differential_comp SX SY SZ f g hf hg x _ _
    (differential_spec SX SY f hf x) (differential_spec SY SZ g hg (f x))
  have huniq := SmoothManifolds.differential_exists SX SZ (g ∘ f) hgf x
  obtain ⟨D, hD, hu⟩ := huniq
  have he := (hu _ (differential_spec SX SZ (g ∘ f) hgf x)).trans (hu _ h).symm
  exact DFunLike.congr_fun he v

theorem differential_commutes : DifferentialCommutes.{u} := by
  intro l m n a b c X Y Z _ _ _ SX SY SZ k d Y' _ SY' f f' g g' hf hf' hg hg' h x v
  have hc : IsSmoothMap SX SZ (g ∘ f) :=
    fun y => SmoothManifolds.manifoldContDiffAt_comp SY.smoothStructure.property.1.1
      (hf y) (hg (f y))
  have hc' : IsSmoothMap SX SZ (g' ∘ f') :=
    fun y => SmoothManifolds.manifoldContDiffAt_comp SY'.smoothStructure.property.1.1
      (hf' y) (hg' (f' y))
  have he (j j' : X → Z) (hj : IsSmoothMap SX SZ j) (hj' : IsSmoothMap SX SZ j')
      (e : j = j') :
      (congrFun e x ▸ differential SX SZ j hj x v) = differential SX SZ j' hj' x v := by
    subst j'
    rfl
  rw [← differential_comp_apply hf hg hc, ← differential_comp_apply hf' hg' hc']
  exact he _ _ hc hc' (funext h)

section Frame

variable {n r : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M} {p : M}
  {T : SmoothManifold n .euclidean (Total p)}
  {ι : Type v} {E : M → Type u}
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (Euclidean r) E)] {B : SmoothVectorBundle S r ι E}
  {g : SmoothFiberMetric B} {L : SmoothManifold (dim r) .euclidean (ULift.{u} (O r))}
  {H : LieGroupStructure L}

local notation "A" => (@orthogonalMatrix r)
local notation "FP(" g ")" => (FramePrincipal A g (fun _ => True) L H)
local notation "P(" hp ")" => (P202.PullbackData.bundle B T (projection p) hp)

theorem frameProjection_base : FrameProjectionBase.{u,v} := by
  intro n r M _ S p T ι E _ _ _ B g L H hp P g' hg F F' q
  letI := P.space.topology
  exact (F.projection _).trans (congrArg (projection p) (F'.projection q).symm)


open private chartFrame_orthonormal from MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.FrameConnectionForm
open P202.Geometry.PullbackConnections (pullFrame frame_rule_of_isPullback scalar_chain_local)
open P202.Geometry.ScalarCalculus (scalarDerivative_congr)

private theorem frameCoordinates_raw (F : FP(g))
    {U : Set M} {hU : IsOpen U} (e : LocalFrame B U hU) :
    letI := F.topology
    ∀ q : F.bundle.proj ⁻¹' U,
      frameCoordinates F e q = fun i j =>
        (e.basis ⟨q.val.val.1, F.projection q.val ▸ q.property⟩).equivFun
          (q.val.val.2.val (Pi.single j 1)) i := by
  letI := F.topology
  intro q
  have aux (x y : M) (h : x = y) (hx : x ∈ U) (w : E y) (i : Fin r) :
      (e.basis ⟨x, hx⟩).equivFun (cast (congrArg E h.symm) w) i =
        (e.basis ⟨y, h ▸ hx⟩).equivFun w i := by
    subst y
    rfl
  exact funext fun i => funext fun j => aux _ _ (F.projection q.val) q.property _ i

private theorem connectionMatrix_cast {U : Set M} {hU : IsOpen U}
    (C : Connection B) (e : LocalFrame B U hU) (x y : U) (h : x.val = y.val)
    (v : TangentSpace S x.val) :
    connectionMatrix C e x v = connectionMatrix C e y (h ▸ v) := by
  have hx : x = y := Subtype.ext h
  subst y
  rfl

theorem frameProjection_horizontal : FrameProjectionHorizontal.{u,v} := by
  intro n r M _ S p T ι E _ _ _ B g L H hp P g' hg F F' C C' hC ω ω' hA πF hf q v hv
  letI := P.space.topology
  letI := F.topology
  letI := F'.topology
  let y := πF q
  let w := differential F'.bundle.totalManifold F.bundle.totalManifold πF hf q v
  have hbase (z : {z : FrameTotal g' // True}) :
      F.bundle.proj (πF z) = projection p (F'.bundle.proj z) :=
    frameProjection_base hg F F' z
  obtain ⟨c, _, hy, e, he⟩ := Specs.Geo0702.Holonomy.FrameConnectionForm.exists_chartFrame F y
  let U := c.baseSet
  let V := projection p ⁻¹' U
  let e' := pullFrame B (projection p) hp P c.isOpen_baseSet e
  have hq : F'.bundle.proj q ∈ V := by
    change projection p (F'.bundle.proj q) ∈ U
    rw [← hbase q]
    exact hy
  let Q : F'.bundle.proj ⁻¹' V := ⟨q, hq⟩
  let Y : F.bundle.proj ⁻¹' U := ⟨y, hy⟩
  have hcoords (z : F'.bundle.proj ⁻¹' V) (hz : F.bundle.proj (πF z.val) ∈ U) :
      frameCoordinates F' e' z = frameCoordinates F e ⟨πF z.val, hz⟩ := by
    rw [frameCoordinates_raw F', frameCoordinates_raw F]
    rfl
  have horth := chartFrame_orthonormal F c e he
  have horth' (x : V) (i j : Fin r) :
      g'.form x.val (e'.basis x i) (e'.basis x j) = if i = j then 1 else 0 := by
    rw [hg x.val]
    exact horth ⟨projection p x.val, x.property⟩ i j
  let f₀ (i j : Fin r) := totalize (fun s => frameCoordinates F e s i j)
  let f₁ (i j : Fin r) := totalize (fun s => frameCoordinates F' e' s i j)
  have hd : frameCoordinateDerivative F' e' Q v = frameCoordinateDerivative F e Y w := by
    ext i j
    have hs : VectorSmoothAt F.bundle.totalManifold.smoothStructure.val (f₀ i j) y :=
      Geo0702.Holonomy.FrameConnectionForm.frameCoordinates_smoothAt F hA e Y i j
    have hs' := hs.comp F.bundle.totalManifold.smoothStructure.property.1.1 (hf q)
    have heq : (fun z => f₀ i j (πF z)) =ᶠ[𝓝 q] f₁ i j := by
      filter_upwards [(c.isOpen_baseSet.preimage F.bundle.continuous_proj).preimage
        (continuous_iff_continuousAt.mpr fun z => (hf z).1) |>.mem_nhds hy] with z hz
      have hz' : F'.bundle.proj z ∈ V := by
        change projection p (F'.bundle.proj z) ∈ U
        rw [← hbase z]
        exact hz
      rw [show f₀ i j (πF z) = frameCoordinates F e ⟨πF z, hz⟩ i j from
        totalize_of_mem (fun s => frameCoordinates F e s i j) (πF z) hz,
        show f₁ i j z = frameCoordinates F' e' ⟨z, hz'⟩ i j from
        totalize_of_mem (fun s => frameCoordinates F' e' s i j) z hz', hcoords ⟨z, hz'⟩ hz]
    exact (scalarDerivative_congr hs' heq v).symm.trans
      (scalar_chain_local πF hf (f₀ i j) q ((SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mpr hs) v)
  have ht :
      (hbase q ▸ projectionDifferential F y w) =
        differential T S (projection p) hp (F'.bundle.proj q)
          (projectionDifferential F' q v) :=
    differential_commutes hf F'.bundle.smooth_proj F.bundle.smooth_proj hp hbase q v
  have hm : connectionMatrix C' e' ⟨F'.bundle.proj q, hq⟩
      (projectionDifferential F' q v) =
      connectionMatrix C e ⟨F.bundle.proj y, hy⟩ (projectionDifferential F y w) := by
    have hc : connectionMatrix C' e' ⟨F'.bundle.proj q, hq⟩
        (projectionDifferential F' q v) =
        connectionMatrix C e ⟨projection p (F'.bundle.proj q), hq⟩
          (differential T S (projection p) hp (F'.bundle.proj q)
            (projectionDifferential F' q v)) := by
      ext i j
      exact frame_rule_of_isPullback B (projection p) hp P C C' hC U c.isOpen_baseSet _
        e e' (fun _ _ => rfl) ⟨F'.bundle.proj q, hq⟩ (projectionDifferential F' q v) i j
    rw [hc, ← ht]
    exact (connectionMatrix_cast C e ⟨F.bundle.proj y, hy⟩
      ⟨projection p (F'.bundle.proj q), hq⟩ (hbase q) (projectionDifferential F y w)).symm
  change principalOneForm F'.bundle ω'.connection.form q v = 0 at hv
  change principalOneForm F.bundle ω.connection.form y w = 0
  apply ω.lieMatrix.injective
  have hform := ω.local_formula e horth Y w
  have hform' := ω'.local_formula e' horth' Q v
  dsimp only at hform hform'
  rw [hcoords Q hy, hm, hd] at hform'
  apply Subtype.ext
  rw [hform, ← hform', hv, map_zero, map_zero]

end Frame

/-- The second projection of a topological pullback of a covering is a covering. -/
private theorem covering_pullback {N M X : Type u} [TopologicalSpace N]
    [TopologicalSpace M] [TopologicalSpace X] {f : N → M} {b : X → M}
    (hf : IsCoveringMap f) (hb : Continuous b) :
    IsCoveringMap (fun z : {z : N × X // f z.1 = b z.2} => z.val.2) := by
  let Q := {z : N × X // f z.1 = b z.2}
  let proj₂ : Q → X := fun z => z.val.2
  intro x
  obtain ⟨hI, U, hx, hU, hV, e, he⟩ := hf (b x)
  let I := f ⁻¹' {b x}
  let W := b ⁻¹' U
  let base (z : proj₂ ⁻¹' W) : f ⁻¹' U :=
    ⟨z.val.val.1, by change f z.val.val.1 ∈ U; rw [z.val.property]; exact z.property⟩
  let lift (z : W × I) : f ⁻¹' U := e.symm (⟨b z.1.val, z.1.property⟩, z.2)
  have hl (z : W × I) : f (lift z).val = b z.1.val :=
    (he (lift z)).symm.trans (congrArg (fun y : U × I => y.1.val) (e.apply_symm_apply _))
  let h : proj₂ ⁻¹' W ≃ₜ W × I :=
    { toFun := fun z => (⟨proj₂ z.val, z.property⟩, (e (base z)).2)
      invFun := fun z => ⟨⟨((lift z).val, z.1.val), hl z⟩, z.1.property⟩
      left_inv := by
        intro z
        have heq : (⟨b (proj₂ z.val), z.property⟩ : U) = (e (base z)).1 :=
          Subtype.ext (z.val.property.symm.trans (he (base z)).symm)
        apply Subtype.ext
        apply Subtype.ext
        refine Prod.ext ?_ rfl
        change (e.symm (⟨b (proj₂ z.val), z.property⟩, (e (base z)).2)).val = z.val.val.1
        rw [heq, Prod.eta, e.symm_apply_apply]
      right_inv := by
        intro z
        refine Prod.ext rfl ?_
        change (e (lift z)).2 = z.2
        rw [e.apply_symm_apply]
      continuous_toFun := by
        have hq : Continuous (fun z : proj₂ ⁻¹' W => z.val.val) :=
          continuous_subtype_val.comp continuous_subtype_val
        have hbase : Continuous base := (continuous_fst.comp hq).subtype_mk _
        exact ((continuous_snd.comp hq).subtype_mk _).prodMk
          (continuous_snd.comp (e.continuous.comp hbase))
      continuous_invFun := by
        have hz : Continuous (fun z : W × I => z.1.val) :=
          continuous_subtype_val.comp continuous_fst
        have hlift : Continuous lift :=
          e.symm.continuous.comp (((hb.comp hz).subtype_mk _).prodMk continuous_snd)
        exact (((continuous_subtype_val.comp hlift).prodMk hz).subtype_mk _).subtype_mk _ }
  have hcov : IsEvenlyCovered proj₂ x I :=
    ⟨hI, W, hx, hU.preimage hb,
      (hU.preimage hb).preimage (continuous_snd.comp continuous_subtype_val), h, fun _ => rfl⟩
  exact hcov.to_isEvenlyCovered_preimage


open Specs.Geo0702.Core.PrincipalGluing
open private bundleCharts bundleCover smooth_pullback_bundle smooth_comp smooth_pair
  smooth_to_open smooth_of_restrictions smooth_coords
  transported_smooth transportBundle coords from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.PrincipalGluing

private theorem smoothOn_of_openManifold {n m : ℕ} {a b : ModelKind}
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {S : SmoothManifold n a X} {T : SmoothManifold m b Y}
    {U : Set X} (hU : IsOpen U) {f : X → Y}
    (hf : IsSmoothMap (openManifold S U hU) T (fun x => f x.val)) :
    ManifoldSmoothOn S.smoothStructure.val T.smoothStructure.val f U := by
  apply (SmoothManifolds.manifoldContDiff_restrict_open (⊤ : ℕ∞)
    _ _ f U hU).mpr
  intro x
  refine ⟨(hf x).1, ?_⟩
  intro c hc
  exact (hf x).2 c ((SmoothManifolds.exists_openSubset_smoothManifold S U hU).choose_spec.2.1.symm ▸
    SmoothManifolds.subset_maximalExtension
      (SmoothManifolds.openSubsetAtlas_isContDiffAtlas ⊤ _ S.smoothStructure.property.1 U hU) hc)

section PrincipalCover

variable {n d k : ℕ} {a : ModelKind} {N M X G Q : Type u}
  [TopologicalSpace N] [TopologicalSpace M] [TopologicalSpace X]
  [TopologicalSpace Q] [TopologicalSpace G] [Group G]
  {S : SmoothManifold n .euclidean M} {T : SmoothManifold n .euclidean N}
  {R : SmoothManifold k a X} {L : SmoothManifold d .euclidean G} {H : LieGroupStructure L}
  (D : SmoothPrincipalBundle S L H Q) {f : N → M}
  (hf : Continuous f) (hs : IsSmoothMap T S f)

private theorem smooth_into_principal_pullback (j : X → PullbackTotal D.toPrincipalBundle f)
    (h₁ : IsSmoothMap R T (fun x => (j x).val.1))
    (h₂ : IsSmoothMap R D.totalManifold (fun x => (j x).val.2)) :
    IsSmoothMap R (smooth_pullback_bundle D f hf hs).bundle.totalManifold j := by
  let D' := (smooth_pullback_bundle D f hf hs).bundle
  let A := bundleCharts D.toPrincipalBundle
  let A' := A.pull f hf
  let U := bundleCover D.toPrincipalBundle
  let W (i : D.charts) := (fun x => D.proj (j x).val.2) ⁻¹' U.U i
  have hW (i : D.charts) : IsOpen (W i) :=
    (U.isOpen_U i).preimage
      (D.continuous_proj.comp (continuous_iff_continuousAt.mpr fun x => (h₂ x).1))
  apply smooth_of_restrictions W hW (fun x => U.covers (D.proj (j x).val.2)) j
  intro i
  obtain ⟨Z, _, hZ⟩ := smooth_coords D' A' i
  obtain ⟨V, hV, _⟩ := smooth_coords D A i
  let Xi := openManifold R (W i) (hW i)
  have hi : IsSmoothMap Xi R Subtype.val := (SmoothManifolds.exists_openSubset_smoothManifold _ _ _).choose_spec.2.2
  have hx (x : W i) : (j x.val).val.1 ∈ (U.pull f hf).U i := by
    change f (j x.val).val.1 ∈ U.U i
    rw [(j x.val).property]
    exact x.property
  have h₁i := smooth_to_open ((U.pull f hf).isOpen_U i) _ (smooth_comp hi h₁)
    hx
  have h₂i := smooth_to_open ((U.isOpen_U i).preimage D.continuous_proj) _
    (smooth_comp hi h₂) (fun x : W i => x.property)
  have hV₂ := (SmoothManifolds.differential_product _ _ V.coordinates V.manifold V.atlas_eq).2.1
  have hsPair := smooth_pair Z _ _ h₁i (smooth_comp h₂i (smooth_comp hV hV₂))
  have hincl := (SmoothManifolds.exists_openSubset_smoothManifold D'.totalManifold
    (D'.proj ⁻¹' (U.pull f hf).U i)
    (((U.pull f hf).isOpen_U i).preimage D'.continuous_proj)).choose_spec.2.2
  have hcomp := smooth_comp hsPair (smooth_comp hZ hincl)
  convert hcomp using 1
  funext x
  let y : D'.proj ⁻¹' (U.pull f hf).U i :=
    ⟨j x.val, hx x⟩
  have he : coords A' i y =
      (⟨(j x.val).val.1, hx x⟩,
        (coords A i ⟨(j x.val).val.2, x.property⟩).2) := rfl
  exact (congrArg Subtype.val ((coords A' i).symm_apply_apply y)).symm.trans
    (congrArg (fun z => ((coords A' i).symm z).val) he)

private theorem smooth_covering_principal_pullback (hcov : IsSmoothCovering T S f) :
    IsSmoothCovering (smooth_pullback_bundle D f hf hs).bundle.totalManifold D.totalManifold
      (fun z => z.val.2) := by
  let P := (smooth_pullback_bundle D f hf hs).bundle
  let proj₂ : PullbackTotal D.toPrincipalBundle f → Q := fun z => z.val.2
  refine ⟨covering_pullback hcov.1 D.continuous_proj,
    (smooth_pullback_bundle D f hf hs).smooth_totalMap, ?_⟩
  intro e he
  let U := openManifold D.totalManifold e.target e.open_target
  let j : e.target → PullbackTotal D.toPrincipalBundle f := fun z => e.symm z.val
  have hj : Continuous j :=
    continuousOn_iff_continuous_domRestrict.mp e.continuousOn_invFun
  have h₂eq (x : e.target) : (j x).val.2 = x.val :=
    (he (e.map_target x.property)).symm.trans (e.right_inv x.property)
  have hi : IsSmoothMap U D.totalManifold Subtype.val := (SmoothManifolds.exists_openSubset_smoothManifold _ _ _).choose_spec.2.2
  have h₂ : IsSmoothMap U D.totalManifold (fun x => (j x).val.2) := by
    convert hi using 1
    exact funext h₂eq
  have h₁ := SmoothManifolds.CoveringStructure.smooth_lift T S U f hcov
    (fun x => D.proj x.val) (fun x => (j x).val.1) (smooth_comp hi D.smooth_proj)
    (continuous_fst.comp (continuous_subtype_val.comp hj))
    (funext fun x => (j x).property.trans (congrArg D.proj (h₂eq x)))
  exact smoothOn_of_openManifold e.open_target (smooth_into_principal_pullback D hf hs j h₁ h₂)

end PrincipalCover

/-- Transport the smooth covering along a diffeomorphism of its source. -/
private theorem covering_transport {n : ℕ} {a b c : ModelKind} {X Y Z : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {SX : SmoothManifold n a X} {SY : SmoothManifold n b Y} {SZ : SmoothManifold n c Z}
    {f : X → Z} (cov : IsSmoothCovering SX SZ f) (e : X ≃ₜ Y)
    (he : IsSmoothMap SX SY e) (he' : IsSmoothMap SY SX e.symm) :
    IsSmoothCovering SY SZ (f ∘ e.symm) := by
  refine ⟨cov.1.comp_homeomorph e.symm, smooth_comp (f := e.symm) (g := f) he' cov.2.1, ?_⟩
  intro q hq
  let U := openManifold SZ q.target q.open_target
  let j : q.target → Y := fun z => q.symm z.val
  have hj : Continuous j :=
    continuousOn_iff_continuous_domRestrict.mp q.continuousOn_invFun
  have hi : IsSmoothMap U SZ Subtype.val := (SmoothManifolds.exists_openSubset_smoothManifold _ _ _).choose_spec.2.2
  have hj' := SmoothManifolds.CoveringStructure.smooth_lift SX SZ U f cov
    Subtype.val (fun z => e.symm (j z)) hi (e.symm.continuous.comp hj)
    (funext fun z => (hq (q.map_target z.property)).symm.trans (q.right_inv z.property))
  apply smoothOn_of_openManifold q.open_target
  convert smooth_comp (f := fun z => e.symm (j z)) (g := e) hj' he using 1
  exact funext fun z => (e.apply_symm_apply (j z)).symm

section PullbackFrame

open private transportPrincipal transportIso transportChart
  pullFrameFiber pullFrameFiber_eq pullFrameFiber_apply from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.Frames
open P202.Geometry.PullbackConnections (pullFrame)

theorem exists_pullbackFramePrincipal : ExistsPullbackFramePrincipal.{u,v} := by
  intro n r M _ S p T ι E _ _ _ B g L H hπ F P g' hg
  letI := P.space.topology
  letI := F.topology
  let f := projection p
  let hf := hπ.1.continuous
  let πF := frameProjection (hp := hπ.2.1) hg
  let D := (smooth_pullback_bundle F.bundle f hf hπ.2.1).bundle
  let Q := PullbackTotal F.bundle.toPrincipalBundle f
  let Q' := {q : FrameTotal g' // True}
  let eqv : Q ≃ Q' :=
    { toFun := fun z =>
        let b := pullFrameFiber (f z.val.1) z.val.2 (z.property.trans (F.projection z.val.2))
        ⟨⟨z.val.1, ⟨b.val.val, by rw [hg z.val.1]; exact b.val.property⟩⟩, trivial⟩
      invFun := fun z => ⟨(z.val.1, πF z), (F.projection (πF z)).symm⟩
      left_inv := by
        intro z
        exact Subtype.ext (Prod.ext rfl (pullFrameFiber_eq _ _ _))
      right_inv := by
        intro z
        rfl }
  let t : TopologicalSpace Q' := TopologicalSpace.induced eqv.symm inferInstance
  letI := t
  let e : Q ≃ₜ Q' := (eqv.symm.toHomeomorphOfIsInducing ⟨rfl⟩).symm
  have hfst (z : Q) : (e z).val.1 = z.val.1 := rfl
  have hsnd (z : Q') : (e.symm z).val.2 = πF z := rfl
  have hframe (z : Q) (v : Euclidean r) :
      HEq ((e z).val.2.val v) (z.val.2.val.2.val v) :=
    pullFrameFiber_apply _ _ _ _
  let D₀ := D.toPrincipalBundle
  let D₁ := transportPrincipal D₀ e
  let i := transportIso D₀ e
  let C := bundleCharts D₀
  let C' : Charts (bundleCover D₀) D₁ :=
    { chart := fun j => transportChart e (C.chart j)
      mem_charts := fun j => ⟨C.chart j, C.mem_charts j, rfl⟩
      baseSet_eq := fun _ => rfl }
  have hc : D₁.charts = range C'.chart := by
    ext c
    constructor
    · rintro ⟨c, hc, rfl⟩
      exact ⟨⟨c, hc⟩, rfl⟩
    · rintro ⟨j, rfl⟩
      exact C'.mem_charts j
  have hi : ∀ j x v, i.toHomeomorph (C.point j x v) = C'.point j x v := by
    intro j x v
    rfl
  let D' := transportBundle D C C' hc i hi
  have hproj (z : Q') : D'.proj z = z.val.1 :=
    (congrArg (fun q : Q' => q.val.1) (e.apply_symm_apply z))
  have hact (z : Q') (h : ULift.{u} (O r)) :
      πF (D'.action.act z h) = F.bundle.action.act (πF z) h := by
    change (e.symm (e (D₀.action.act (e.symm z) h))).val.2 =
      F.bundle.action.act (πF z) h
    rw [e.symm_apply_apply]
    rfl
  let F' : FramePrincipal (fun h : ULift.{u} (O r) => (h.down : Mat r)) g'
      (fun _ => True) L H :=
    { topology := t
      bundle := D'
      projection := hproj
      action := by
        intro z h v
        apply eq_of_heq
        apply (cast_heq _ _).trans
        change HEq ((πF (D'.action.act z h)).val.2.val v) ((πF z).val.2.val
          ((h.down : Mat r) *ᵥ v))
        rw [hact]
        exact (cast_heq _ _).symm.trans (heq_of_eq (F.action (πF z) h v))
      local_frames := by
        intro c hc
        change c ∈ transportChart (C := D₀) e '' (pullbackChart F.bundle.toPrincipalBundle f hf ''
          F.bundle.charts) at hc
        obtain ⟨_, ⟨j, hj, rfl⟩, rfl⟩ := hc
        obtain ⟨b, hb⟩ := F.local_frames j hj
        refine ⟨pullFrame B f hπ.2.1 P j.isOpen_baseSet b, ?_⟩
        intro x v
        have hz := hframe ((pullbackChart F.bundle.toPrincipalBundle f hf j).section x) v
        exact hz.trans (hb ⟨f x.val, x.property⟩ v) }
  refine ⟨F', ?_, hact⟩
  have hd := transported_smooth D.totalManifold e
  exact covering_transport (smooth_covering_principal_pullback F.bundle hf hπ.2.1 hπ)
    e hd.1 hd.2

end PullbackFrame

end Geo0702.Holonomy.FramePullback
