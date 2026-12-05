import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.FiberIntegralBaseChange
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.OrientedFiberIntegral
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.FormPullback
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.CornerFiberProduct
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.EhresmannWithBoundary
import Batteries.Tactic.OpenPrivate

/-! Base change for the intrinsic integral in base-first order. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option linter.style.haveILetI false

noncomputable section

namespace Geo06.FiberIntegralBaseChange

open SmoothManifolds (ModelKind)
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.MapClassData SmoothManifolds.TangentData SmoothManifolds.DifferentialData
  SmoothManifolds.BundleOperationsData SmoothManifolds.ExteriorData
  SmoothManifolds.ExteriorDerivativeData SmoothManifolds.FormPullbackData
  SmoothManifolds.OrientationData SmoothManifolds.OrientationProductData
  SmoothManifolds.LocalIntegrationData
open Specs.Geo06.FiberIntegralBaseChange Specs.Geo06.CornerFiberProduct
open Specs.Geo06.OrientedFiberIntegral Specs.Geo06.VerticalBundle
open Specs.Geo06.RegularLevelSubmanifolds (fiber)
open Specs.Geo06.FormPullback (smoothPullbackValue)
open Specs.Geo06.TangentDifferential (differentialValue)
open Specs.Geo06.OrientedIntegration (integralValue)
open Set Function Filter
open scoped Topology

open private exterior_ray_map_trans fiberDifferential_surjective
  from MathGenome.Internal.SmoothManifoldCalculus.Geo06.OrientedFiberIntegral

universe u

private theorem pullback_projection_proper {E B B' : Type u}
    [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace B'] [T2Space B]
    {p : E → B} {f : B' → B} (hp : Continuous p) (hf : Continuous f) (H : IsProper p) :
    IsProper (pullbackFst (f := f) (p := p)) := by
  intro K hK
  have hQ : IsClosed (fiberProduct f p) :=
    isClosed_eq (hf.comp continuous_fst) (hp.comp continuous_snd)
  have hsub : Topology.IsClosedEmbedding (Subtype.val : fiberProduct f p → B' × E) :=
    Topology.IsClosedEmbedding.subtypeVal hQ
  have hCompact := hK.prod (H (f '' K) (hK.image hf))
  convert hsub.isCompact_preimage hCompact using 1
  ext z
  constructor
  · intro hz
    exact ⟨hz, ⟨z.val.1, hz, z.property⟩⟩
  · intro hz
    exact hz.1

private theorem pullback_projection_surjective {E B B' : Type u}
    {p : E → B} {f : B' → B} (hp : Surjective p) :
    Surjective (pullbackFst (f := f) (p := p)) := by
  intro y
  obtain ⟨x, hx⟩ := hp (f y)
  exact ⟨⟨(y, x), hx.symm⟩, rfl⟩

/-- The base change of the underlying homeomorphism in an Ehresmann chart. -/
private def pullback_trivialization_homeomorph {E B B' K : Type u}
    [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace B'] [TopologicalSpace K]
    {p : E → B} {f : B' → B} (hf : Continuous f) {U : Set B}
    (Φ : U × K ≃ₜ (p ⁻¹' U : Set E))
    (over : ∀ z, p (Φ z).val = z.1.val) :
    (f ⁻¹' U : Set B') × K ≃ₜ
      (pullbackFst (f := f) (p := p) ⁻¹' (f ⁻¹' U) : Set (fiberProduct f p)) := by
  let U' := (f ⁻¹' U : Set B')
  let W := (pullbackFst (f := f) (p := p) ⁻¹' U' : Set (fiberProduct f p))
  let fU (x : U') : U := ⟨f x.val, x.property⟩
  let base (z : W) : U' := ⟨z.val.val.1, z.property⟩
  let source (z : W) : (p ⁻¹' U : Set E) := ⟨z.val.val.2, by
    change p z.val.val.2 ∈ U
    rw [← z.val.property]
    exact z.property⟩
  let forward (z : U' × K) : W :=
    ⟨⟨(z.1.val, (Φ (fU z.1, z.2)).val), (over (fU z.1, z.2)).symm⟩, z.1.property⟩
  let backward (z : W) : U' × K := (base z, (Φ.symm (source z)).2)
  have hfU : Continuous fU := (hf.comp continuous_subtype_val).subtype_mk _
  have hbase : Continuous base :=
    (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
  have hsource : Continuous source :=
    (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
  refine ⟨⟨forward, backward, ?_, ?_⟩, ?_, ?_⟩
  · intro z
    apply Prod.ext
    · rfl
    · change (Φ.symm (Φ (fU z.1, z.2))).2 = z.2
      rw [Φ.symm_apply_apply]
  · intro z
    have hb : fU (base z) = (Φ.symm (source z)).1 := by
      apply Subtype.ext
      have h := over (Φ.symm (source z))
      rw [Φ.apply_symm_apply] at h
      exact z.val.property.trans h
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · change (Φ (fU (base z), (Φ.symm (source z)).2)).val = z.val.val.2
      rw [hb, Prod.eta, Φ.apply_symm_apply]
  · refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact (continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp
        (Φ.continuous.comp ((hfU.comp continuous_fst).prodMk continuous_snd)))
  · exact hbase.prodMk (continuous_snd.comp (Φ.symm.continuous.comp hsource))

private theorem smooth_comp {j k l : ℕ} {a b c : ModelKind}
    {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {R : SmoothManifold j a X} {S : SmoothManifold k b Y} {T : SmoothManifold l c Z}
    {f : X → Y} {g : Y → Z} (hf : IsSmoothMap R S f) (hg : IsSmoothMap S T g) :
    IsSmoothMap R T (g ∘ f) :=
  Geo06.ManifoldMaps.manifoldContDiff_comp _ _ _ _ S.smoothStructure.property.1.1 f g hf hg

section Corners

open SmoothManifolds.BoundaryData SmoothManifolds.CornerData SmoothManifolds.CornerProductData
open SmoothManifolds.CornerProducts (ordinaryCoordinates ordinaryCoordinates_depth ordinaryCornerChart_source)
open Specs.Geo06.CornerDepth (depth)
open Specs.Geo06.CornerManifolds (IsCornerAtlas)

attribute [local instance] Classical.propDecidable
open Specs.Geo06.CornerTransverseInverseImage (CornerOrdinaryContDiff ordinaryChartDerivative
  EmbeddedCornerSubset)

open private stratum_restriction_range from MathGenome.Internal.SmoothManifoldCalculus.Geo06.CornerTransverseInverseImage

private theorem ordinary_corner_depth {n : ℕ} {a : ModelKind} {X : Type u}
    [TopologicalSpace X] (S : SmoothManifold n a X) (A : CornerManifold n X)
    (hA : A.atlas = cornerMaximalExtension
      (ordinaryCornerAtlas (ordinaryCoordinates n a) S.smoothStructure.val)) (z : X) :
    depth A.atlas z = if z ∈ intrinsicBoundary S then 1 else 0 := by
  classical
  let D := ordinaryCornerAtlas (ordinaryCoordinates n a) S.smoothStructure.val
  have hD : IsCornerAtlas ⊤ D :=
    SmoothManifolds.CornerProducts.ordinary_atlas _ S.smoothStructure.property.1
  have hsub : D ⊆ A.atlas := by
    rw [hA]
    exact (Geo06.CornerManifolds.maximalExtensionAt_isMaximal hD).2
  obtain ⟨c, hc, hz⟩ := S.smoothStructure.property.1.1 z
  let d := ordinaryCornerChart (ordinaryCoordinates n a) c
  have hdz : z ∈ d.2.source := by
    rwa [show d.2.source = c.source from ordinaryCornerChart_source _ c]
  rw [Geo06.CornerDepth.depth_eq_chart (by simp) A.maximal.1 (hsub ⟨c, hc, rfl⟩) hdz]
  change modelDepth ((ordinaryCoordinates n a).homeomorph (c z)) = _
  rw [ordinaryCoordinates_depth]
  by_cases h : z ∈ intrinsicBoundary S
  · simp only [h, ite_true, (Geo06.IntrinsicBoundary.intrinsicBoundary_iff_chart S c hc z hz).mp h]
  · simp only [h, ite_false, mt (Geo06.IntrinsicBoundary.intrinsicBoundary_iff_chart S c hc z hz).mpr h]

/-- Surjectivity of the second map on the tangent of its depth stratum
is sufficient for stratumwise matching, with the first map arbitrary. -/
private theorem stratumwise_matching_of_lineality_surjective {m n d : ℕ}
    {X E B : Type u} [TopologicalSpace X] [TopologicalSpace E] [TopologicalSpace B]
    {A : Set (CornerChart n X)} {C : Set (CornerChart m E)}
    {D : Set (ModelChart d .euclidean B)} {f : X → B} {p : E → B}
    (hC : IsCornerAtlas ⊤ C) (hp : CornerOrdinaryContDiff ⊤ C D p)
    (hsurj : ∀ x : E, ∀ c ∈ D, p x ∈ c.source →
      ∃ b ∈ C, x ∈ b.2.source ∧
        Submodule.map (ordinaryChartDerivative b c p x).toLinearMap (modelLineality (b.2 x)) = ⊤) :
    StratumwiseMatching A C D f p := by
  intro j k x y he a ha hx b hb hy c hc hxc
  have hyc : p y.val ∈ c.source := he ▸ hxc
  obtain ⟨e, he', hye, hRange⟩ := hsurj y.val c hc hyc
  rw [stratum_restriction_range (by simp) hC hp hb hy he' hye hc hyc, hRange, sup_top_eq]

open Specs.Geo06.CornerManifolds (CornerMapContDiffIn)

private def CornerPullbackProperty {m n d : ℕ} {X Y Z : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {f : X → Z} {p : Y → Z} (A : Set (CornerChart m X)) (C : Set (CornerChart n Y))
    (R : Set (CornerChart d (fiberProduct f p))) : Prop :=
  CornerMapContDiffIn ⊤ R A (pullbackFst (f := f) (p := p)) ∧
  CornerMapContDiffIn ⊤ R C (pullbackSnd (f := f) (p := p)) ∧
  ∀ {r : ℕ} {P : Type u} [TopologicalSpace P] (W : CornerManifold r P)
    (h : P → fiberProduct f p),
    CornerMapContDiffIn ⊤ W.atlas A (pullbackFst ∘ h) →
    CornerMapContDiffIn ⊤ W.atlas C (pullbackSnd ∘ h) →
    CornerMapContDiffIn ⊤ W.atlas R h

/-- In the shared stratumwise construction the pullback has precisely the
depth of the point in the ordinary source manifold. -/
private theorem pullback_corner_depth {m n n' : ℕ} {a b' : ModelKind}
    {E B B' : Type u} [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace B']
    [T2Space B] [SecondCountableTopology B]
    (S : SmoothManifold m a E) (T' : SmoothManifold n' b' B')
    (A : CornerManifold n' B') (C : CornerManifold m E)
    (hA : A.atlas = cornerMaximalExtension
      (ordinaryCornerAtlas (ordinaryCoordinates n' b') T'.smoothStructure.val))
    (hC : C.atlas = cornerMaximalExtension
      (ordinaryCornerAtlas (ordinaryCoordinates m a) S.smoothStructure.val))
    (hB' : intrinsicBoundary T' = ∅) {D : Set (ModelChart n .euclidean B)}
    (hD : IsContDiffAtlas ⊤ D) (f : B' → B) (p : E → B)
    (hf : CornerOrdinaryContDiff ⊤ A.atlas D f) (hp : CornerOrdinaryContDiff ⊤ C.atlas D p)
    (hmatch : StratumwiseMatching A.atlas C.atlas D f p)
    (K : ProductCoordinateFamily n' m) (hK : ∀ a b, Nonempty (ProductLabels (K a b))) :
    ∃ R₀ : EmbeddedCornerSubset ⊤ (cornerMaximalExtension (productAtlas K A.atlas C.atlas))
        (fiberProduct f p) (n' + m - n),
      CornerPullbackProperty A.atlas C.atlas R₀.manifold.atlas ∧
      ∀ z : fiberProduct f p, depth R₀.manifold.atlas z = depth C.atlas z.val.2 ∧
        depth R₀.manifold.atlas z ≤ 1 := by
  obtain ⟨R₀, _, hπ, hF, hU, _, hdepth, _⟩ :=
    Geo06.CornerFiberProduct.fiber_product.{u,u,u,u} A C hD f p hf hp hmatch K hK
  refine ⟨R₀, ⟨hπ, hF, ?_⟩, fun z => ?_⟩
  · intro r X _ W h h₁ h₂
    obtain ⟨g, hg, _⟩ := hU W (pullbackFst ∘ h) (pullbackSnd ∘ h) h₁ h₂
      (funext fun x => (h x).property)
    have heq : g = h := funext fun x => Subtype.ext (Prod.ext (hg.2 x).1 (hg.2 x).2)
    exact heq ▸ hg.1
  classical
  have hbase : depth A.atlas z.val.1 = 0 := by
    simp [ordinary_corner_depth T' A hA z.val.1, hB']
  rw [hdepth, hbase, zero_add]
  exact ⟨rfl, by rw [ordinary_corner_depth S C hC z.val.2]; split <;> decide⟩

private theorem ordinary_source_smooth_as_corner {n m : ℕ} {a b : ModelKind}
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (S : SmoothManifold n a X) (T : SmoothManifold m b Y)
    (E : ModelOrthantCoordinates n a) (A : CornerManifold n X)
    (hA : A.atlas = cornerMaximalExtension (ordinaryCornerAtlas E S.smoothStructure.val))
    (f : X → Y) (hf : IsSmoothMap S T f) :
    CornerOrdinaryContDiff ⊤ A.atlas T.smoothStructure.val f := by
  have hfcont : Continuous f := continuous_iff_continuousAt.mpr (fun x => (hf x).1)
  refine ⟨hfcont, ?_⟩
  intro e he d hd x
  let s := Specs.Geo06.CornerTransverseInverseImage.cornerDomain e d.source f
  let j : s → X := fun z => e.2.symm z.val
  let p := j x
  have hp : p ∈ e.2.source := e.2.map_target x.property.1
  have hpd : f p ∈ d.source := x.property.2
  obtain ⟨c, hc, hpc⟩ := S.smoothStructure.property.1.1 p
  let c' := ordinaryCornerChart E c
  have hp' : p ∈ c'.2.source := by rwa [ordinaryCornerChart_source]
  have hc' : c' ∈ A.atlas := by
    rw [hA]
    exact (Geo06.CornerManifolds.maximalExtensionAt_isMaximal
      (SmoothManifolds.CornerProducts.ordinary_atlas E S.smoothStructure.property.1)).2
      ⟨c, hc, rfl⟩
  have hxTransition : x.val ∈ (e.2.symm.trans c'.2).source := ⟨x.property.1, hp'⟩
  obtain ⟨U, hU, hxU, P, hP, heqP⟩ := (A.maximal.1.2 e he c' hc').1 ⟨x.val, hxTransition⟩
  obtain ⟨V, hV, hpV, H, hH, heqH⟩ := (hf p).2 c hc d hd hpc hpd
  have hj : Continuous j := e.2.continuousOn_symm.comp_continuous continuous_subtype_val
    (fun z => z.property.1)
  have hEvent : ∀ᶠ z in 𝓝 x, H (c (j z)).val = (d (f (j z))).val ∧ j z ∈ c'.2.source :=
    (hj.continuousAt.eventually heqH).and
      (hj.continuousAt.eventually (c'.2.open_source.mem_nhds hp'))
  obtain ⟨N, hNsub, hN, hxN⟩ := mem_nhds_iff.mp hEvent
  obtain ⟨N₀, hN₀, hN₀eq⟩ := isOpen_induced_iff.mp hN
  obtain ⟨W, hW, hWeq⟩ := isOpen_induced_iff.mp hN₀
  let L := E.linearEquiv.symm
  let D := (U ∩ W) ∩ (fun z => L (P z)) ⁻¹' V
  have hLD : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => L (P z)) (U ∩ W) :=
    L.contDiff.contDiffOn.comp (hP.mono inter_subset_left) (mapsTo_univ _ _)
  have hxW : x.val.val ∈ W := by
    change x.val ∈ Subtype.val ⁻¹' W
    rw [hWeq]
    change x ∈ Subtype.val ⁻¹' N₀
    rwa [hN₀eq]
  have hLP (z : s) (hzU : z.val.val ∈ U) (hz : j z ∈ c'.2.source) :
      L (P z.val.val) = (c (j z)).val := by
    rw [heqP ⟨z.val, z.property.1, hz⟩ hzU]
    change L ((c'.2 (j z)).val) = _
    rw [SmoothManifolds.CornerProducts.ordinaryCornerChart_val E c (j z)]
    exact E.linearEquiv.symm_apply_apply _
  refine ⟨D, hLD.continuousOn.isOpen_inter_preimage (hU.inter hW) hV, ?_,
    fun z => H (L (P z)), hH.comp (hLD.mono inter_subset_left) (fun _ hz => hz.2), ?_⟩
  · refine ⟨⟨hxU, hxW⟩, ?_⟩
    change L (P x.val.val) ∈ V
    rwa [hLP x hxU hp']
  · intro z hz
    have hzN : z ∈ N := by
      rw [← hN₀eq]
      change z.val ∈ N₀
      rw [← hWeq]
      exact hz.1.2
    have hN' := hNsub hzN
    change H (L (P z.val.val)) = _
    rw [hLP z hz.1.1 hN'.2]
    exact hN'.1

open private chart_domain_open mem_chart_domain from MathGenome.Internal.SmoothManifoldCalculus.Geo06.CornerTransverseInverseImage

private theorem ordinary_corner_jacobian {n m : ℕ} {a b : ModelKind}
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (S : SmoothManifold n a X) (T : SmoothManifold m b Y)
    (E : ModelOrthantCoordinates n a) (f : X → Y) (hf : IsSmoothMap S T f)
    (c : ModelChart n a X) (hc : c ∈ S.smoothStructure.val)
    (d : ModelChart m b Y) (hd : d ∈ T.smoothStructure.val) {x : X}
    (hx : x ∈ c.source) (hfx : f x ∈ d.source) :
    ordinaryChartDerivative (ordinaryCornerChart E c) d f x =
      (SmoothManifolds.FiniteRegularityData.chartDerivative c d f x).comp
        E.linearEquiv.symm.toContinuousLinearMap := by
  let e := ordinaryCornerChart E c
  let L := E.linearEquiv.symm
  have hxe : x ∈ e.2.source := by rwa [ordinaryCornerChart_source]
  obtain ⟨U, hU, hxU, H, hH, heqH⟩ := (hf x).2 c hc d hd hx hfx
  obtain ⟨N, hNsub, hN, hxN⟩ := mem_nhds_iff.mp heqH
  let W := {z : Orthant n e.1 | z ∈ e.2.target ∧ e.2.symm z ∈ N}
  have hW : IsOpen W :=
    e.2.continuousOn_symm.isOpen_inter_preimage e.2.open_target hN
  obtain ⟨V, hV, hVeq⟩ := isOpen_induced_iff.mp hW
  have hxV : (e.2 x).val ∈ V := by
    change e.2 x ∈ Subtype.val ⁻¹' V
    rw [hVeq]
    exact ⟨e.2.map_source hxe, by simpa only [e.2.left_inv hxe] using hxN⟩
  have hLx : L (e.2 x).val = (c x).val := E.linearEquiv.symm_apply_apply _
  have hfcont : Continuous f := continuous_iff_continuousAt.mpr (fun y => (hf y).1)
  have hHd := (hH.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by simp)
  have hDer : SmoothManifolds.FiniteRegularityData.chartDerivative c d f x =
      fderiv ℝ H (c x).val :=
    SmoothManifolds.FiniteRegularity.coordinateDerivative_eq c _ x hx _ ⟨H, hHd.hasFDerivAt, heqH⟩
  have hHd' : DifferentiableAt ℝ H (L (e.2 x).val) := by rwa [hLx]
  have hxU' : L (e.2 x).val ∈ U := by rwa [hLx]
  have hcomp : DifferentiableAt ℝ (H ∘ L) (e.2 x).val :=
    hHd'.comp _ L.differentiableAt
  change ordinaryChartDerivative e d f x =
    (SmoothManifolds.FiniteRegularityData.chartDerivative c d f x).comp L.toContinuousLinearMap
  unfold ordinaryChartDerivative
  rw [Geo06.CornerManifolds.orthantDerivative_eq_fderiv
      (chart_domain_open e d.open_source hfcont) (mem_chart_domain e hxe hfx)
      (hV.inter (hU.preimage L.continuous)) ⟨hxV, hxU'⟩ hcomp,
    fderiv_comp _ hHd' L.differentiableAt, hLx, hDer.symm, L.fderiv]
  intro z hz hzV
  have hzN : e.2.symm z ∈ N := by
    have h := hzV.1
    change z ∈ Subtype.val ⁻¹' V at h
    rw [hVeq] at h
    exact h.2
  change H (L z.val) = (d (f (e.2.symm z))).val
  rw [SmoothManifolds.CornerProducts.ordinaryCornerChart_inverse E c z hz.1]
  exact hNsub hzN

private theorem boundary_submersion_lineality {n m : ℕ} {a b : ModelKind} {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y]
    (S : SmoothManifold m a X) (T : SmoothManifold n b Y)
    (f : X → Y) (hf : IsSmoothMap S T f)
    (D : SmoothManifold (m - 1) .euclidean (intrinsicBoundary S))
    (hD : SmoothManifolds.BoundaryRegularLevelData.IsNaturalBoundaryStructure S D)
    (hsub : IsSubmersion D T (fun z => f z.val))
    (c : ModelChart m a X) (hc : c ∈ S.smoothStructure.val)
    (d : ModelChart n b Y) (hd : d ∈ T.smoothStructure.val) {x : X}
    (hx : x ∈ c.source) (hfx : f x ∈ d.source) (hbound : x ∈ intrinsicBoundary S) :
    let e := ordinaryCornerChart (ordinaryCoordinates m a) c
    Submodule.map (ordinaryChartDerivative e d f x).toLinearMap (modelLineality (e.2 x)) = ⊤ := by
  cases a with
  | euclidean =>
    have h := Geo06.IntrinsicBoundary.intrinsicBoundary_iff_chart S c hc x hx
    have he := h.mp hbound
    simp [modelFace] at he
  | halfSpace =>
    cases m with
    | zero =>
      have h := Geo06.IntrinsicBoundary.intrinsicBoundary_iff_chart S c hc x hx
      have he := h.mp hbound
      simp [modelFace, halfSpaceFace] at he
    | succ m =>
      let E := ordinaryCoordinates (m + 1) .halfSpace
      change Submodule.map (ordinaryChartDerivative (ordinaryCornerChart E c) d f x).toLinearMap
        (modelLineality ((ordinaryCornerChart E c).2 x)) = ⊤
      have hSurj := SmoothManifolds.BoundaryRegularLevels.boundary_chartDerivative_surjective
        S T D hD f hf ⟨x, hbound⟩ (hsub ⟨x, hbound⟩) c d hc hd hx hfx
      rw [ordinary_corner_jacobian S T E f hf c hc d hd hx hfx]
      apply Submodule.eq_top_iff'.mpr
      intro y
      obtain ⟨w, hw⟩ := hSurj y
      refine ⟨E.linearEquiv (Fin.snoc w 0), ?_, ?_⟩
      · intro i hi _
        have hi' : i.val < 1 := hi
        have hi0 : i = 0 := Fin.ext (by change i.val = 0; omega)
        subst i
        exact (SmoothManifolds.CornerProducts.halfSpaceOrthantLinear_zero m _).trans (Fin.snoc_last _ _)
      · simpa only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
          ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply] using hw

private theorem submersion_lineality {n m : ℕ} {a b : ModelKind} {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y]
    (S : SmoothManifold m a X) (T : SmoothManifold n b Y) (A : CornerManifold m X)
    (hA : A.atlas = cornerMaximalExtension
      (ordinaryCornerAtlas (ordinaryCoordinates m a) S.smoothStructure.val))
    (f : X → Y) (hf : IsSmoothMap S T f) (hsub : IsSubmersion S T f)
    (hboundary : BoundarySubmersion S T f)
    (x : X) (d : ModelChart n b Y) (hd : d ∈ T.smoothStructure.val) (hfx : f x ∈ d.source) :
    ∃ e ∈ A.atlas, x ∈ e.2.source ∧
      Submodule.map (ordinaryChartDerivative e d f x).toLinearMap (modelLineality (e.2 x)) = ⊤ := by
  obtain ⟨c, hc, hx⟩ := S.smoothStructure.property.1.1 x
  let E := ordinaryCoordinates m a
  let e := ordinaryCornerChart E c
  have he : e ∈ A.atlas := by
    rw [hA]
    exact (Geo06.CornerManifolds.maximalExtensionAt_isMaximal
      (SmoothManifolds.CornerProducts.ordinary_atlas E S.smoothStructure.property.1)).2
      ⟨c, hc, rfl⟩
  have hxe : x ∈ e.2.source := by rwa [ordinaryCornerChart_source]
  refine ⟨e, he, hxe, ?_⟩
  by_cases hbound : x ∈ intrinsicBoundary S
  · obtain ⟨D, hD, hb⟩ := hboundary
    exact boundary_submersion_lineality S T f hf D hD hb c hc d hd hx hfx hbound
  · have hdepth : modelDepth (e.2 x) = 0 := by
      rw [← Geo06.CornerDepth.depth_eq_chart (by simp) A.maximal.1 he hxe,
        ordinary_corner_depth S A hA]
      simp [hbound]
    have hline : modelLineality (e.2 x) = ⊤ := by
      apply Submodule.eq_top_iff'.mpr
      intro v i hi hix
      have hpos : 0 < modelDepth (e.2 x) :=
        Finset.card_pos.mpr ⟨i, by simp [activeCoordinates, hi, hix]⟩
      exact (Nat.ne_of_gt hpos hdepth).elim
    have hDerSurj : Surjective (SmoothManifolds.FiniteRegularityData.chartDerivative c d f x) :=
      (SmoothManifolds.MapClasses.chart_invariants S T f
        (SmoothManifolds.manifoldContDiff_of_le ⊤ 1 _ _ _ le_top hf) x c d hc hd hx hfx).2.2.mp
        (hsub x)
    rw [hline, Submodule.map_top, LinearMap.range_eq_top,
      ordinary_corner_jacobian S T E f hf c hc d hd hx hfx]
    exact hDerSurj.comp E.linearEquiv.symm.surjective

open private change_target_submersion from MathGenome.Internal.SmoothManifoldCalculus.Geo06.EhresmannWithBoundary

private theorem boundary_submersion_corner_pullback {m n n' : ℕ} {a b b' : ModelKind}
    {E B B' : Type u} [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace B']
    (S : SmoothManifold m a E) (T : SmoothManifold n b B) (T' : SmoothManifold n' b' B')
    (p : E → B) (hp : IsSmoothMap S T p) (H : IsFiberSubmersion S T p)
    (f : B' → B) (hf : IsSmoothMap T' T f) (hB' : intrinsicBoundary T' = ∅) :
    ∃ (T₀ : SmoothManifold n .euclidean B), IsSmoothMap T T₀ id ∧ IsSmoothMap T₀ T id ∧
    ∃ (A : CornerManifold n' B') (C : CornerManifold m E) (K : ProductCoordinateFamily n' m),
      A.atlas = cornerMaximalExtension (ordinaryCornerAtlas (ordinaryCoordinates n' b')
        T'.smoothStructure.val) ∧
      C.atlas = cornerMaximalExtension (ordinaryCornerAtlas (ordinaryCoordinates m a)
        S.smoothStructure.val) ∧
      StratumwiseMatching A.atlas C.atlas T₀.smoothStructure.val f p ∧
      ∃ R₀ : EmbeddedCornerSubset ⊤ (cornerMaximalExtension (productAtlas K A.atlas C.atlas))
          (fiberProduct f p) (n' + m - n),
        CornerPullbackProperty A.atlas C.atlas R₀.manifold.atlas ∧
        ∀ z : fiberProduct f p, depth R₀.manifold.atlas z = depth C.atlas z.val.2 ∧
          depth R₀.manifold.atlas z ≤ 1 := by
  let : T2Space B := T.topologicalManifold.hausdorff
  let : SecondCountableTopology B := T.topologicalManifold.secondCountable
  obtain ⟨T₀, hT₀, hT₀'⟩ :=
    Geo06.OpenSubmanifoldsAndProducts.exists_boundaryless_euclidean_smoothManifold T H.base_boundary
  have hp₀ : IsSmoothMap S T₀ p := smooth_comp (g := id) hp hT₀
  have hf₀ : IsSmoothMap T' T₀ f := smooth_comp (g := id) hf hT₀
  have hS₀ : IsSubmersion S T₀ p := change_target_submersion p hp H.submersion hT₀ hT₀'
  obtain ⟨D, hD, hSbd⟩ := H.boundary_submersion
  have hpb := smooth_comp (f := Subtype.val) (g := p) hD.1 hp
  have hSbd₀ : BoundarySubmersion S T₀ p :=
    ⟨D, hD, change_target_submersion (fun q : intrinsicBoundary S => p q.val) hpb hSbd hT₀ hT₀'⟩
  obtain ⟨A, hA, _⟩ := Geo06.CornerManifolds.ordinaryCorner_structure T' (ordinaryCoordinates n' b')
  obtain ⟨C, hC, _⟩ := Geo06.CornerManifolds.ordinaryCorner_structure S (ordinaryCoordinates m a)
  obtain ⟨K, hK⟩ := Geo06.CornerManifolds.productCoordinates_exists n' m
  have hpc := ordinary_source_smooth_as_corner S T₀ (ordinaryCoordinates m a) C hC p hp₀
  have hfc := ordinary_source_smooth_as_corner T' T₀ (ordinaryCoordinates n' b') A hA f hf₀
  have hmatch : StratumwiseMatching A.atlas C.atlas T₀.smoothStructure.val f p :=
    stratumwise_matching_of_lineality_surjective C.maximal.1 hpc
      (submersion_lineality S T₀ C hC p hp₀ hS₀ hSbd₀)
  refine ⟨T₀, hT₀, hT₀', A, C, K, hA, hC, hmatch, ?_⟩
  exact pullback_corner_depth S T' A C hA hC hB' T₀.smoothStructure.property.1 f p hfc hpc hmatch K hK

/-- Smoothness of a map between corner realizations implies smoothness in
the original ordinary atlases. -/
private theorem corner_smooth_is_ordinary {n m : ℕ} {a b : ModelKind}
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (S : SmoothManifold n a X) (T : SmoothManifold m b Y)
    {A : Set (CornerChart n X)} {B : Set (CornerChart m Y)}
    (E : ModelOrthantCoordinates n a) (F : ModelOrthantCoordinates m b)
    (hA : ordinaryCornerAtlas E S.smoothStructure.val ⊆ A)
    (hB : ordinaryCornerAtlas F T.smoothStructure.val ⊆ B)
    (f : X → Y) (hf : Specs.Geo06.CornerManifolds.CornerMapContDiffIn ⊤ A B f) :
    IsSmoothMap S T f := by
  intro x
  refine ⟨hf.1.continuousAt, ?_⟩
  intro c hc d hd hx hfx
  let e := ordinaryCornerChart E c
  let g := ordinaryCornerChart F d
  have hxe : x ∈ e.2.source := by rwa [ordinaryCornerChart_source]
  have hxg : f x ∈ g.2.source := by rwa [ordinaryCornerChart_source]
  have hdom : e.2 x ∈ {z | z ∈ e.2.target ∧ f (e.2.symm z) ∈ g.2.source} :=
    ⟨e.2.map_source hxe, by simpa only [e.2.left_inv hxe] using hxg⟩
  obtain ⟨U, hU, hxU, P, hP, heqP⟩ := hf.2 e (hA ⟨c, hc, rfl⟩)
    g (hB ⟨d, hd, rfl⟩) ⟨e.2 x, hdom⟩
  let L := E.linearEquiv
  let J := F.linearEquiv.symm
  refine ⟨L ⁻¹' U, hU.preimage L.continuous, hxU, fun z => J (P (L z)),
    J.contDiff.contDiffOn.comp (hP.comp L.contDiff.contDiffOn (fun _ hz => hz))
      (mapsTo_univ _ _), ?_⟩
  have hccont : ContinuousAt (fun y => (e.2 y).val) x :=
    continuous_subtype_val.continuousAt.comp
      (e.2.continuousOn.continuousAt (e.2.open_source.mem_nhds hxe))
  filter_upwards [e.2.open_source.mem_nhds hxe,
    hf.1.continuousAt.preimage_mem_nhds (g.2.open_source.mem_nhds hxg),
    hccont.preimage_mem_nhds (hU.mem_nhds hxU)] with y hy hy' hyU
  change f y ∈ g.2.source at hy'
  have hyMem : e.2 y ∈ {z | z ∈ e.2.target ∧ f (e.2.symm z) ∈ g.2.source} :=
    ⟨e.2.map_source hy, by simpa only [e.2.left_inv hy] using hy'⟩
  have hEq := heqP ⟨e.2 y, hyMem⟩ hyU
  change P ((e.2 y).val) = (g.2 (f (e.2.symm (e.2 y)))).val at hEq
  rw [e.2.left_inv hy] at hEq
  change J (P (L (c y).val)) = (d (f y)).val
  exact (congrArg J hEq).trans (F.linearEquiv.symm_apply_apply _)

open private composed_chart_compatible from MathGenome.Internal.SmoothManifoldCalculus.Geo06.CornerTransverseInverseImage

/-- A corner chart around a given point can use just the constraints that
are active at that point. -/
private theorem exists_depth_normalized_chart {n : ℕ} {X : Type u} [TopologicalSpace X]
    (A : SmoothManifolds.CornerData.CornerManifold n X) (x : X) :
    ∃ c ∈ A.atlas, x ∈ c.2.source ∧ c.1.val = depth A.atlas x := by
  obtain ⟨c, hc, hx⟩ := A.maximal.1.1 x
  have hsurj : ∀ z : Euclidean 0, ∃ v ∈ modelLineality (c.2 x),
      fderiv ℝ (fun _ : Euclidean n => (0 : Euclidean 0)) (c.2 x).val v = z := by
    intro z
    exact ⟨0, (modelLineality (c.2 x)).zero_mem, Subsingleton.elim _ _⟩
  obtain ⟨l, labels, _, Φ, hxΦ, _, _, hΦ, hΦinv, _⟩ :=
    Geo06.CornerTransverseInverseImage.regular_orthant_level_coordinates
      (show (1 : ℕ∞) ≤ ⊤ from le_top) isOpen_univ (mem_univ (c.2 x))
      isOpen_univ (mem_univ (c.2 x).val)
      (fun _ : Euclidean n => (0 : Euclidean 0)) contDiffOn_const hsurj
  let d : CornerChart n X := ⟨l, c.2.trans Φ⟩
  have hD := Geo06.CornerManifolds.maximalExtensionAt_isMaximal A.maximal.1
  have hEq := A.maximal.2 _ hD.1.1 hD.2
  have hd : d ∈ A.atlas := hEq ▸ composed_chart_compatible A.maximal.1 hc Φ hΦ hΦinv
  refine ⟨d, hd, ⟨hx, hxΦ⟩, ?_⟩
  rw [Geo06.CornerDepth.depth_eq_chart (by simp) A.maximal.1 hc hx]
  simpa [d, modelDepth] using Fintype.card_congr labels

open Specs.Geo06.ManifoldModels (MixedModelChartValue)
open Specs.Geo06.SmoothAtlases (chartToHalfSpace MixedContDiffCompatible
  IsMixedContDiffAtlas ModelTransitionContDiff)
open Specs.Geo06.CornerManifolds (CornerCompatibleAt maximalExtensionAt mixedOrdinaryCornerAtlas)
open private ordinary_transition_forward from MathGenome.Internal.SmoothManifoldCalculus.Geo06.CornerManifolds

private theorem ordinary_transition_backward {r : ℕ∞} {d : ℕ} {a b : ModelKind}
    {X : Type u} [TopologicalSpace X] (E : ModelOrthantCoordinates d a)
    (F : ModelOrthantCoordinates d b) {c : ModelChart d a X} {e : ModelChart d b X}
    (h : let g := (ordinaryCornerChart E c).2.symm.trans (ordinaryCornerChart F e).2
      OrthantMapContDiffOn r g.source (fun x => g x.val)) :
    ModelMapContDiffOn r (c.symm.trans e).source (fun x => (c.symm.trans e) x.val) := by
  let c' := ordinaryCornerChart E c
  let e' := ordinaryCornerChart F e
  let g := c'.2.symm.trans e'.2
  have hmem (z : (c.symm.trans e).source) : E.homeomorph z.val ∈ g.source := by
    let x := c.symm z.val
    have hx : x ∈ c.source := c.map_target z.property.1
    have hx' : x ∈ c'.2.source := by rwa [ordinaryCornerChart_source]
    have he' : x ∈ e'.2.source := by rw [ordinaryCornerChart_source]; exact z.property.2
    have hcz : c'.2 x = E.homeomorph z.val := by
      change E.homeomorph (c x) = E.homeomorph z.val
      rw [c.right_inv z.property.1]
    rw [← hcz]
    refine ⟨c'.2.map_source hx', ?_⟩
    change c'.2.symm (c'.2 x) ∈ e'.2.source
    rw [c'.2.left_inv hx']
    exact he'
  have heq (z : (c.symm.trans e).source) :
      (g (E.homeomorph z.val)).val = F.linearEquiv ((c.symm.trans e) z.val).val := by
    let x := c.symm z.val
    have hx : x ∈ c'.2.source := by rw [ordinaryCornerChart_source]; exact c.map_target z.property.1
    have hcz : c'.2 x = E.homeomorph z.val := by
      change E.homeomorph (c x) = E.homeomorph z.val
      rw [c.right_inv z.property.1]
    change (e'.2 (c'.2.symm (E.homeomorph z.val))).val = F.linearEquiv (e x).val
    rw [← hcz, c'.2.left_inv hx]
    rfl
  intro x
  obtain ⟨U, hU, hxU, H, hH, hEq⟩ := h ⟨E.homeomorph x.val, hmem x⟩
  refine ⟨E.linearEquiv ⁻¹' U, hU.preimage E.linearEquiv.continuous, hxU,
    (fun z => F.linearEquiv.symm (H (E.linearEquiv z))),
    F.linearEquiv.symm.contDiff.contDiffOn.comp
      (hH.comp E.linearEquiv.contDiff.contDiffOn (fun _ hz => hz)) (mapsTo_univ _ _), ?_⟩
  intro z hz
  have hj := hEq ⟨E.homeomorph z.val, hmem z⟩ hz
  change H (E.linearEquiv z.val.val) = (g (E.homeomorph z.val)).val at hj
  rw [heq z] at hj
  change F.linearEquiv.symm (H (E.linearEquiv z.val.val)) = _
  rw [hj, F.linearEquiv.symm_apply_apply]

private theorem mixed_compatible_iff_corner {n : ℕ} {X : Type u} [TopologicalSpace X]
    (c d : MixedModelChartValue n X) :
    MixedContDiffCompatible ⊤ c d ↔
      CornerCompatibleAt ⊤ (ordinaryCornerChart (ordinaryCoordinates n c.1) c.2)
        (ordinaryCornerChart (ordinaryCoordinates n d.1) d.2) := by
  let E := ordinaryCoordinates n c.1
  let F := ordinaryCoordinates n d.1
  let e := (ordinaryCornerChart E c.2).2.symm.trans (ordinaryCornerChart F d.2).2
  let g := c.2.symm.trans d.2
  have h₁ : g.symm = d.2.symm.trans c.2 := by
    simp only [g, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.symm_symm]
  have h₂ : e.symm = (ordinaryCornerChart F d.2).2.symm.trans (ordinaryCornerChart E c.2).2 := by
    simp only [e, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.symm_symm]
  change (ModelMapContDiffOn ⊤ g.source (fun x => g x.val) ∧
    ModelMapContDiffOn ⊤ g.symm.source (fun x => g.symm x.val)) ↔
      (OrthantMapContDiffOn ⊤ e.source (fun x => e x.val) ∧
        OrthantMapContDiffOn ⊤ e.symm.source (fun x => e.symm x.val))
  rw [h₁, h₂]
  exact and_congr
    ⟨ordinary_transition_forward _ _, ordinary_transition_backward _ _⟩
    ⟨ordinary_transition_forward _ _, ordinary_transition_backward _ _⟩

private theorem corner_chart_is_ordinary {n : ℕ} {X : Type u} [TopologicalSpace X]
    (c : CornerChart n X) (hc : c.1.val ≤ 1) :
    ∃ d : MixedModelChartValue n X, ordinaryCornerChart (ordinaryCoordinates n d.1) d.2 = c := by
  obtain ⟨l, h⟩ := c
  have aux (a : ModelKind) (ha : modelConstraintCount n a = l) :
      ∃ d : MixedModelChartValue n X,
        ordinaryCornerChart (ordinaryCoordinates n d.1) d.2 = ⟨l, h⟩ := by
    subst l
    let e := (ordinaryCoordinates n a).homeomorph
    refine ⟨⟨a, h.trans e.symm.toOpenPartialHomeomorph⟩, ?_⟩
    change (⟨_, (h.trans e.symm.toOpenPartialHomeomorph).trans e.toOpenPartialHomeomorph⟩ :
      CornerChart n X) = ⟨_, h⟩
    rw [OpenPartialHomeomorph.trans_assoc, ← Homeomorph.trans_toOpenPartialHomeomorph,
      Homeomorph.symm_trans_self, Homeomorph.refl_toOpenPartialHomeomorph,
      OpenPartialHomeomorph.trans_refl]
  by_cases hz : l.val = 0
  · apply aux .euclidean
    apply Fin.ext
    cases n <;> exact hz.symm
  · apply aux .halfSpace
    apply Fin.ext
    cases n with
    | zero => exact (hz (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ l.isLt))).elim
    | succ n =>
      change 1 = l.val
      change l.val ≤ 1 at hc
      omega

/-- An atlas of depth at most one admits an ordinary half-space realization. -/
private theorem ordinary_realization_of_depth {n : ℕ} {X : Type u} [TopologicalSpace X]
    (A : CornerManifold n X) (hDepth : ∀ x : X, depth A.atlas x ≤ 1) :
    ∃ S : SmoothManifold n .halfSpace X, A.atlas = cornerMaximalExtension
      (ordinaryCornerAtlas (ordinaryCoordinates n .halfSpace) S.smoothStructure.val) := by
  let F (c : MixedModelChartValue n X) :=
    ordinaryCornerChart (ordinaryCoordinates n c.1) c.2
  let C : Set (MixedModelChartValue n X) := {c | F c ∈ A.atlas}
  have hC : IsMixedContDiffAtlas ⊤ C := by
    refine ⟨?_, fun c hc d hd => (mixed_compatible_iff_corner c d).mpr (A.maximal.1.2 _ hc _ hd)⟩
    intro x
    obtain ⟨c, hc, hx, he⟩ := exists_depth_normalized_chart A x
    obtain ⟨d, hd⟩ := corner_chart_is_ordinary c (he.symm ▸ hDepth x)
    refine ⟨d, ?_, ?_⟩
    · change ordinaryCornerChart (ordinaryCoordinates n d.1) d.2 ∈ A.atlas
      rwa [hd]
    · rw [← ordinaryCornerChart_source (ordinaryCoordinates n d.1), hd]
      exact hx
  obtain ⟨e, he, _, hreg⟩ := Geo06.ManifoldModels.exists_euclideanHalfSpaceChart n
  let D := chartToHalfSpace e '' C
  have hD : IsContDiffAtlas ⊤ D :=
    (Geo06.SmoothAtlases.isMixedContDiffAtlas_iff_halfSpace he (hreg ⊤) C).mp hC
  have hDmax := Geo06.SmoothAtlases.maximalExtension_isMaximal hD
  let S : SmoothManifold n .halfSpace X :=
    ⟨⟨A.hausdorff, A.secondCountable, D, hD.1⟩, ⟨_, hDmax⟩⟩
  refine ⟨S, ?_⟩
  let G := ordinaryCornerAtlas (ordinaryCoordinates n .halfSpace) S.smoothStructure.val
  have hG : IsCornerAtlas ⊤ G := SmoothManifolds.CornerProducts.ordinary_atlas _ hDmax.1
  have hGmem : G ⊆ A.atlas := by
    rintro _ ⟨c, hc, rfl⟩
    let d : MixedModelChartValue n X := ⟨.halfSpace, c⟩
    have hd (b : MixedModelChartValue n X) (hb : b ∈ C) :
        CornerCompatibleAt ⊤ (F d) (F b) :=
      (mixed_compatible_iff_corner d b).mp
        ((Geo06.SmoothAtlases.mixedContDiffCompatible_iff_halfSpace he (hreg ⊤) d b).mpr
          (hc _ (mem_image_of_mem _ hb)))
    have hcover : ∀ x : X, ∃ k ∈ F '' C, x ∈ k.2.source := by
      intro x
      obtain ⟨k, hk, hx⟩ := hC.1 x
      exact ⟨F k, mem_image_of_mem _ hk, by rwa [ordinaryCornerChart_source]⟩
    have hD' := Geo06.CornerManifolds.maximalExtensionAt_isMaximal A.maximal.1
    rw [← A.maximal.2 _ hD'.1.1 hD'.2]
    intro k hk
    exact SmoothManifolds.Corners.cornerCompatible_of_cover hcover
      (by rintro _ ⟨b, hb, rfl⟩; exact hd b hb)
      (by rintro _ ⟨b, hb, rfl⟩; exact A.maximal.1.2 _ hk _ hb)
  exact (A.maximal.2 _ (Geo06.CornerManifolds.maximalExtensionAt_isMaximal hG).1.1
    (fun c hc d hd => A.maximal.1.2 _ hc _ (hGmem hd))).symm

open Specs.Geo06.CornerManifolds (CornerMapContDiffIn)

private theorem ordinary_map_as_corner {n m : ℕ} {a b : ModelKind}
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (S : SmoothManifold n a X) (T : SmoothManifold m b Y)
    (A : CornerManifold n X) (B : CornerManifold m Y)
    (E : ModelOrthantCoordinates n a) (F : ModelOrthantCoordinates m b)
    (hA : A.atlas = cornerMaximalExtension (ordinaryCornerAtlas E S.smoothStructure.val))
    (hB : B.atlas = cornerMaximalExtension (ordinaryCornerAtlas F T.smoothStructure.val))
    (f : X → Y) (hf : IsSmoothMap S T f) :
    CornerMapContDiffIn ⊤ A.atlas B.atlas f := by
  have h := ordinary_source_smooth_as_corner S T E A hA f hf
  have hcover := (SmoothManifolds.CornerProducts.ordinary_atlas F T.smoothStructure.property.1).1
  refine ⟨h.1, fun c hc d hd => ?_⟩
  rw [hB] at hd
  apply SmoothManifolds.CornerProducts.coordinateSmooth_target_of_cover hcover c d hd f h.1
  rintro _ ⟨e, he, rfl⟩ x
  have hx : f (c.2.symm x.val) ∈ e.source := by
    rw [← ordinaryCornerChart_source F e]
    exact x.property.2
  obtain ⟨U, hU, hp, H, hH, hEq⟩ := h.2 c hc e he ⟨x.val, x.property.1, hx⟩
  refine ⟨U, hU, hp, (fun z => F.linearEquiv (H z)),
    F.linearEquiv.contDiff.contDiffOn.comp hH (mapsTo_univ _ _), ?_⟩
  intro y hy
  have hye : f (c.2.symm y.val) ∈ e.source := by
    rw [← ordinaryCornerChart_source F e]
    exact y.property.2
  change F.linearEquiv (H y.val.val) = ((ordinaryCornerChart F e).2 (f (c.2.symm y.val))).val
  rw [hEq ⟨y.val, y.property.1, hye⟩ hy]
  rfl


private theorem corner_generators_subset {n : ℕ} {a : ModelKind} {X : Type u} [TopologicalSpace X]
    (S : SmoothManifold n a X) (A : CornerManifold n X) (E : ModelOrthantCoordinates n a)
    (hA : A.atlas = cornerMaximalExtension (ordinaryCornerAtlas E S.smoothStructure.val)) :
    ordinaryCornerAtlas E S.smoothStructure.val ⊆ A.atlas := by
  rw [hA]
  exact (Geo06.CornerManifolds.maximalExtensionAt_isMaximal
    (SmoothManifolds.CornerProducts.ordinary_atlas E S.smoothStructure.property.1)).2

private theorem boundary_submersion_ordinary_pullback {m n n' : ℕ} {a b b' : ModelKind}
    {E B B' : Type u} [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace B']
    (S : SmoothManifold m a E) (T : SmoothManifold n b B) (T' : SmoothManifold n' b' B')
    (p : E → B) (hp : IsSmoothMap S T p) (H : IsFiberSubmersion S T p)
    (f : B' → B) (hf : IsSmoothMap T' T f) (hB' : intrinsicBoundary T' = ∅) :
    ∃ R : SmoothManifold (n' + m - n) .halfSpace (fiberProduct f p),
      IsSharedCornerPullback S T T' f p R ∧
      IsSmoothMap R T' (pullbackFst (f := f) (p := p)) ∧
      IsSmoothMap R S (pullbackSnd (f := f) (p := p)) ∧
      HasSmoothPullbackProperty S T' f p R ∧
      intrinsicBoundary R = pullbackSnd ⁻¹' intrinsicBoundary S := by
  obtain ⟨T₀, h₀, h₀', A, C, K, hA, hC, hmatch, R₀, hprop, hdepth⟩ :=
    boundary_submersion_corner_pullback S T T' p hp H f hf hB'
  obtain ⟨Q, hQ⟩ := Geo06.CornerManifolds.smooth_specialization.2 R₀.manifold
  obtain ⟨R, hR⟩ := ordinary_realization_of_depth Q (fun z => by rw [hQ]; exact (hdepth z).2)
  let E₁ := ordinaryCoordinates n' b'
  let E₂ := ordinaryCoordinates m a
  let E₃ := ordinaryCoordinates (n' + m - n) .halfSpace
  have hprop' : CornerPullbackProperty A.atlas C.atlas Q.atlas := by rwa [hQ]
  have hA' := corner_generators_subset T' A E₁ hA
  have hC' := corner_generators_subset S C E₂ hC
  have hR' := corner_generators_subset R Q E₃ hR
  have hπ := corner_smooth_is_ordinary R T' E₃ E₁ hR' hA' _ hprop'.1
  have hF := corner_smooth_is_ordinary R S E₃ E₂ hR' hC' _ hprop'.2.1
  refine ⟨R, ⟨T₀, h₀, h₀', A, C, E₁, E₂, E₃, K, hA, hC, hmatch, R₀, hQ.symm.trans hR, hdepth⟩,
    hπ, hF, ?_, ?_⟩
  · intro j k X _ X₀ g
    refine ⟨fun hg => ⟨smooth_comp hg hπ, smooth_comp hg hF⟩, ?_⟩
    rintro ⟨h₁, h₂⟩
    let E₀ := ordinaryCoordinates j k
    obtain ⟨X₁, hX₁, hX₁'⟩ := Geo06.CornerManifolds.ordinaryCorner_structure X₀ E₀
    have h₁' := ordinary_map_as_corner X₀ T' X₁ A E₀ E₁ hX₁ hA _ h₁
    have h₂' := ordinary_map_as_corner X₀ S X₁ C E₀ E₂ hX₁ hC _ h₂
    exact corner_smooth_is_ordinary X₀ R E₀ E₃ hX₁' hR' _ (hprop'.2.2 X₁ g h₁' h₂')
  · ext z
    have h := (hdepth z).1
    rw [← hQ, ordinary_corner_depth R Q hR, ordinary_corner_depth S C hC] at h
    change z ∈ intrinsicBoundary R ↔ pullbackSnd z ∈ intrinsicBoundary S
    by_cases ha : z ∈ intrinsicBoundary R <;>
      by_cases hb : pullbackSnd z ∈ intrinsicBoundary S <;> simp_all

end Corners

private theorem smooth_const {j k : ℕ} {a b : ModelKind}
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (R : SmoothManifold j a X) (S : SmoothManifold k b Y) (y : Y) :
    IsSmoothMap R S (fun _ => y) :=
  fun _ => ⟨continuousAt_const, fun _ _ d _ _ _ =>
    ⟨univ, isOpen_univ, mem_univ _, fun _ => (d y).val, contDiffOn_const, Filter.EventuallyEq.rfl⟩⟩

private theorem transported_ray_match {X X' Y Y' : Type u}
    [AddCommGroup X] [Module ℝ X] [AddCommGroup X'] [Module ℝ X']
    [AddCommGroup Y] [Module ℝ Y] [AddCommGroup Y'] [Module ℝ Y']
    {r' r : ℕ} (h : r' = r) (e : Y' ≃ₗ[ℝ] Y) (A : X' ≃ₗ[ℝ] X)
    (I' : X' ≃ₗ[ℝ] Y') (I : X ≃ₗ[ℝ] Y)
    (hcomm : ∀ w, I (A w) = e (I' w))
    (q' : Module.Ray ℝ (⋀[ℝ]^r' Y')) (q : Module.Ray ℝ (⋀[ℝ]^r Y))
    (hq : RaysMatch h e q' q) :
    RaysMatch h A (Module.Ray.map (exteriorEquiv r' I'.symm) q')
      (Module.Ray.map (exteriorEquiv r I.symm) q) := by
  subst r'
  change Module.Ray.map (exteriorEquiv r e) q' = q at hq
  change Module.Ray.map (exteriorEquiv r A) (Module.Ray.map (exteriorEquiv r I'.symm) q') = _
  have he : I'.symm.trans A = e.trans I.symm := by
    ext w
    exact I.injective (by simpa only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply] using (hcomm (I'.symm w)))
  rw [← exterior_ray_map_trans, he, exterior_ray_map_trans, hq]

private theorem regular_cast_field {d : ℕ} {a : ModelKind}
    {X : Type u} [TopologicalSpace X] {R : SmoothManifold d a X}
    (C : CotangentBundle R) {k k' : ℕ} (h : k = k') (ω : Field R k)
    (hω : IsRegularField C ⊤ k ω) : IsRegularField C ⊤ k' (castFieldDegree h ω) := by
  subst k'
  exact hω

private theorem eval_cast_pullback {d e : ℕ} {a b : ModelKind}
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (R : SmoothManifold d a X) (S : SmoothManifold e b Y) (f : X → Y)
    (L : ∀ x, TangentSpace R x →ₗ[ℝ] TangentSpace S (f x))
    {k k' : ℕ} (h : k = k') (ω : Field S k)
    (x : X) (w : Fin k' → TangentSpace R x) :
    evaluate (TangentSpace R x) k'
      (castFieldDegree (S := R) h (pullbackField R S f L ω) x) w =
      evaluate (TangentSpace S (f x)) k (ω (f x)) (fun i => L x (w (Fin.cast h i))) := by
  subst k'
  exact Geo06.FormPullback.pullback_apply R S f L k ω x w

private theorem map_append_cast {X Y : Type u} {r' r l : ℕ} (h : r' = r)
    (L : X → Y) (v : Fin l → X) (w : Fin r' → X) :
    (fun i : Fin (l + r) => L (Fin.append v w (Fin.cast (congrArg (l + ·) h.symm) i))) =
      Fin.append (fun i => L (v i)) (fun i => L (w (Fin.cast h.symm i))) := by
  subst r'
  funext i
  refine Fin.addCases ?_ ?_ i
  · intro j
    exact congrArg L (Fin.append_left v w j) |>.trans
      (Fin.append_left (fun i => L (v i)) (fun i => L (w i)) j).symm
  · intro j
    exact congrArg L (Fin.append_right v w j) |>.trans
      (Fin.append_right (fun i => L (v i)) (fun i => L (w i)) j).symm

private theorem integral_eq_of_matching_top_forms
    {r' r : ℕ} (h : r' = r) {a b : ModelKind} {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y]
    (R : SmoothManifold r' a X) (S : SmoothManifold r b Y)
    (g : Diffeomorph R.smoothStructure.val S.smoothStructure.val)
    (A : ∀ x, TangentSpace R x ≃ₗ[ℝ] TangentSpace S (g.toEquiv x))
    (hA : ∀ x, IsDifferential R S g.toEquiv x (A x).toLinearMap)
    (q' : Orientation R) (q : Orientation S)
    (hori : ∀ x, RaysMatch h (A x) (q'.val x) (q.val (g.toEquiv x)))
    (η' : CompactTopForm R) (η : CompactTopForm S)
    (hform : ∀ (x : X) (w : Fin r' → TangentSpace R x),
      evaluate (TangentSpace R x) r' (η'.field x) w =
        evaluate (TangentSpace S (g.toEquiv x)) r (η.field (g.toEquiv x))
          (fun j => A x (w (Fin.cast h.symm j)))) :
    integralValue q' η' = integralValue q η := by
  classical
  subst r'
  have hsign (x : X) : orientationSign q' q (f := g.toEquiv) A x = true := by
    have hx : Module.Ray.map (determinantMap r (A x)) (q'.val x) = q.val (g.toEquiv x) :=
      hori x
    simp [orientationSign, hx]
  have hfield : η'.field = pullbackField R S g.toEquiv (fun x => (A x).toLinearMap) η.field := by
    obtain ⟨C⟩ := Geo06.CotangentBundles.exists_cotangent R
    funext x
    apply (Geo06.DifferentialForms.fiber_evaluation_bijective C x r).injective
    ext w
    exact (hform x w).trans (Geo06.FormPullback.pullback_apply R S g.toEquiv
      (fun x => (A x).toLinearMap) r η.field x w).symm
  simpa [signValue] using
    Geo06.OrientedIntegration.constant_sign_substitution R S g q' q A hA true hsign
      (integralValue q') (integralValue q) (Geo06.OrientedIntegration.integral_spec q')
      (Geo06.OrientedIntegration.integral_spec q) η η' hfield

private def tangentTransport {d : ℕ} {c : ModelKind} {Y : Type u} [TopologicalSpace Y]
    (S : SmoothManifold d c Y) {y z : Y} (h : y = z) (v : TangentSpace S y) :
    TangentSpace S z :=
  cast (congrArg (TangentSpace S) h) v

private theorem tangentTransport_trans
    {d : ℕ} {c : ModelKind} {Y : Type u} [TopologicalSpace Y] (S : SmoothManifold d c Y)
    {x y z : Y} (h : x = y) (k : y = z) (v : TangentSpace S x) :
    tangentTransport S (h.trans k) v = tangentTransport S k (tangentTransport S h v) := by
  subst y z
  rfl

private theorem differential_congr_map {d e : ℕ} {a b : ModelKind}
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (R : SmoothManifold d a X) (S : SmoothManifold e b Y)
    {f g : X → Y} (h : f = g) (hf : IsSmoothMap R S f) (hg : IsSmoothMap R S g)
    (x : X) (v : TangentSpace R x) :
    tangentTransport S (congrFun h x) (differentialValue R S f hf x v) =
      differentialValue R S g hg x v := by
  subst g
  rfl

private theorem differential_transport_base {d e : ℕ} {a b : ModelKind}
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (R : SmoothManifold d a X) (S : SmoothManifold e b Y)
    {f : X → Y} (hf : IsSmoothMap R S f)
    {x y : X} (h : x = y) (v : TangentSpace R x) :
    tangentTransport S (congrArg f h) (differentialValue R S f hf x v) =
      differentialValue R S f hf y (tangentTransport R h v) := by
  subst y
  rfl

private theorem linearMap_transport_apply
    {d : ℕ} {a : ModelKind} {Y : Type u} [TopologicalSpace Y]
    (S : SmoothManifold d a Y) {y z : Y} (h : y = z)
    {L : Type u} [AddCommGroup L] [Module ℝ L]
    (A : L →ₗ[ℝ] TangentSpace S y) (v : L) :
    (Eq.rec (motive := fun w _ => L →ₗ[ℝ] TangentSpace S w) A h) v =
      tangentTransport S h (A v) := by
  subst z
  rfl

section LocalSections

open SmoothManifolds.BoundaryData SmoothManifolds.BoundaryRegularLevelData
open private local_trivialization smooth_open_inclusion from MathGenome.Internal.SmoothManifoldCalculus.Geo06.EhresmannWithBoundary
open private smooth_into_open from MathGenome.Internal.SmoothManifoldCalculus.Geo06.SubmersionCoordinateTransport
open private smooth_into_immersed_subset from MathGenome.Internal.SmoothManifoldCalculus.Geo06.BoundarySubmersionFibers

private theorem open_inclusion_submersion {n : ℕ} {a : ModelKind} {X : Type u}
    [TopologicalSpace X] (S : SmoothManifold n a X) {U : Set X} (hU : IsOpen U)
    (R : SmoothManifold n a U)
    (hR : R.smoothStructure.val = maximalExtension (⊤ : ℕ∞)
      (openSubsetAtlas S.smoothStructure.val U hU)) :
    IsSubmersion R S Subtype.val := by
  intro x
  obtain ⟨c, hc, hx⟩ := S.smoothStructure.property.1.1 x.val
  let d := c.subtypeRestr (s := ⟨U, hU⟩) ⟨x⟩
  have hd : d ∈ R.smoothStructure.val := by
    rw [hR]
    exact SmoothManifolds.subset_maximalExtension
      (SmoothManifolds.openSubsetAtlas_isContDiffAtlas _ _ S.smoothStructure.property.1 U hU)
      ⟨⟨x⟩, c, hc, rfl⟩
  have hxd : x ∈ d.source := by
    simpa only [d, OpenPartialHomeomorph.subtypeRestr_source, Set.mem_preimage] using hx
  have hi := smooth_open_inclusion hR
  apply (SmoothManifolds.MapClasses.chart_invariants R S Subtype.val
    (SmoothManifolds.manifoldContDiff_of_le ⊤ 1 _ _ _ le_top hi)
    x d c hd hc hxd hx).2.2.mpr
  have hDiff : SmoothManifolds.FiniteRegularityData.chartDerivative d c Subtype.val x =
      ContinuousLinearMap.id ℝ (Euclidean n) := by
    apply SmoothManifolds.FiniteRegularity.coordinateDerivative_eq d _ x hxd _
    refine ⟨id, hasFDerivAt_id _, Filter.Eventually.of_forall ?_⟩
    intro y
    rfl
  exact (congrArg (fun L : Euclidean n →L[ℝ] Euclidean n => Surjective L) hDiff).mpr
    Function.surjective_id

private theorem differential_surjective_congr {m n : ℕ} {a b : ModelKind} {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] (S : SmoothManifold m a X)
    (T : SmoothManifold n b Y) {f g : X → Y} (h : f = g)
    (hf : IsSmoothMap S T f) (hg : IsSmoothMap S T g) (x : X) :
    Surjective (differentialValue S T f hf x) ↔ Surjective (differentialValue S T g hg x) := by
  subst g
  rfl

private theorem submersion_of_local_section {m n : ℕ} {a b : ModelKind} {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] (S : SmoothManifold m a X)
    (T : SmoothManifold n b Y) {U : Set Y} (hU : IsOpen U) (W : SmoothManifold n b U)
    (hW : W.smoothStructure.val = maximalExtension (⊤ : ℕ∞)
      (openSubsetAtlas T.smoothStructure.val U hU))
    (g : X → Y) (hg : IsSmoothMap S T g) (s : U → X) (hs : IsSmoothMap W S s)
    (hsec : g ∘ s = Subtype.val) (y : U) :
    IsSubmersionAt S T g (s y) := by
  have hinc := smooth_open_inclusion hW
  have hsurj := (Geo06.ManifoldMapClasses.smooth_tangent_invariants W T Subtype.val hinc y).2.2.mp
    (open_inclusion_submersion T hU W hW y)
  obtain ⟨hgs, hcomp⟩ := Geo06.TangentDifferential.differential_comp_eq W S T s g hs hg y
  have hall := (differential_surjective_congr W T hsec hgs hinc y).mpr hsurj
  rw [hcomp] at hall
  exact (Geo06.ManifoldMapClasses.smooth_tangent_invariants S T g hg (s y)).2.2.mpr
    (fun v => let ⟨u, hu⟩ := hall v; ⟨differentialValue W S s hs y u, hu⟩)

private theorem pullback_has_local_section {m n n' : ℕ} {a b b' c : ModelKind}
    {E B B' : Type u} [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace B']
    (S : SmoothManifold m a E) (T : SmoothManifold n b B) (T' : SmoothManifold n' b' B')
    (p : E → B) (hp : IsSmoothMap S T p) (V : VerticalTangentBundle S T p hp)
    (H : IsFiberSubmersion S T p) (f : B' → B) (hf : IsSmoothMap T' T f)
    (R : SmoothManifold (n' + m - n) c (fiberProduct f p))
    (hR : HasSmoothPullbackProperty S T' f p R) (z : fiberProduct f p) :
    ∃ (U : Set B') (hU : IsOpen U) (y : U) (W : SmoothManifold n' b' U),
      W.smoothStructure.val = maximalExtension (⊤ : ℕ∞)
        (openSubsetAtlas T'.smoothStructure.val U hU) ∧
      ∃ s : U → fiberProduct f p, IsSmoothMap W R s ∧ s y = z ∧
        pullbackFst ∘ s = Subtype.val ∧
        (pullbackSnd z ∈ intrinsicBoundary S →
          ∀ x, pullbackSnd (s x) ∈ intrinsicBoundary S) := by
  let b := f z.val.1
  let e : fiber p b := ⟨z.val.2, z.property.symm⟩
  obtain ⟨G⟩ := Geo06.OrientedFiberIntegral.fiber_geometry hp H V b
  obtain ⟨D, hD, hDs⟩ := H.boundary_submersion
  have htest : Specs.Geo06.SubmersionCoordinateTransport.FiberMapProperty S p b G.manifold := by
    refine ⟨⟨G.tangent.inclusion_smooth, fun q u v h => ?_⟩,
      fun W g hg => (G.smoothness W g).mpr hg⟩
    apply (G.tangent.equiv q).injective
    apply Subtype.ext
    exact (G.tangent.equiv_eq q u).trans (h.trans (G.tangent.equiv_eq q v).symm)
  obtain ⟨U, hU, hb, hpre, U₀, W₀, hU₀, hW₀, _, P, hP, Φ, hover, hcenter, hface⟩ :=
    local_trivialization S T p hp H.base_boundary H.proper H.submersion
      D hD hDs b G.manifold htest G.boundary
  let U' := f ⁻¹' U
  have hU' : IsOpen U' := hU.preimage (continuous_iff_continuousAt.mpr (fun x => (hf x).1))
  let y : U' := ⟨z.val.1, hb⟩
  obtain ⟨W, _, hW, hInc, _⟩ := Geo06.OpenSubmanifoldsAndProducts.exists_openSubset_smoothManifold T' U' hU'
  let fU (u : U') : U := ⟨f u.val, u.property⟩
  have hfU : IsSmoothMap W U₀ fU := smooth_into_open hU₀ fU (smooth_comp (f := Subtype.val) (g := f) hInc hf)
  let pair (u : U') : U × fiber p b := (fU u, e)
  have hpair : IsSmoothMap W P pair := (hP.2.2 W pair).mpr ⟨hfU, smooth_const W G.manifold e⟩
  have hΦ : IsSmoothMap P W₀ Φ.toEquiv := Φ.contDiff_toFun
  let s (u : U') : fiberProduct f p := ⟨(u.val, (Φ.toEquiv (pair u)).val), (hover (pair u)).symm⟩
  have hS : IsSmoothMap W S (pullbackSnd ∘ s) :=
    smooth_comp (f := Φ.toEquiv ∘ pair) (g := Subtype.val)
      (smooth_comp (f := pair) (g := Φ.toEquiv) hpair hΦ) (smooth_open_inclusion hW₀)
  refine ⟨U', hU', y, W, hW, s, (hR W s).mpr ⟨hInc, hS⟩, ?_, rfl, ?_⟩
  · apply Subtype.ext
    exact Prod.ext rfl (hcenter (pair y) rfl)
  · intro hz u
    exact (hface (pair u)).mpr (Set.ext_iff.mp G.boundary e |>.mpr hz)

private theorem pullback_submersion {m n n' : ℕ} {a b b' c : ModelKind}
    {E B B' : Type u} [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace B']
    (S : SmoothManifold m a E) (T : SmoothManifold n b B) (T' : SmoothManifold n' b' B')
    (p : E → B) (hp : IsSmoothMap S T p) (V : VerticalTangentBundle S T p hp)
    (H : IsFiberSubmersion S T p) (f : B' → B) (hf : IsSmoothMap T' T f) (hB' : intrinsicBoundary T' = ∅)
    (R : SmoothManifold (n' + m - n) c (fiberProduct f p))
    (hπ : IsSmoothMap R T' (pullbackFst (f := f) (p := p)))
    (hR : HasSmoothPullbackProperty S T' f p R)
    (hface : intrinsicBoundary R = pullbackSnd ⁻¹' intrinsicBoundary S) :
    IsFiberSubmersion R T' (pullbackFst (f := f) (p := p)) := by
  let : T2Space B := T.topologicalManifold.hausdorff
  let π : fiberProduct f p → B' := pullbackFst
  have hLoc := pullback_has_local_section S T T' p hp V H f hf R hR
  refine ⟨hB', ?_, ?_, pullback_projection_proper
    (continuous_iff_continuousAt.mpr (fun x => (hp x).1))
    (continuous_iff_continuousAt.mpr (fun x => (hf x).1)) H.proper⟩
  · intro z
    obtain ⟨U, hU, y, W, hW, s, hs, hz, hsec, _⟩ := hLoc z
    exact hz ▸ submersion_of_local_section R T' hU W hW π hπ s hs hsec y
  · obtain ⟨D, hD⟩ := SmoothManifolds.BoundaryRegularLevels.natural_boundary_exists R
    let g : intrinsicBoundary R → B' := π ∘ Subtype.val
    have hg : IsSmoothMap D T' g := smooth_comp hD.1 hπ
    have hImm : IsImmersion D R Subtype.val := fun x =>
      (Geo06.ManifoldMapClasses.smooth_tangent_invariants D R Subtype.val hD.1 x).2.1.mpr
        (SmoothManifolds.BoundaryRegularLevels.natural_boundary_inclusion_injective R D hD x _
          (Geo06.TangentDifferential.differential_spec D R Subtype.val hD.1 x))
    refine ⟨D, hD, ?_⟩
    intro z
    obtain ⟨U, hU, y, W, hW, s, hs, hz, hsec, hsface⟩ := hLoc z.val
    let s' (u : U) : intrinsicBoundary R := ⟨s u, by
      rw [hface]
      exact hsface ((Set.ext_iff.mp hface z.val).mp z.property) u⟩
    have hs' : IsSmoothMap W D s' := smooth_into_immersed_subset D R hD.1 hImm W s' hs
    have hsz : s' y = z := Subtype.ext hz
    exact hsz ▸ submersion_of_local_section D T' hU W hW g hg s' hs' hsec y

end LocalSections

section BundleFactor

open SmoothManifolds.BundleData SmoothManifolds.ConstantRankData
open Bundle (TotalSpace)
open private smooth_factor_through_inclusion from MathGenome.Internal.SmoothManifoldCalculus.Geo06.VerticalBundle

/-- Smoothness of a fiberwise equivalence into a pulled-back bundle is detected
after an injective smooth inclusion into a pulled-back ambient bundle. -/
private theorem bundle_pullback_equiv_smooth {n m r s t : ℕ} {a b : ModelKind}
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {S : SmoothManifold n a X} {T : SmoothManifold m b Y}
    {ι κ ξ : Type u} {A B : X → Type u} {C : Y → Type u}
    [∀ x, AddCommGroup (A x)] [∀ x, Module ℝ (A x)]
    [∀ x, AddCommGroup (B x)] [∀ x, Module ℝ (B x)]
    [∀ y, AddCommGroup (C y)] [∀ y, Module ℝ (C y)]
    [TopologicalSpace (TotalSpace (Euclidean r) A)] [TopologicalSpace (TotalSpace (Euclidean s) B)]
    [TopologicalSpace (TotalSpace (Euclidean t) C)]
    (WA : SmoothVectorBundle S r ι A) (WB : SmoothVectorBundle S s κ B)
    (WC : SmoothVectorBundle T t ξ C) (I : SmoothBundleMorphism WA WB)
    (hI : ∀ x, Injective (I.linearMap x))
    (f : Y → X) (hf : IsSmoothMap T S f)
    (J : ∀ y, C y →ₗ[ℝ] B (f y))
    (hJ : IsSmoothMap WC.totalManifold WB.totalManifold
      (fun q => ⟨f q.proj, J q.proj q.snd⟩))
    (e : ∀ y, C y ≃ₗ[ℝ] A (f y))
    (he : ∀ y v, I.linearMap (f y) (e y v) = J y v) :
    ∃ P : PullbackBundle WA T f,
      letI := P.space.topology
      IsSmoothMap WC.totalManifold P.space.bundle.totalManifold
        (fun q => ⟨q.proj, e q.proj q.snd⟩) := by
  obtain ⟨P⟩ := Geo06.SmoothBundleOperations.exists_pullback WA T f hf
  obtain ⟨Q⟩ := Geo06.SmoothBundleOperations.exists_pullback WB T f hf
  let := P.space.topology
  let := Q.space.topology
  let mapI (y : Y) := I.linearMap (f y)
  have hP := SmoothManifolds.BundleOperations.pullback_smooth_lift WB Q
    P.space.bundle.totalManifold TotalSpace.proj (fun q => mapI q.proj q.snd)
    P.space.bundle.projection_smooth
    (fun q => SmoothManifolds.manifoldContDiffAt_comp WA.totalManifold.smoothStructure.property.1.1
      (P.canonical_smooth q) (I.smooth ⟨f q.proj, q.snd⟩))
  have hQ := SmoothManifolds.BundleOperations.pullback_smooth_lift WB Q
    WC.totalManifold TotalSpace.proj (fun q => J q.proj q.snd) WC.projection_smooth hJ
  let I' : SmoothBundleMorphism P.space.bundle Q.space.bundle := ⟨mapI, hP⟩
  let J' : SmoothBundleMorphism WC Q.space.bundle := ⟨J, hQ⟩
  exact ⟨P, smooth_factor_through_inclusion WC P.space.bundle Q.space.bundle I' J'
    (fun y => hI (f y)) (fun y => (e y).toLinearMap) he⟩

end BundleFactor

section BundleRays

open SmoothManifolds.BundleData SmoothManifolds.ConstantRankData Module
open Bundle (TotalSpace)
open private modelLine eventually_eq_ray_of_positive continuousAt_modelLine_map
  from MathGenome.Internal.SmoothManifoldCalculus.Geo06.OrientedFiberIntegral

variable {n r s : ℕ} {a : ModelKind} {X : Type u} [TopologicalSpace X]
  {S : SmoothManifold n a X} {ι κ : Type u} {E F : X → Type u}
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [∀ x, AddCommGroup (F x)] [∀ x, Module ℝ (F x)]
  [TopologicalSpace (TotalSpace (Euclidean r) E)] [TopologicalSpace (TotalSpace (Euclidean s) F)]

private def IsBundleRayField (B : SmoothVectorBundle S r ι E)
    (o : ∀ x, Module.Ray ℝ (⋀[ℝ]^r (E x))) : Prop :=
  ∀ i, IsLocallyConstant (fun x : B.baseSet i =>
    Module.Ray.map (exteriorEquiv r (B.fiberCoordinates i x.val x.property)) (o x.val))

private theorem pullback_bundle_ray_field {m : ℕ} {b : ModelKind} {Y : Type u}
    [TopologicalSpace Y] (T : SmoothManifold m b Y)
    (B : SmoothVectorBundle S r ι E) (f : Y → X) (hf : Continuous f)
    (P : PullbackBundle B T f) (o : ∀ x, Module.Ray ℝ (⋀[ℝ]^r (E x)))
    (ho : IsBundleRayField B o) :
    letI := P.space.topology
    IsBundleRayField P.space.bundle (fun y => o (f y)) := by
  letI := P.space.topology
  intro i
  let g (y : P.space.bundle.baseSet i) : B.baseSet i :=
    ⟨f y.val, (Set.ext_iff.mp (P.baseSet i) y.val).mp y.property⟩
  have hg : Continuous g := (hf.comp continuous_subtype_val).subtype_mk _
  have H := (ho i).comp_continuous hg
  convert H using 1
  funext y
  have hcoord : P.space.bundle.fiberCoordinates i y.val y.property =
      B.fiberCoordinates i (f y.val) (g y).property := by
    apply LinearEquiv.ext
    intro v
    exact P.coordinates i y.val (g y).property v
  change Module.Ray.map (exteriorEquiv r (P.space.bundle.fiberCoordinates i y.val y.property))
    (o (f y.val)) = Module.Ray.map
      (exteriorEquiv r (B.fiberCoordinates i (f y.val) (g y).property)) (o (f y.val))
  rw [hcoord]

private theorem transport_bundle_ray_field
    (B : SmoothVectorBundle S r ι E) (D : SmoothVectorBundle S s κ F)
    (h : r = s) (e : ∀ x, E x ≃ₗ[ℝ] F x)
    (he : IsSmoothMap B.totalManifold D.totalManifold
      (fun q => (⟨q.proj, e q.proj q.snd⟩ : TotalSpace (Euclidean s) F)))
    (o : ∀ x, Module.Ray ℝ (⋀[ℝ]^r (E x))) (ho : IsBundleRayField B o) :
    IsBundleRayField D (fun x =>
      Module.Ray.map (exteriorEquiv s (e x)) (castRayDegree h (o x))) := by
  classical
  subst s
  let A : SmoothBundleMorphism B D := ⟨fun x => (e x).toLinearMap, he⟩
  intro j
  let ρ (z : D.baseSet j) := Module.Ray.map (exteriorEquiv r
    ((e z.val).trans (D.fiberCoordinates j z.val z.property))) (o z.val)
  have hrho : (fun z : D.baseSet j =>
    Module.Ray.map (exteriorEquiv r (D.fiberCoordinates j z.val z.property))
      (Module.Ray.map (exteriorEquiv r (e z.val)) (castRayDegree rfl (o z.val)))) = ρ := by
    funext z
    exact (exterior_ray_map_trans r (e z.val) _ (o z.val)).symm
  rw [hrho]
  apply (IsLocallyConstant.iff_eventually_eq ρ).mpr
  intro z
  obtain ⟨i, hi⟩ := B.covers z.val
  let σ (q : B.baseSet i) := Module.Ray.map
    (exteriorEquiv r (B.fiberCoordinates i q.val q.property)) (o q.val)
  let q : B.baseSet i := ⟨z.val, hi⟩
  have hBopen : IsOpen (B.baseSet i) :=
    B.trivialization_baseSet i ▸ (B.trivialization i).open_baseSet
  have hΩ : IsOpen (Subtype.val '' {w : B.baseSet i | σ w = σ q}) :=
    hBopen.isOpenMap_subtype_val _ ((ho i).isOpen_fiber (σ q))
  have hzΩ : z.val ∈ Subtype.val '' {w : B.baseSet i | σ w = σ q} := ⟨q, rfl, rfl⟩
  let M := SmoothManifolds.ConstantRankBundles.morphismMatrix B D A i j
  have hM := SmoothManifolds.ConstantRankBundles.morphismMatrix_smoothAt B D A i j
    z.val hi z.property
  let v := (σ q).someVector
  have hv := (σ q).someVector_ne_zero
  let w (z : D.baseSet j) := exteriorPower.map r (M z.val).toLinearMap v
  have hw : ContinuousAt (fun y => modelLine r (w y)) z :=
    (continuousAt_modelLine_map hM v).comp continuous_subtype_val.continuousAt
  apply eventually_eq_ray_of_positive (modelLine r) w ρ hw
  filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds (hΩ.mem_nhds hzΩ)] with y hy
  obtain ⟨y', hσ, hyy⟩ := hy
  change y'.val = y.val at hyy
  have hyi : y.val ∈ B.baseSet i := hyy ▸ y'.property
  have hσy : σ ⟨y.val, hyi⟩ = σ q :=
    (congrArg σ (Subtype.ext hyy)).symm.trans hσ
  let C := B.fiberCoordinates i y.val hyi
  let J := D.fiberCoordinates j y.val y.property
  let L := (C.symm.trans (e y.val)).trans J
  have hL : (M y.val).toLinearMap = L.toLinearMap := by
    apply LinearMap.ext
    intro t
    exact SmoothManifolds.ConstantRankBundles.morphismMatrix_apply B D A i j y.val hyi y.property t
  have hwy : w y = exteriorEquiv r L v := by
    change exteriorPower.map r (M y.val).toLinearMap v = exteriorPower.map r L.toLinearMap v
    rw [hL]
  have hn : w y ≠ 0 := hwy ▸ (exteriorEquiv r L).map_ne_zero_iff.mpr hv
  have heq : C.trans L = (e y.val).trans J := by
    ext t
    simp [L]
  refine ⟨hn, ?_⟩
  calc
    _ = rayOfNeZero ℝ (exteriorEquiv r L v) ((exteriorEquiv r L).map_ne_zero_iff.mpr hv) :=
      (ray_eq_iff _ _).mpr (by rw [hwy])
    _ = Module.Ray.map (exteriorEquiv r L) (σ q) := by
      rw [← Module.Ray.map_apply (exteriorEquiv r L) v hv, Module.Ray.someVector_ray]
    _ = Module.Ray.map (exteriorEquiv r L) (σ ⟨y.val, hyi⟩) := congrArg _ hσy.symm
    _ = ρ y := by
      change Module.Ray.map (exteriorEquiv r L)
        (Module.Ray.map (exteriorEquiv r C) (o y.val)) =
          Module.Ray.map (exteriorEquiv r ((e y.val).trans J)) (o y.val)
      rw [← exterior_ray_map_trans, heq]

private theorem ray_inverse_matches {L K : Type u} [AddCommGroup L] [Module ℝ L]
    [AddCommGroup K] [Module ℝ K] {r s : ℕ} (h : s = r)
    (e : L ≃ₗ[ℝ] K) (q : Module.Ray ℝ (⋀[ℝ]^r K)) :
    RaysMatch h e (Module.Ray.map (exteriorEquiv s e.symm) (castRayDegree h.symm q)) q := by
  subst s
  change Module.Ray.map (exteriorEquiv r e)
    (Module.Ray.map (exteriorEquiv r e.symm) q) = q
  have hr : exteriorEquiv r (LinearEquiv.refl ℝ K) = LinearEquiv.refl ℝ (⋀[ℝ]^r K) := by
    apply LinearEquiv.ext
    intro x
    exact LinearMap.congr_fun (exteriorPower.map_id (R := ℝ) (M := K) (n := r)) x
  rw [← exterior_ray_map_trans, LinearEquiv.symm_trans_self, hr, Module.Ray.map_refl]
  rfl

end BundleRays

section Fibers

variable {m n n' : ℕ} {a b b' : ModelKind} {E B B' : Type u}
  [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace B']
  {S : SmoothManifold m a E} {T : SmoothManifold n b B} {T' : SmoothManifold n' b' B'}
  {p : E → B} {hp : IsSmoothMap S T p} {V : VerticalTangentBundle S T p hp}
  {o : VerticalOrientation V} {f : B' → B}

local notation "π" => (pullbackFst (f := f) (p := p))
local notation "F" => (pullbackSnd (f := f) (p := p))

private def fiberEquiv (y : B') : fiber π y ≃ fiber p (f y) where
  toFun x := ⟨F x.val, x.val.property.symm.trans (congrArg f x.property)⟩
  invFun x := ⟨⟨(y, x.val), x.property.symm⟩, rfl⟩
  left_inv x := Subtype.ext (Subtype.ext (Prod.ext x.property.symm rfl))
  right_inv _ := rfl

private def fiberDiffeomorph {c : ModelKind}
    {R : SmoothManifold (n' + m - n) c (fiberProduct f p)}
    {hπ : IsSmoothMap R T' π} {V' : VerticalTangentBundle R T' π hπ}
    (hF : IsSmoothMap R S F) (hU : HasSmoothPullbackProperty S T' f p R)
    {y : B'} (G' : FiberGeometry V' y) (G : FiberGeometry V (f y)) :
    Diffeomorph G'.manifold.smoothStructure.val G.manifold.smoothStructure.val := by
  let g : fiber π y ≃ fiber p (f y) := fiberEquiv y
  refine ⟨g, (G.smoothness G'.manifold g).mpr ?_, (G'.smoothness G.manifold g.symm).mpr ?_⟩
  · exact smooth_comp (f := Subtype.val) (g := F) G'.tangent.inclusion_smooth hF
  · exact (hU G.manifold (fun x => (g.symm x).val)).mpr
      ⟨smooth_const G.manifold T' y, G.tangent.inclusion_smooth⟩

private theorem horizontal_lift_maps_to_lift (P : OrientedPullback (T' := T') f o)
    (hf : IsSmoothMap T' T f) {y : B'} (x : fiber π y)
    (w : TangentSpace P.manifold x.val) :
    fiberDifferential (hp := hp) (fiberEquiv y x)
        (differentialValue P.manifold S F P.smooth_to_source x.val w) =
      differentialValue T' T f hf y (fiberDifferential (hp := P.smooth_pr) x w) := by
  let dF := differentialValue P.manifold S F P.smooth_to_source x.val
  let dπ := differentialValue P.manifold T' π P.smooth_pr x.val
  let dp := differentialValue S T p hp (F x.val)
  let df := differentialValue T' T f hf
  have hcomm : p ∘ F = f ∘ π := funext fun z => z.property.symm
  obtain ⟨h₁, h₁eq⟩ := Geo06.TangentDifferential.differential_comp_eq
    P.manifold S T F p P.smooth_to_source hp x.val
  obtain ⟨h₂, h₂eq⟩ := Geo06.TangentDifferential.differential_comp_eq
    P.manifold T' T π f P.smooth_pr hf x.val
  have h := differential_congr_map P.manifold T hcomm h₁ h₂ x.val w
  rw [h₁eq, h₂eq] at h
  change tangentTransport T (congrFun hcomm x.val) (dp (dF w)) = df (π x.val) (dπ w) at h
  calc
    _ = tangentTransport T (congrFun hcomm x.val |>.trans (congrArg f x.property))
        (dp (dF w)) :=
      linearMap_transport_apply T (fiberEquiv y x).property dp (dF w)
    _ = tangentTransport T (congrArg f x.property) (df (π x.val) (dπ w))  :=
      (tangentTransport_trans T (congrFun hcomm x.val) (congrArg f x.property) (dp (dF w))).trans
        (congrArg (tangentTransport T (congrArg f x.property)) h)
    _ = df y (tangentTransport T' x.property (dπ w)) :=
      differential_transport_base T' T hf x.property (dπ w)
    _ = _ := congrArg (df y) (linearMap_transport_apply T' x.property dπ w).symm

private theorem fiber_tangent_image {c : ModelKind}
    {R : SmoothManifold (n' + m - n) c (fiberProduct f p)}
    {hπ : IsSmoothMap R T' π} {V' : VerticalTangentBundle R T' π hπ}
    (hF : IsSmoothMap R S F) (hU : HasSmoothPullbackProperty S T' f p R)
    {y : B'} (G' : FiberGeometry V' y) (G : FiberGeometry V (f y))
    (x : fiber π y)
    (A : TangentSpace G'.manifold x ≃ₗ[ℝ] TangentSpace G.manifold (fiberEquiv y x))
    (hA : IsDifferential G'.manifold G.manifold
      (fiberDiffeomorph hF hU G' G).toEquiv x A.toLinearMap) (w : TangentSpace G'.manifold x) :
    (G.tangent.equiv (fiberEquiv y x) (A w)).val =
      differentialValue R S F hF x.val (G'.tangent.equiv x w).val := by
  let g := fiberDiffeomorph hF hU G' G
  let i : fiber p (f y) → E := Subtype.val
  let i' : fiber π y → fiberProduct f p := Subtype.val
  have hg : IsSmoothMap G'.manifold G.manifold g.toEquiv :=
    (G.smoothness G'.manifold g.toEquiv).mpr (smooth_comp (f := Subtype.val) (g := F) G'.tangent.inclusion_smooth hF)
  have hAeq := (SmoothManifolds.differential_exists G'.manifold G.manifold g.toEquiv hg x).unique
    hA (Geo06.TangentDifferential.differential_spec G'.manifold G.manifold g.toEquiv hg x)
  obtain ⟨h₁, h₁eq⟩ := Geo06.TangentDifferential.differential_comp_eq
    G'.manifold G.manifold S g.toEquiv i hg G.tangent.inclusion_smooth x
  obtain ⟨h₂, h₂eq⟩ := Geo06.TangentDifferential.differential_comp_eq
    G'.manifold R S i' F G'.tangent.inclusion_smooth hF x
  have hcomp : (differentialValue G.manifold S i G.tangent.inclusion_smooth (g.toEquiv x)).comp
      A.toLinearMap =
    (differentialValue R S F hF x.val).comp
      (differentialValue G'.manifold R i' G'.tangent.inclusion_smooth x) := by
    rw [hAeq, ← h₁eq, ← h₂eq]
    rfl
  rw [G.tangent.equiv_eq, G'.tangent.equiv_eq]
  exact LinearMap.congr_fun hcomp w

private theorem fiber_tangent_commutes (P : OrientedPullback (T' := T') f o)
    {y : B'} (G' : FiberGeometry P.vertical y) (G : FiberGeometry V (f y))
    (x : fiber π y)
    (A : TangentSpace G'.manifold x ≃ₗ[ℝ] TangentSpace G.manifold (fiberEquiv y x))
    (hA : IsDifferential G'.manifold G.manifold
      (fiberDiffeomorph P.smooth_to_source P.universal G' G).toEquiv x A.toLinearMap) (w : TangentSpace G'.manifold x) :
    G.tangent.equiv (fiberEquiv y x) (A w) = P.verticalEquiv x.val (G'.tangent.equiv x w) := by
  apply Subtype.ext
  exact (fiber_tangent_image P.smooth_to_source P.universal G' G x A hA w).trans
    (P.verticalEquiv_apply x.val (G'.tangent.equiv x w)).symm

include V in
private theorem pullback_vertical_equiv {c : ModelKind}
    {R : SmoothManifold (n' + m - n) c (fiberProduct f p)}
    (hπ : IsSmoothMap R T' π) (hF : IsSmoothMap R S F)
    (hU : HasSmoothPullbackProperty S T' f p R)
    (V' : VerticalTangentBundle R T' π hπ)
    (H : IsFiberSubmersion S T p) (H' : IsFiberSubmersion R T' π) :
    ∃ e : ∀ z : fiberProduct f p, verticalSpace R T' π hπ z ≃ₗ[ℝ] verticalSpace S T p hp (F z),
      ∀ z w, (e z w).val = differentialValue R S F hF z w.val := by
  classical
  let G' (y : B') := Classical.choice (Geo06.OrientedFiberIntegral.fiber_geometry hπ H' V' y)
  let G (y : B) := Classical.choice (Geo06.OrientedFiberIntegral.fiber_geometry hp H V y)
  let y (z : fiberProduct f p) := π z
  let x (z : fiberProduct f p) : fiber π (y z) := ⟨z, rfl⟩
  let g (z : fiberProduct f p) := fiberDiffeomorph hF hU (G' (y z)) (G (f (y z)))
  choose A hA using fun z => Geo06.TangentDifferential.differential_diffeomorph
    (G' (y z)).manifold (G (f (y z))).manifold (g z) (x z)
  let e (z : fiberProduct f p) : verticalSpace R T' π hπ z ≃ₗ[ℝ]
      verticalSpace S T p hp (F z) :=
    ((G' (y z)).tangent.equiv (x z)).symm.trans
      ((A z).trans ((G (f (y z))).tangent.equiv (fiberEquiv (y z) (x z))))
  refine ⟨e, fun z w => ?_⟩
  have h := fiber_tangent_image hF hU (G' (y z)) (G (f (y z))) (x z) (A z) (hA z)
    (((G' (y z)).tangent.equiv (x z)).symm w)
  change (e z w).val = _
  exact h.trans (congrArg (fun v : verticalSpace R T' π hπ z =>
    differentialValue R S F hF z v.val)
    (((G' (y z)).tangent.equiv (x z)).apply_symm_apply w))

open SmoothManifolds.BundleData SmoothManifolds.ConstantRankData
open Bundle (TotalSpace)
open private tangent_map_smooth smooth_factor_through_inclusion from MathGenome.Internal.SmoothManifoldCalculus.Geo06.VerticalBundle

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
private theorem pullback_vertical_map_smooth {c : ModelKind}
    {R : SmoothManifold (n' + m - n) c (fiberProduct f p)}
    {hπ : IsSmoothMap R T' π} (hF : IsSmoothMap R S F)
    (V' : VerticalTangentBundle R T' π hπ)
    (e : ∀ z : fiberProduct f p, verticalSpace R T' π hπ z ≃ₗ[ℝ] verticalSpace S T p hp (F z))
    (he : ∀ z w, (e z w).val = differentialValue R S F hF z w.val) :
    letI := V.space.topology
    ∃ K : PullbackBundle V.space.bundle R F,
      letI := K.space.topology
      letI := V'.space.topology
      IsSmoothMap V'.space.bundle.totalManifold K.space.bundle.totalManifold
        (fun q => ⟨q.proj, e q.proj q.snd⟩) := by
  letI := V.space.topology
  letI := V'.space.topology
  letI := V.source.realization.space.topology
  letI := V'.source.realization.space.topology
  let W := V.space.bundle
  let W' := V'.space.bundle
  let U := V.source.realization.space.bundle
  let dF (z : fiberProduct f p) :=
    (differentialValue R S F hF z).comp (V'.inclusion.linearMap z)
  have hJ : IsSmoothMap W'.totalManifold U.totalManifold
      (fun q => ⟨F q.proj, dF q.proj q.snd⟩) := by
    intro q
    exact SmoothManifolds.manifoldContDiffAt_comp
      V'.source.realization.space.bundle.totalManifold.smoothStructure.property.1.1
      (V'.inclusion.smooth q)
      (tangent_map_smooth V'.source.realization V.source.realization F hF
        ⟨q.proj, V'.inclusion.linearMap q.proj q.snd⟩)
  refine @bundle_pullback_equiv_smooth
    m (n' + m - n) (m - n) m ((n' + m - n) - n') a c E (fiberProduct f p) _ _ S R
    E _ (fiberProduct f p) (fun z => ↥(verticalSpace S T p hp z)) (TangentSpace S)
    (fun z => ↥(verticalSpace R T' π hπ z))
    (verticalAddCommGroup S T p hp) (verticalModule S T p hp) _ _
    (verticalAddCommGroup R T' π hπ) (verticalModule R T' π hπ)
    V.space.topology V.source.realization.space.topology V'.space.topology W U W' V.inclusion
    (fun z => (V.exact z).1) F hF dF hJ e ?_
  intro z w
  have hIn := LinearMap.congr_fun (V.inclusion_eq (F z)) (e z w)
  have hIn' := LinearMap.congr_fun (V'.inclusion_eq z) w
  exact hIn.trans ((he z w).trans
    (congrArg (differentialValue R S F hF z) hIn'.symm))

end Fibers

set_option maxHeartbeats 1400000 in
/-- The shared smooth pullback is a proper submersion with boundary and
inherits the vertical determinant rays by the second projection. -/
theorem pullback_fiber_submersion_conditional : pullback_fiber_submersionType.{u} := by
  classical
  intro m n n' a b b' E B B' _ _ _ S T T' p hp V o H hsurj f hf hB'
  obtain ⟨R, hShared, hπ, hF, hU, hface⟩ :=
    boundary_submersion_ordinary_pullback S T T' p hp H f hf hB'
  let π : fiberProduct f p → B' := pullbackFst
  let F : fiberProduct f p → E := pullbackSnd
  have H' : IsFiberSubmersion R T' π :=
    pullback_submersion S T T' p hp V H f hf hB' R hπ hU hface
  obtain ⟨V'⟩ := Geo06.VerticalBundle.exists_verticalBundle R T' π hB' hπ H'.submersion
  obtain ⟨e, he⟩ := pullback_vertical_equiv (V := V) hπ hF hU V' H H'
  letI := V.space.topology
  letI := V'.space.topology
  obtain ⟨K, hK⟩ := pullback_vertical_map_smooth (V := V) hF V' e he
  letI := K.space.topology
  have hinv := SmoothManifolds.MetricSplittings.inverse_smooth V'.space.bundle K.space.bundle e hK
  have hcont : Continuous F := continuous_iff_continuousAt.mpr (fun x => (hF x).1)
  have hKray : IsBundleRayField K.space.bundle (fun z => o.val (F z)) :=
    pullback_bundle_ray_field R V.space.bundle F hcont K o.val o.property
  let r := m - n
  let s := (n' + m - n) - n'
  have hr : r = s := by dsimp [r, s]; omega
  let ρ (z : fiberProduct f p) : Module.Ray ℝ (⋀[ℝ]^s ↥(verticalSpace R T' π hπ z)) :=
    Module.Ray.map (exteriorEquiv s (e z).symm)
      (castRayDegree (L := ↥(verticalSpace S T p hp (F z))) hr (o.val (F z)))
  have hρ : IsBundleRayField V'.space.bundle ρ :=
    transport_bundle_ray_field K.space.bundle V'.space.bundle hr (fun z => (e z).symm) hinv
      (fun z => o.val (F z)) hKray
  let P : OrientedPullback (T' := T') f o :=
    { kind := .halfSpace
      manifold := R
      smooth_pr := hπ
      smooth_to_source := hF
      universal := hU
      boundary := hface
      surjective := pullback_projection_surjective hsurj
      submersion := H'
      vertical := V'
      orientation := ⟨ρ, hρ⟩
      verticalEquiv := e
      verticalEquiv_apply := he }
  refine ⟨P, hShared, fun z => ?_⟩
  exact @ray_inverse_matches ↥(verticalSpace R T' π hπ z) ↥(verticalSpace S T p hp (F z))
    inferInstance inferInstance inferInstance inferInstance r s hr.symm (e z) (Subtype.val o (F z))

set_option maxHeartbeats 900000 in
/-- Naturality follows from the intrinsic base-first evaluation and oriented
substitution on each compact fiber. -/
theorem fiber_integral_base_change_conditional : fiber_integral_base_changeType.{u} := by
  classical
  intro m n n' a b b' E B B' _ _ _ S T T' p hp V o H f hf P hP l ω hω
  let π : fiberProduct f p → B' := pullbackFst
  let F : fiberProduct f p → E := pullbackSnd
  let r := m - n
  let r' := (n' + m - n) - n'
  have hr : r' = r := by dsimp [r', r]; omega
  let dF := differentialValue P.manifold S F P.smooth_to_source
  let ψ : Field P.manifold (l + r') :=
    castFieldDegree (congrArg (l + ·) hr.symm) (smoothPullbackValue P.manifold S F P.smooth_to_source ω)
  have hψ₀ : IsRegularField P.vertical.source ⊤ (l + r)
      (smoothPullbackValue P.manifold S F P.smooth_to_source ω) :=
    Geo06.FormPullback.pullback_regular P.manifold S P.vertical.source V.source F P.smooth_to_source
      dF (Geo06.TangentDifferential.differential_spec P.manifold S F P.smooth_to_source)
      (l + r) ⊤ ω hω
  have hψ : IsRegularField P.vertical.source ⊤ (l + r') ψ :=
    regular_cast_field P.vertical.source (congrArg (l + ·) hr.symm) _ hψ₀
  have hOld := (Geo06.OrientedFiberIntegral.fiber_integral_spec o H ω hω).1
  have hNew := (Geo06.OrientedFiberIntegral.fiber_integral_spec P.orientation P.submersion ψ hψ).1
  change fiberIntegralInDegree P.orientation (l := l) ψ =
    smoothPullbackValue T' T f hf (fiberIntegralInDegree o (l := l) ω)
  funext y
  apply (Geo06.DifferentialForms.fiber_evaluation_bijective P.vertical.target y l).injective
  apply AlternatingMap.ext
  intro v
  let dfv := fun i => differentialValue T' T f hf y (v i)
  obtain ⟨G'⟩ := Geo06.OrientedFiberIntegral.fiber_geometry P.smooth_pr P.submersion P.vertical y
  obtain ⟨G⟩ := Geo06.OrientedFiberIntegral.fiber_geometry hp H V (f y)
  obtain ⟨q', η', hq', hη', hval'⟩ := hNew y G' v
  obtain ⟨q, η, hq, hη, hval⟩ := hOld (f y) G dfv
  let g := fiberDiffeomorph P.smooth_to_source P.universal G' G
  choose A hA using fun x => Geo06.TangentDifferential.differential_diffeomorph
    G'.manifold G.manifold g x
  have hcomm (x : fiber π y) (w : TangentSpace G'.manifold x) :
      G.tangent.equiv (g.toEquiv x) (A x w) = P.verticalEquiv x.val (G'.tangent.equiv x w) :=
    fiber_tangent_commutes P G' G x (A x) (hA x) w
  have hori (x : fiber π y) : RaysMatch hr (A x) (q'.val x) (q.val (g.toEquiv x)) := by
    have h₁ := congrFun hq' x
    have h₂ := congrFun hq (g.toEquiv x)
    rw [h₁, h₂]
    exact @transported_ray_match
      (TangentSpace G.manifold (g.toEquiv x)) (TangentSpace G'.manifold x)
      ↥(verticalSpace S T p hp (F x.val)) ↥(verticalSpace P.manifold T' π P.smooth_pr x.val)
      inferInstance inferInstance inferInstance inferInstance
      inferInstance inferInstance inferInstance inferInstance
      r' r hr (P.verticalEquiv x.val) (A x)
      (G'.tangent.equiv x) (G.tangent.equiv (g.toEquiv x)) (hcomm x)
      (Subtype.val P.orientation x.val) (Subtype.val o (F x.val)) (hP x.val)
  have hform (x : fiber π y) (w : Fin r' → TangentSpace G'.manifold x) :
      evaluate (TangentSpace G'.manifold x) r' (η'.field x) w =
        evaluate (TangentSpace G.manifold (g.toEquiv x)) r (η.field (g.toEquiv x))
          (fun j => A x (w (Fin.cast hr.symm j))) := by
    choose lift hlift using fun i : Fin l =>
      fiberDifferential_surjective (V := P.vertical) x (v i)
    have hliftOld (i : Fin l) :
        fiberDifferential (hp := hp) (g.toEquiv x) (dF x.val (lift i)) = dfv i := by
      exact (horizontal_lift_maps_to_lift P hf x (lift i)).trans
        (congrArg (differentialValue T' T f hf y) (hlift i))
    let vertical := fun j : Fin r' => (G'.tangent.equiv x (w j)).val
    have hvertical (j : Fin r) : dF x.val (vertical (Fin.cast hr.symm j)) =
        (G.tangent.equiv (g.toEquiv x) (A x (w (Fin.cast hr.symm j)))).val := by
      exact (P.verticalEquiv_apply x.val _).symm.trans
        (congrArg Subtype.val (hcomm x (w (Fin.cast hr.symm j))).symm)
    calc
      _ = evaluate (TangentSpace P.manifold x.val) (l + r') (ψ x.val)
          (Fin.append lift vertical) := hη' x lift w hlift
      _ = evaluate (TangentSpace S (F x.val)) (l + r) (ω (F x.val))
          (fun j => dF x.val (Fin.append lift vertical (Fin.cast (congrArg (l + ·) hr.symm) j))) :=
        eval_cast_pullback P.manifold S F dF (congrArg (l + ·) hr.symm) ω x.val
          (Fin.append lift vertical)
      _ = _ := by
        have hargs := (map_append_cast hr (dF x.val) lift vertical).trans
          (congrArg (Fin.append (fun j => dF x.val (lift j))) (funext hvertical))
        exact (congrArg (fun args : Fin (l + r) → TangentSpace S (F x.val) =>
          evaluate (TangentSpace S (F x.val)) (l + r) (ω (F x.val)) args) hargs).trans
          (hη (g.toEquiv x) (fun i => dF x.val (lift i))
            (fun j => A x (w (Fin.cast hr.symm j))) hliftOld).symm
  have hI := integral_eq_of_matching_top_forms hr G'.manifold G.manifold g A hA q' q hori η' η hform
  exact hval'.trans (hI.trans (hval.symm.trans
    (Geo06.FormPullback.pullback_apply T' T f (differentialValue T' T f hf) l
      (fiberIntegralInDegree o (l := l) ω) y v).symm))

end Geo06.FiberIntegralBaseChange

universe v8_closure_da73ab601205ddf1_u0
theorem _root_.«Geo06».«FiberIntegralBaseChange».«fiber_integral_base_change» : _root_.«Specs».«Geo06».«FiberIntegralBaseChange».«fiber_integral_base_changeType».{v8_closure_da73ab601205ddf1_u0} :=
  @_root_.«Geo06».«FiberIntegralBaseChange».«fiber_integral_base_change_conditional».{v8_closure_da73ab601205ddf1_u0}
theorem _root_.«Geo06».«FiberIntegralBaseChange».«pullback_fiber_submersion» : _root_.«Specs».«Geo06».«FiberIntegralBaseChange».«pullback_fiber_submersionType».{v8_closure_da73ab601205ddf1_u0} :=
  @_root_.«Geo06».«FiberIntegralBaseChange».«pullback_fiber_submersion_conditional».{v8_closure_da73ab601205ddf1_u0}
