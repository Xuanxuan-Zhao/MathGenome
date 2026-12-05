import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.CornerFiberProductBoundary
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.CornerFiberProductFaceTangent
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.CornerFiberProductFaceDeterminants
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.CornerFiberProduct
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.CornerProductOrientation
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.ResolvedFaceOrientation

import MathGenome.Internal.SmoothManifoldCalculus.Geo06.CornerFiberProductFaceDeterminants
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.CornerFiberProductFaceTangent
namespace Geo06.CornerFiberProductBoundary

open Set Topology
open SmoothManifolds.ModelData SmoothManifolds.AtlasData
open SmoothManifolds.CornerData (CornerChart CornerManifold modelLineality activeCoordinates)
open SmoothManifolds.CornerProductData
open SmoothManifolds.CornerData (cornerMaximalExtension)
open SmoothManifolds.CornerProducts (coordinateSmooth_target_of_cover product_atlas)
open Specs.Geo06.CornerManifolds (CornerMapContDiffIn maximalExtensionAt)
open Specs.Geo06.CornerProductOrientation (SheetwiseLinear boundaryAtlas)
open Specs.Geo06.CornerManifolds (IsCornerAtlas)
open Specs.Geo06.CornerTransverseInverseImage
open Specs.Geo06.CornerFiberProduct
open Specs.Geo06.CornerFiberProductBoundary
open Specs.Geo06.ResolvedCornerBoundary (ResolvedFaceSpace faceProjection)
open Specs.Geo06.CornerDepth (Stratum)

open private no_resolved_face_zero proj_lineality resolvedAtlas_isAtlas
  resolvedAtlas_isAtlas_all corner_ordinary_comp ordinary_derivative_comp stratum_restriction_range
  from MathGenome.Internal.SmoothManifoldCalculus.Geo06.CornerTransverseInverseImage
open private matching_lineality from MathGenome.Internal.SmoothManifoldCalculus.Geo06.CornerFiberProduct

universe u v w

private theorem one_le_smooth : (1 : ℕ∞) ≤ ⊤ := le_top

private theorem resolved_composite {m p : ℕ} {M : Type u} {P : Type w}
    [TopologicalSpace M] [TopologicalSpace P] {A : Set (CornerChart m M)}
    {D : Set (ModelChart p .euclidean P)} {f : M → P}
    (hA : IsCornerAtlas ⊤ A) (hf : CornerOrdinaryContDiff ⊤ A D f) :
    CornerOrdinaryContDiff ⊤ (resolvedAtlas ⊤ A) D (f ∘ faceProjection A) := by
  cases m with
  | zero =>
    exact ⟨continuous_iff_continuousAt.mpr fun x => (no_resolved_face_zero x).elim,
      fun a ha d hd x => (no_resolved_face_zero (a.2.symm x.val)).elim⟩
  | succ m =>
    exact corner_ordinary_comp hA
      (Geo06.ResolvedCornerBoundary.face_projection_contDiff one_le_smooth hA) hf

private theorem resolved_stratum_range {m p : ℕ} {M : Type u} {P : Type w}
    [TopologicalSpace M] [TopologicalSpace P] {A : Set (CornerChart m M)}
    {D : Set (ModelChart p .euclidean P)} {f : M → P}
    (hA : IsCornerAtlas ⊤ A) (hf : CornerOrdinaryContDiff ⊤ A D f)
    {x : ResolvedFaceSpace A} {a : CornerChart (m - 1) (ResolvedFaceSpace A)}
    (ha : a ∈ resolvedAtlas ⊤ A) (hx : x ∈ a.2.source)
    {d : ModelChart p .euclidean P} (hd : d ∈ D) (hxd : f x.1 ∈ d.source) :
    ∃ c ∈ A, x.1 ∈ c.2.source ∧
      Submodule.map (ordinaryChartDerivative a d (f ∘ faceProjection A) x).toLinearMap
          (modelLineality (a.2 x)) =
        Submodule.map (ordinaryChartDerivative c d f x.1).toLinearMap
          (modelLineality (c.2 x.1)) := by
  cases m with
  | zero => exact (no_resolved_face_zero x).elim
  | succ m =>
    obtain ⟨c, hc, hxc, hlin⟩ := proj_lineality one_le_smooth hA ha hx
    have hproj := Geo06.ResolvedCornerBoundary.face_projection_contDiff one_le_smooth hA
    refine ⟨c, hc, hxc, ?_⟩
    rw [ordinary_derivative_comp one_le_smooth a c d hproj.1 hf.1
      (hproj.2 a ha c hc) (hf.2 c hc d hd) hx hxc hxd,
      ContinuousLinearMap.toLinearMap_comp, Submodule.map_comp, hlin]
    rfl

theorem resolvedMatching_conditional : resolvedMatchingType.{u,v,w} := by
  intro m n p M N P _ _ _ S T D f g hf hg hmatch
  dsimp only
  let A := S.atlas
  let B := T.atlas
  let A' := resolvedAtlas ⊤ A
  let B' := resolvedAtlas ⊤ B
  let f' := f ∘ faceProjection A
  let g' := g ∘ faceProjection B
  have hA : IsCornerAtlas ⊤ A := S.maximal.1
  have hB : IsCornerAtlas ⊤ B := T.maximal.1
  have hA' : IsCornerAtlas ⊤ A' := resolvedAtlas_isAtlas_all hA
  have hB' : IsCornerAtlas ⊤ B' := resolvedAtlas_isAtlas_all hB
  have hf' : CornerOrdinaryContDiff ⊤ A' D f' := resolved_composite hA hf
  have hg' : CornerOrdinaryContDiff ⊤ B' D g' := resolved_composite hB hg
  refine ⟨hf', hg', ?_, ?_⟩
  · intro j k x y hxy a ha hxa b hb hyb d hd hxd
    obtain ⟨c, hc, hxc⟩ := hA'.1 x.val
    obtain ⟨e, he, hye⟩ := hB.1 y.val
    have hyd : g y.val ∈ d.source := hxy ▸ hxd
    obtain ⟨c₀, hc₀, hxc₀, hlin⟩ := resolved_stratum_range hA hf hc hxc hd hxd
    rw [stratum_restriction_range one_le_smooth hA' hf' ha hxa hc hxc hd hxd,
      stratum_restriction_range one_le_smooth hB hg hb hyb he hye hd hyd, hlin]
    exact matching_lineality hA hB hf hg hmatch (z := ⟨(x.val.1, y.val), hxy⟩)
      hc₀ hxc₀ he hye hd hxd
  · intro j k x y hxy a ha hxa b hb hyb d hd hxd
    obtain ⟨c, hc, hxc⟩ := hA.1 x.val
    obtain ⟨e, he, hye⟩ := hB'.1 y.val
    have hyd : (g ∘ faceProjection T.atlas) y.val ∈ d.source := hxy ▸ hxd
    obtain ⟨e₀, he₀, hye₀, hlin⟩ := resolved_stratum_range hB hg he hye hd hyd
    rw [stratum_restriction_range one_le_smooth hA hf ha hxa hc hxc hd hxd,
      stratum_restriction_range one_le_smooth hB' hg' hb hyb he hye hd hyd, hlin]
    exact matching_lineality hA hB hf hg hmatch (z := ⟨(x.val, y.val.1), hxy⟩)
      hc hxc he₀ hye₀ hd hxd


open private actual_resolved_preimage from MathGenome.Internal.SmoothManifoldCalculus.Geo06.CornerTransverseInverseImage

private def sumSubtypeHomeomorph
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (s : Set X) (t : Set Y) :
    (s ⊕ t) ≃ₜ {z : X ⊕ Y | Sum.elim (· ∈ s) (· ∈ t) z} :=
  let e := (Equiv.subtypeSum (p := fun z : X ⊕ Y => Sum.elim (· ∈ s) (· ∈ t) z)).symm
  e.toHomeomorphOfIsInducing (by
    apply Topology.IsInducing.subtypeVal.of_comp_iff.mp
    have he : Subtype.val ∘ e =
        Sum.map (Subtype.val : s → X) (Subtype.val : t → Y) := by
      funext z
      cases z <;> rfl
    have hh : IsInducing (Sum.map (Subtype.val : s → X) (Subtype.val : t → Y)) := by
      constructor
      apply TopologicalSpace.ext
      funext W
      apply propext
      rw [isOpen_induced_iff]
      constructor
      · intro hW
        obtain ⟨U, hU, hEqU⟩ := IsInducing.subtypeVal.isOpen_iff.mp (isOpen_sum_iff.mp hW).1
        obtain ⟨V, hV, hEqV⟩ := IsInducing.subtypeVal.isOpen_iff.mp (isOpen_sum_iff.mp hW).2
        refine ⟨Sum.inl '' U ∪ Sum.inr '' V, (isOpenMap_inl U hU).union (isOpenMap_inr V hV), ?_⟩
        ext (x | y)
        · have h := Set.ext_iff.mp hEqU x
          simpa using h
        · have h := Set.ext_iff.mp hEqV y
          simpa using h
      · rintro ⟨V, hV, rfl⟩
        exact hV.preimage (continuous_subtype_val.sumMap continuous_subtype_val)
    exact he.symm ▸ hh)

private theorem productFace_base {m n : ℕ} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    {S : CornerManifold m M} {T : CornerManifold n N}
    {U : CornerManifold (m + n) (M × N)}
    {J : (ResolvedFaceSpace S.atlas × N) ⊕ (M × ResolvedFaceSpace T.atlas) ≃ₜ
        ResolvedFaceSpace U.atlas}
    (hJ : Specs.Geo06.CornerProductOrientation.IsProductBoundaryIdentification S T U J)
    (z : (ResolvedFaceSpace S.atlas × N) ⊕ (M × ResolvedFaceSpace T.atlas)) :
    faceProjection U.atlas (J z) =
      Sum.elim (fun x => (x.1.1, x.2)) (fun x => (x.1, x.2.1)) z := by
  rcases z with ⟨x,y⟩ | ⟨x,y⟩
  · obtain ⟨a, eq, _⟩ := hJ.1 x y
    change J (.inl (x, y)) = _ at eq
    exact congrArg Sigma.fst eq
  · obtain ⟨a, eq, _⟩ := hJ.2 x y
    change J (.inr (x, y)) = _ at eq
    exact congrArg Sigma.fst eq

private def restrictProductBoundary {m n : ℕ} {M N : Type u} {P : Type w}
    [TopologicalSpace M] [TopologicalSpace N] {f : M → P} {g : N → P}
    {S : CornerManifold m M} {T : CornerManifold n N}
    {U : CornerManifold (m + n) (M × N)}
    {J : (ResolvedFaceSpace S.atlas × N) ⊕ (M × ResolvedFaceSpace T.atlas) ≃ₜ
        ResolvedFaceSpace U.atlas}
    (hJ : Specs.Geo06.CornerProductOrientation.IsProductBoundaryIdentification S T U J) :
    (fiberProduct (f ∘ faceProjection S.atlas) g ⊕
      fiberProduct f (g ∘ faceProjection T.atlas)) ≃ₜ
      (faceProjection U.atlas ⁻¹' fiberProduct f g : Set (ResolvedFaceSpace U.atlas)) :=
  (sumSubtypeHomeomorph _ _).trans (J.subtype (fun z => by
    change _ ↔ faceProjection U.atlas (J z) ∈ fiberProduct f g
    rw [productFace_base hJ]
    cases z <;> rfl))

private theorem restricted_face_identification {m n d : ℕ} {M N : Type u} {P : Type w}
    [TopologicalSpace M] [TopologicalSpace N] {f : M → P} {g : N → P}
    {S : CornerManifold m M} {T : CornerManifold n N}
    {U : CornerManifold (m + n) (M × N)}
    {E : EmbeddedCornerSubset ⊤ U.atlas (fiberProduct f g) d}
    {J : (ResolvedFaceSpace S.atlas × N) ⊕ (M × ResolvedFaceSpace T.atlas) ≃ₜ
        ResolvedFaceSpace U.atlas}
    (hJ : Specs.Geo06.CornerProductOrientation.IsProductBoundaryIdentification S T U J)
    (L : ResolvedFaceSpace E.manifold.atlas ≃ₜ (faceProjection U.atlas ⁻¹' fiberProduct f g))
    (hL : ∀ z (p : (faceProjection U.atlas ⁻¹' fiberProduct f g : Set _)),
      L z = p ↔ IsRestrictedFace z p.val) :
    let K := restrictProductBoundary (f := f) (g := g) hJ
    let H := K.trans L.symm
    (∀ z, faceProjection E.manifold.atlas (H z) = boundaryMatchingPair S T z) ∧
    (∀ z, IsRestrictedFace (H z) (J (Sum.map Subtype.val Subtype.val z))) := by
  dsimp only
  let K := restrictProductBoundary (f := f) (g := g) hJ
  let H := K.trans L.symm
  have hrestrict (z : fiberProduct (f ∘ faceProjection S.atlas) g ⊕
      fiberProduct f (g ∘ faceProjection T.atlas)) :
      IsRestrictedFace (H z) (J (Sum.map Subtype.val Subtype.val z)) := by
    have heq : (K z).val = J (Sum.map Subtype.val Subtype.val z) := by
      cases z <;> rfl
    rw [← heq]
    exact (hL (H z) (K z)).mp (L.apply_symm_apply (K z))
  refine ⟨?_, hrestrict⟩
  intro z
  apply Subtype.ext
  calc
    (H z).1.val = faceProjection U.atlas (J (Sum.map Subtype.val Subtype.val z)) :=
      (hrestrict z).choose
    _ = (boundaryMatchingPair S T z).val := by rw [productFace_base hJ]; cases z <;> rfl

theorem boundaryHomeomorph_conditional : boundaryHomeomorphType.{u,w} := by
  intro m n p M N P _ _ S T C hC U hU f g E
  let := U.hausdorff
  let := U.secondCountable
  obtain ⟨J₀, hJ, _, _⟩ := Geo06.CornerProductOrientation.product_boundary S T C hC U hU
  let J : (ResolvedFaceSpace S.atlas × N) ⊕ (M × ResolvedFaceSpace T.atlas) ≃ₜ
      ResolvedFaceSpace U.atlas := J₀
  obtain ⟨F, L, _, _, hL⟩ := actual_resolved_preimage one_le_smooth U.maximal.1 E
  exact ⟨J, (restrictProductBoundary hJ).trans L.symm, hJ,
    restricted_face_identification (E := E) hJ L hL⟩

open private smooth_of_matching_charts resolved_hausdorff resolved_secondCountable face_atlas
  from MathGenome.Internal.SmoothManifoldCalculus.Geo06.ResolvedCornerBoundary
open private extend_mono from MathGenome.Internal.SmoothManifoldCalculus.Geo06.CornerTransverseInverseImage
open private smooth_into_slice corner_comp from MathGenome.Internal.SmoothManifoldCalculus.Geo06.CornerFiberProduct

private def resolvedManifold {d : ℕ} {X : Type u} [TopologicalSpace X]
    (S : CornerManifold d X) : CornerManifold (d - 1) (ResolvedFaceSpace S.atlas) where
  hausdorff := by
    let := S.hausdorff
    exact resolved_hausdorff Geo06.CornerDepth.transition_cone one_le_smooth S.maximal.1
  secondCountable := by
    let := S.secondCountable
    exact resolved_secondCountable Geo06.CornerDepth.transition_cone one_le_smooth S.maximal.1
  atlas := resolvedAtlas ⊤ S.atlas
  maximal := by
    cases d with
    | zero =>
      apply (Geo06.CornerManifolds.maximalExtensionAt_isMaximal _).1
      exact ⟨fun x => (no_resolved_face_zero x).elim, fun _ hx => hx.elim⟩
    | succ d =>
      exact (Geo06.CornerManifolds.maximalExtensionAt_isMaximal (face_atlas S.maximal.1)).1

private theorem boundaryAtlas_eq {d : ℕ} {X : Type u} [TopologicalSpace X]
    (S : CornerManifold d X) : boundaryAtlas S = resolvedAtlas ⊤ S.atlas := by
  cases d <;> rfl

private theorem sheetwiseLinear_smooth {a b : ℕ} {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set (CornerChart a X)} {B : Set (CornerChart b Y)} {e : X → Y}
    (hA : IsCornerAtlas ⊤ A) (hB : IsCornerAtlas ⊤ B)
    (he : Continuous e) (h : SheetwiseLinear A B e) : CornerMapContDiffIn ⊤ A B e := by
  apply smooth_of_matching_charts hA hB e he
  intro x
  obtain ⟨c, hc, hx, d, hd, hs, L, K, hcoord⟩ := h x
  exact ⟨c, hc, hx, d, hd, hs, L, L.toContinuousLinearMap.contDiff,
    fun z hz => (hcoord z hz).1⟩

private theorem sheetwiseLinear_cancel {a b c : ℕ} {X Y Z : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {A : Set (CornerChart a X)} {B : Set (CornerChart b Y)} {D : Set (CornerChart c Z)}
    {e : X → Y} {f : Z → X}
    (hA : IsCornerAtlas ⊤ A) (he : IsEmbedding e) (h : SheetwiseLinear A B e)
    (hf : CornerMapContDiffIn ⊤ D B (e ∘ f)) : CornerMapContDiffIn ⊤ D A f := by
  have hfC : Continuous f := he.continuous_iff.mpr hf.1
  let G := {c ∈ A | ∃ d ∈ B, e '' c.2.source = d.2.source ∧
    ∃ K : Euclidean b →ₗ[ℝ] Euclidean a,
      ∀ x ∈ c.2.source, (c.2 x).val = K (d.2 (e x)).val}
  have hcover (x : X) : ∃ c ∈ G, x ∈ c.2.source := by
    obtain ⟨c, hc, hx, d, hd, hs, L, K, hcoord⟩ := h x
    exact ⟨c, ⟨hc, d, hd, hs, K, fun z hz => (hcoord z hz).2⟩, hx⟩
  refine ⟨hfC, fun a ha b hb => coordinateSmooth_target_of_cover hcover a b
    (fun c hc => hA.2 b hb c hc.1) f hfC ?_⟩
  rintro c ⟨_, d, hd, hs, K, hcoord⟩ x
  have hmaps : cornerDomain a c.2.source f ⊆ cornerDomain a d.2.source (e ∘ f) := by
    intro y hy
    exact ⟨hy.1, hs ▸ mem_image_of_mem e hy.2⟩
  obtain ⟨U, hU, hxU, F, hF, hFeq⟩ := hf.2 a ha d hd ⟨x.val, hmaps x.property⟩
  refine ⟨U, hU, hxU, K ∘ F, K.toContinuousLinearMap.contDiff.comp_contDiffOn hF, ?_⟩
  intro y hy
  have hy' := hFeq ⟨y.val, hmaps y.property⟩ hy
  change F y.val.val = (d.2 (e (f (a.2.symm y.val)))).val at hy'
  change K (F y.val.val) = (c.2 (f (a.2.symm y.val))).val
  rw [hy']
  exact (hcoord _ y.property.2).symm

private theorem openRestriction_inclusion {a : ℕ} {X : Type u} [TopologicalSpace X]
    {V : Set X} (hV : IsOpen V) {A : Set (CornerChart a X)} (hA : IsCornerAtlas ⊤ A) :
    CornerMapContDiffIn ⊤ (openRestrictionAtlas A hV) A (Subtype.val : V → X) := by
  refine ⟨continuous_subtype_val, ?_⟩
  rintro c ⟨hne, a, ha, rfl⟩ b hb
  let r := a.2.subtypeRestr (s := ⟨V, hV⟩) hne
  change OrthantMapContDiffOn ⊤
    {x | x ∈ r.target ∧ (r.symm x).val ∈ b.2.source} (fun x => b.2 (r.symm x.val).val)
  unfold OrthantMapContDiffOn
  apply extend_mono (t := (a.2.symm.trans b.2).source)
    (f := fun y => (b.2 (r.symm y).val).val)
    (g := fun y => ((a.2.symm.trans b.2) y).val)
  · intro y hy
    refine ⟨a.2.subtypeRestr_target_subset hne hy.1, ?_⟩
    change a.2.symm y ∈ b.2.source
    rw [← a.2.subtypeRestr_symm_apply hne hy.1]
    exact hy.2
  · intro y hy
    change (b.2 (r.symm y).val).val = (b.2 (a.2.symm y)).val
    exact congrArg (fun p => (b.2 p).val) (a.2.subtypeRestr_symm_apply hne hy.1)
  · exact (hA.2 a ha b hb).1

private theorem pullback_smoothSheet {a b c d e : ℕ} {X Y V : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace V]
    {A : Set (CornerChart a X)} {B : Set (CornerChart b Y)} {D : Set (CornerChart c V)}
    {Z : Set X} {W : Set Y}
    (E : EmbeddedCornerSubset ⊤ A Z d) (F : EmbeddedCornerSubset ⊤ B W e)
    (hA : IsCornerAtlas ⊤ A) (hB : IsCornerAtlas ⊤ B) (hD : IsCornerAtlas ⊤ D)
    (L : V ≃ₜ W)
    (hL : CornerMapContDiffIn ⊤ D F.manifold.atlas L)
    (hLi : CornerMapContDiffIn ⊤ F.manifold.atlas D L.symm)
    {j : X → Y} (hj : IsOpenEmbedding j) (hcoord : SheetwiseLinear A B j)
    {h : Z → V} (he : IsOpenEmbedding h)
    (comm : ∀ x : Z, (L (h x)).val = j x.val) :
    IsSmoothSheet E.manifold.atlas D h := by
  have hF := F.manifold.maximal.1
  have hE := E.manifold.maximal.1
  have hcomp : CornerMapContDiffIn ⊤ E.manifold.atlas F.manifold.atlas (L ∘ h) := by
    apply smooth_into_slice F _ hB
    have heq : Subtype.val ∘ (L ∘ h) = j ∘ Subtype.val := funext comm
    rw [heq]
    exact corner_comp hA E.inclusion (sheetwiseLinear_smooth hA hB hj.continuous hcoord)
  refine ⟨?_, he.isOpen_range, he.isEmbedding.toHomeomorph, fun _ => rfl, ?_⟩
  · have heq : L.symm ∘ (L ∘ h) = h :=
      funext fun x => L.symm_apply_apply (h x)
    rw [← heq]
    exact corner_comp hF hcomp hLi
  · let K := he.isEmbedding.toHomeomorph
    change CornerMapContDiffIn ⊤ (openRestrictionAtlas D he.isOpen_range) E.manifold.atlas K.symm
    apply smooth_into_slice E _ hA
    apply sheetwiseLinear_cancel hA hj.isEmbedding hcoord
    have heq : j ∘ (Subtype.val ∘ K.symm) = Subtype.val ∘ (L ∘ Subtype.val) := by
      funext x
      change j (K.symm x).val = (L x.val).val
      rw [← comm (K.symm x)]
      have hx := congrArg Subtype.val (K.apply_symm_apply x)
      change h (K.symm x) = x.val at hx
      rw [hx]
    rw [heq]
    exact corner_comp hF (corner_comp hD (openRestriction_inclusion he.isOpen_range hD) hL) F.inclusion

theorem boundaryDiffeomorphism_conditional : boundaryDiffeomorphismType.{u,w} := by
  intro m n p M N P _ _ _ _ _ S T D hD f g hf hg hm C hC U hU E Cₗ Cᵣ hCₗ hCᵣ
  dsimp only [HasBoundaryDiffeomorphism]
  let := U.hausdorff
  let := U.secondCountable
  let S' := resolvedManifold S
  let T' := resolvedManifold T
  obtain ⟨hf', hg', hmₗ, hmᵣ⟩ := resolvedMatching_conditional S T f g hf hg hm
  obtain ⟨Eₗ, _⟩ := Geo06.CornerFiberProduct.fiber_product.{u,u,w,u} S' T hD
    (f ∘ faceProjection S.atlas) g hf' hg hmₗ Cₗ hCₗ
  obtain ⟨Eᵣ, _⟩ := Geo06.CornerFiberProduct.fiber_product.{u,u,w,u} S T' hD
    f (g ∘ faceProjection T.atlas) hf hg' hmᵣ Cᵣ hCᵣ
  obtain ⟨J₀, hJ, hleft, hright⟩ := Geo06.CornerProductOrientation.product_boundary S T C hC U hU
  let J : (ResolvedFaceSpace S.atlas × N) ⊕ (M × ResolvedFaceSpace T.atlas) ≃ₜ
      ResolvedFaceSpace U.atlas := J₀
  obtain ⟨F, L, hL, hLi, hface⟩ := actual_resolved_preimage one_le_smooth U.maximal.1 E
  let K := restrictProductBoundary (f := f) (g := g) (J := J) hJ
  let H := K.trans L.symm
  obtain ⟨hbase, hrestrict⟩ := restricted_face_identification (E := E) (J := J) hJ L hface
  refine ⟨Eₗ, Eᵣ, J, H, hJ, hbase, hrestrict, ?_, ?_⟩
  · have hA := (Geo06.CornerManifolds.maximalExtensionAt_isMaximal
      (product_atlas Cₗ _ _ S'.maximal.1 T.maximal.1)).1.1
    have hcoord := hleft Cₗ
    change SheetwiseLinear
      (cornerMaximalExtension (productAtlas Cₗ (boundaryAtlas S) T.atlas))
      (boundaryAtlas U) (fun z => J (.inl z)) at hcoord
    rw [boundaryAtlas_eq S, boundaryAtlas_eq U] at hcoord
    exact pullback_smoothSheet Eₗ F hA (resolvedAtlas_isAtlas_all U.maximal.1)
      (resolvedAtlas_isAtlas_all E.manifold.maximal.1) L hL hLi
      (J.isOpenEmbedding.comp IsOpenEmbedding.inl) hcoord
      (H.isOpenEmbedding.comp IsOpenEmbedding.inl) (by
        intro x
        change (L (L.symm (K (.inl x)))).val = J (.inl x.val)
        rw [L.apply_symm_apply]
        rfl)
  · have hA := (Geo06.CornerManifolds.maximalExtensionAt_isMaximal
      (product_atlas Cᵣ _ _ S.maximal.1 T'.maximal.1)).1.1
    have hcoord := hright Cᵣ
    change SheetwiseLinear
      (cornerMaximalExtension (productAtlas Cᵣ S.atlas (boundaryAtlas T)))
      (boundaryAtlas U) (fun z => J (.inr z)) at hcoord
    rw [boundaryAtlas_eq T, boundaryAtlas_eq U] at hcoord
    exact pullback_smoothSheet Eᵣ F hA (resolvedAtlas_isAtlas_all U.maximal.1)
      (resolvedAtlas_isAtlas_all E.manifold.maximal.1) L hL hLi
      (J.isOpenEmbedding.comp IsOpenEmbedding.inr) hcoord
      (H.isOpenEmbedding.comp IsOpenEmbedding.inr) (by
        intro x
        change (L (L.symm (K (.inr x)))).val = J (.inr x.val)
        rw [L.apply_symm_apply]
        rfl)

theorem fiberProductBoundary_conditional : fiberProductBoundaryType.{u,w} := by
  intro m n p M N P _ _ _ _ _ S T D hD f g hf hg hm
  obtain ⟨C, U, hC, hU, hsub⟩ := Geo06.CornerProductOrientation.labelled_product S T
  let Cₗ := SmoothManifolds.CornerProducts.productCoordinates (m-1) n
  let Cᵣ := SmoothManifolds.CornerProducts.productCoordinates m (n-1)
  obtain ⟨E, hE⟩ :=
    Geo06.CornerFiberProduct.fiber_product.{u,u,w,u} S T hD f g hf hg hm C hC
  have htangent := hE.2.2.2.2.1
  clear hE
  revert E htangent
  rw [← hU]
  intro E htangent
  exact ⟨C, U, E, Cₗ, Cᵣ, hU, htangent,
    boundaryDiffeomorphism_conditional S T hD f g hf hg hm C hC U hsub E Cₗ Cᵣ
      (fun a b => ⟨SmoothManifolds.CornerProducts.productLabels a b⟩)
      (fun a b => ⟨SmoothManifolds.CornerProducts.productLabels a b⟩)⟩

open private localDifference difference_surjective_on_lineality from MathGenome.Internal.SmoothManifoldCalculus.Geo06.CornerFiberProduct

theorem outwardKernelLift_conditional : outwardKernelLiftType.{u,w} := by
  intro m n p M N P _ _ _ S T D f g hf hg hm C z a b ha hza hb hzb hlabels d hd hzd
  dsimp only
  intro i
  let x := (productChart C a b).2 z.val
  let L := coordinateDifference C a b d f g z.val
  let L₀ := L.toLinearMap.comp (modelLineality x).subtype
  have honto : Function.Surjective L₀ := by
    intro y
    obtain ⟨w, hw, heq⟩ := difference_surjective_on_lineality hlabels
      (matching_lineality S.maximal.1 T.maximal.1 hf hg hm ha hza hb hzb hd hzd) y
    exact ⟨⟨w, hw⟩, heq⟩
  obtain ⟨s, hs⟩ := L₀.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr honto)
  let w : Euclidean (m + n) := fun j => if j = i.val then -1 else 0
  have hs' (y : Euclidean p) : L (s y).val = y :=
    LinearMap.congr_fun hs y
  refine ⟨(modelLineality x).subtype.comp s, w - (s (L w)).val,
    fun y => ⟨hs' y, (s y).property⟩, ?_, ?_⟩
  · change L (w - (s (L w)).val) = 0
    rw [map_sub, hs', sub_self]
  · have hi := Finset.mem_filter.mp i.property
    have hzero := (s (L w)).property i.val hi.2.1 hi.2.2
    change w i.val - (s (L w)).val i.val = -1
    simp [w, hzero]

open private local_difference_extension from MathGenome.Internal.SmoothManifoldCalculus.Geo06.CornerFiberProduct
open private all_slice_inclusion_injective derivative_zero_on_preimage from MathGenome.Internal.SmoothManifoldCalculus.Geo06.CornerTransverseInverseImage

open private slice_inclusion_derivative insertLeadingLinear insertLeading mem_active
  from MathGenome.Internal.SmoothManifoldCalculus.Geo06.CornerTransverseInverseImage

theorem sliceOutwardVector_conditional : sliceOutwardVectorType.{u} := by
  intro n d X _ Z a b hslice z hz i
  have hs := hslice
  obtain ⟨hd, hk, _, _, hcoord⟩ := hslice
  have hi := (mem_active (b.2 z) i.val).mp i.property
  let j := Fin.castLE hd i.val
  have hj : j ∈ activeCoordinates (a.2 z.val) :=
    (mem_active _ _).mpr ⟨hk.symm ▸ hi.1, (hcoord z hz i.val).symm ▸ hi.2⟩
  let v : Euclidean d := fun k => if k = i.val then -1 else 0
  refine ⟨⟨j,hj⟩, rfl, v, by simp [v], ?_⟩
  rw [slice_inclusion_derivative hs hz]
  change insertLeading v j = -1
  simp [insertLeading, j, v]

theorem coordinateKernelExact_conditional : coordinateKernelExactType.{u,v,w} := by
  intro m n p M N P _ _ _ S T D f g hf hg hm C E z a b ha hza hb hzb labels d hd hzd e he hze
  dsimp only
  let c := productChart C a b
  let A := cornerMaximalExtension (productAtlas C S.atlas T.atlas)
  let I := (cornerChartDerivative e c (Subtype.val : fiberProduct f g → M × N) z).toLinearMap
  let L := (coordinateDifference C a b d f g z.val).toLinearMap
  have ⟨hA, hincl⟩ := Geo06.CornerManifolds.maximalExtensionAt_isMaximal
    (product_atlas C _ _ S.maximal.1 T.maximal.1)
  have hc : c ∈ A := hincl ⟨a, ha, b, hb, rfl⟩
  have hzc : z.val ∈ c.2.source := by
    rw [(SmoothManifolds.CornerProducts.product_chart C a b).1]
    exact ⟨hza, hzb⟩
  have hmatch := matching_lineality S.maximal.1 T.maximal.1 hf hg hm ha hza hb hzb hd hzd
  have hL : ∀ y, ∃ v ∈ modelLineality (c.2 z.val), L v = y :=
    difference_surjective_on_lineality labels hmatch
  have hsurj : Function.Surjective L :=
    fun y => let ⟨v, _, hv⟩ := hL y; ⟨v, hv⟩
  have hAstable : maximalExtensionAt ⊤ A = A := by
    obtain ⟨hA', hAin⟩ := Geo06.CornerManifolds.maximalExtensionAt_isMaximal hA.1
    exact hA.2 _ hA'.1 hAin
  have hI : Function.Injective I :=
    all_slice_inclusion_injective one_le_smooth hA.1 E
      (hAstable.symm ▸ E.inclusion) he hze hc hzc
  obtain ⟨U, W, F, hU, hW, hzU, hzW, hUt, hF, hzero, hderiv⟩ :=
    local_difference_extension hf hg C ha hb hd hza hzb hzd
  have hcomposite := derivative_zero_on_preimage one_le_smooth hze hzc
    (E.inclusion.2 _ he _ hc) hU hzU
    ((hF.contDiffAt (hW.mem_nhds hzW)).differentiableAt (by simp))
    (fun y hy hz => (hzero y hy).mp hz)
  rw [hderiv] at hcomposite
  have hle : LinearMap.range I ≤ LinearMap.ker L := by
    rintro _ ⟨v, rfl⟩
    exact DFunLike.congr_fun hcomposite v
  have hfE (d : ℕ) : Module.finrank ℝ (Euclidean d) = d := by simp [Euclidean]
  have hdim := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hfE, hfE] at hdim
  have hrange : Module.finrank ℝ (LinearMap.range I) = m+n-p := by
    rw [← (LinearEquiv.ofInjective I hI).finrank_eq, hfE]
  refine ⟨by omega, hI, Submodule.eq_of_le_of_finrank_le hle ?_, hL⟩
  rw [hrange]
  change Module.finrank ℝ (LinearMap.ker L) ≤ m+n-p
  omega

open private chart_domain_open mem_chart_domain from MathGenome.Internal.SmoothManifoldCalculus.Geo06.CornerTransverseInverseImage

private theorem orthantDerivative_continuous {n : ℕ} {k : Fin (n+1)} {V : Type v}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {s : Set (Orthant n k)}
    (hs : IsOpen s) {f : Orthant n k → V}
    (hf : OrthantContDiffOn ⊤ s (fun x => f x.val)) :
    Continuous (fun x : s => Specs.Geo06.CornerManifolds.orthantDerivative s f x.val) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨U, hU, hxU, F, hF, heq⟩ := hf x
  let j : s → Euclidean n := fun y => y.val.val
  have hj : Continuous j := continuous_subtype_val.comp continuous_subtype_val
  have hU' : ∀ᶠ y in 𝓝 x, j y ∈ U := hj.continuousAt (hU.mem_nhds hxU)
  have hdiff (y : s) (hy : j y ∈ U) :
      Specs.Geo06.CornerManifolds.orthantDerivative s f y.val = fderiv ℝ F (j y) :=
    Geo06.CornerManifolds.orthantDerivative_eq_fderiv hs y.property hU hy
      ((hF.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp))
      (fun z hz hzu => heq ⟨z,hz⟩ hzu)
  have hFcont : ContinuousAt (fderiv ℝ F) (j x) :=
    (hF.contDiffAt (hU.mem_nhds hxU)).continuousAt_fderiv (by simp)
  exact (hFcont.comp hj.continuousAt).congr (hU'.mono fun y hy => (hdiff y hy).symm)

theorem ordinaryChartDerivative_continuous {n p : ℕ} {M : Type u} {P : Type w}
    [TopologicalSpace M] [TopologicalSpace P] {A : Set (CornerChart n M)}
    {D : Set (ModelChart p .euclidean P)} {f : M → P}
    (hf : CornerOrdinaryContDiff ⊤ A D f) {a : CornerChart n M} (ha : a ∈ A)
    {d : ModelChart p .euclidean P} (hd : d ∈ D) :
    Continuous (fun x : {x : M | x ∈ a.2.source ∧ f x ∈ d.source} =>
      ordinaryChartDerivative a d f x.val) := by
  let X := {x : M | x ∈ a.2.source ∧ f x ∈ d.source}
  let j (x : X) : cornerDomain a d.source f :=
    ⟨a.2 x.val, mem_chart_domain a x.property.1 x.property.2⟩
  have hj : Continuous j := by
    apply continuous_induced_rng.mpr
    let φ (x : X) : a.2.source := ⟨x.val,x.property.1⟩
    have hφ : Continuous φ := continuous_subtype_val.subtype_mk _
    exact a.2.continuousOn.domRestrict.comp hφ
  exact (orthantDerivative_continuous (chart_domain_open a d.open_source hf.1)
    (hf.2 a ha d hd)).comp hj

theorem cornerChartDerivative_continuous {n m : ℕ} {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] {A : Set (CornerChart n X)}
    {B : Set (CornerChart m Y)} {f : X → Y}
    (hf : CornerMapContDiffIn ⊤ A B f) {a : CornerChart n X} (ha : a ∈ A)
    {b : CornerChart m Y} (hb : b ∈ B) :
    Continuous (fun x : {x : X | x ∈ a.2.source ∧ f x ∈ b.2.source} =>
      cornerChartDerivative a b f x.val) := by
  let X' := {x : X | x ∈ a.2.source ∧ f x ∈ b.2.source}
  let j (x : X') : cornerDomain a b.2.source f :=
    ⟨a.2 x.val, mem_chart_domain a x.property.1 x.property.2⟩
  have hj : Continuous j := by
    apply continuous_induced_rng.mpr
    let φ (x : X') : a.2.source := ⟨x.val,x.property.1⟩
    have hφ : Continuous φ := continuous_subtype_val.subtype_mk _
    exact a.2.continuousOn.domRestrict.comp hφ
  exact (orthantDerivative_continuous (f := fun y => (b.2 (f (a.2.symm y))).val)
    (chart_domain_open a b.2.open_source hf.1) (hf.2 a ha b hb)).comp hj

open Filter
open scoped Ring

private theorem local_rightInverse {X : Type u} {V W : Type v} [TopologicalSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {L : X → V →L[ℝ] W} {x : X} (hL : ContinuousAt L x)
    (honto : Function.Surjective (L x)) :
    ∃ s : X → W →L[ℝ] V, ContinuousAt s x ∧ ∀ᶠ y in 𝓝 x, ∀ w, L y (s y w) = w := by
  obtain ⟨J, hJ⟩ := (L x).toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr honto)
  let s₀ := J.toContinuousLinearMap
  let B (y : X) := (L y).comp s₀
  have hB : ContinuousAt B x := hL.clm_comp continuousAt_const
  have hBx : B x = 1 := by
    apply ContinuousLinearMap.ext
    exact LinearMap.congr_fun hJ
  have hunit : ∀ᶠ y in 𝓝 x, IsUnit (B y) :=
    hB (Units.isOpen.mem_nhds (show IsUnit (B x) by rw [hBx]; exact isUnit_one))
  have hinv : ContinuousAt (fun y => Ring.inverse (B y)) x :=
    (show ContinuousAt Ring.inverse (B x) by
      rw [hBx]
      exact NormedRing.inverse_continuousAt 1).comp hB
  refine ⟨fun y => s₀.comp (Ring.inverse (B y)), continuousAt_const.clm_comp hinv, ?_⟩
  filter_upwards [hunit] with y hy w
  have he := DFunLike.congr_fun (Ring.mul_inverse_cancel (B y) hy) w
  exact he

section Determinants

open Module
open SmoothManifolds.OrientationData (IsPositive)
open SmoothManifolds.OrientationProductData (determinantMap orderedWedge)
open SmoothManifolds.BoundaryOrientationData (normalWedge castExterior)
open SmoothManifolds.BoundaryOrientations
  (coe_normalWedge coe_castExterior coe_orderedWedge coe_determinantMap
    exteriorMap_comp_apply positive_map_iff positive_smul_iff)
open SmoothManifolds.OrientationProducts (orderedWedge_ne_zero topExterior_map_eq_smul)

private theorem coe_kernelFirstWedge {V K W : Type u}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup K] [Module ℝ K]
    [AddCommGroup W] [Module ℝ W] {k p : ℕ}
    (I : K →ₗ[ℝ] V) (s : W →ₗ[ℝ] V) (ξ : ⋀[ℝ]^k K) (η : ⋀[ℝ]^p W) :
    (kernelFirstWedge I s ξ η : ExteriorAlgebra ℝ V) =
      ExteriorAlgebra.map I ξ.val * ExteriorAlgebra.map s η.val := by
  simp only [kernelFirstWedge, LinearMap.compl₁₂_apply, exteriorPower.wedge,
    DirectSum.gMulLHom_apply_apply, SetLike.coe_gMul, exteriorPower.coe_map]

theorem normalKernelWedge_conditional : normalKernelWedgeType.{u} := by
  intro V K W F B _ _ _ _ _ _ _ _ _ _ k p I D J G s h v η θ
  apply Subtype.ext
  simp only [coe_castExterior, coe_normalWedge, coe_kernelFirstWedge, map_mul,
    exteriorMap_comp_apply, ExteriorAlgebra.map_apply_ι, h, mul_assoc]

private theorem wedge_via_sum {V K W : Type u}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup K] [Module ℝ K]
    [AddCommGroup W] [Module ℝ W] {k p : ℕ}
    (I : K →ₗ[ℝ] V) (s : W →ₗ[ℝ] V) (ξ : ⋀[ℝ]^k K) (η : ⋀[ℝ]^p W) :
    kernelFirstWedge I s ξ η = exteriorPower.map (k+p) (I.coprod s) (orderedWedge k p K W ξ η) := by
  apply Subtype.ext
  have hI : (I.coprod s).comp (LinearMap.inl ℝ K W) = I := by ext; simp
  have hs : (I.coprod s).comp (LinearMap.inr ℝ K W) = s := by ext; simp
  simp only [coe_kernelFirstWedge, exteriorPower.coe_map, coe_orderedWedge, map_mul,
    exteriorMap_comp_apply, hI, hs]

private theorem topExterior_endomorphism {V : Type u} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {d : ℕ} (hd : finrank ℝ V = d)
    (A : V →ₗ[ℝ] V) (v : ⋀[ℝ]^d V) :
    exteriorPower.map d A v = A.det • v := by
  let E := (Module.finBasisOfFinrankEq ℝ V hd).equivFun
  let G := E.toLinearMap.comp (A.comp E.symm.toLinearMap)
  have heq : E.toLinearMap.comp A = G.comp E.toLinearMap := by ext x; simp [G]
  have hdet : G.det = A.det := LinearMap.det_conj A E
  apply (determinantMap d E).injective
  change exteriorPower.map d E.toLinearMap (exteriorPower.map d A v) =
    exteriorPower.map d E.toLinearMap (A.det • v)
  rw [map_smul, ← LinearMap.comp_apply, ← exteriorPower.map_comp, heq,
    exteriorPower.map_comp, LinearMap.comp_apply, topExterior_map_eq_smul, hdet]

private theorem shear_det {K W : Type u} [AddCommGroup K] [Module ℝ K]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ K] [FiniteDimensional ℝ W]
    (A : W →ₗ[ℝ] K) :
    (((LinearMap.fst ℝ K W) + A.comp (LinearMap.snd ℝ K W)).prod
      (LinearMap.snd ℝ K W)).det = 1 := by
  classical
  let b := Module.finBasis ℝ K
  let c := Module.finBasis ℝ W
  rw [← LinearMap.det_toMatrix (b.prod c)]
  have hm : LinearMap.toMatrix (b.prod c) (b.prod c)
      (((LinearMap.fst ℝ K W) + A.comp (LinearMap.snd ℝ K W)).prod
        (LinearMap.snd ℝ K W)) =
      Matrix.fromBlocks 1 (LinearMap.toMatrix c b A) 0 1 := by
    ext (i | i) (j | j) <;> simp [LinearMap.toMatrix_apply', Matrix.one_apply, Finsupp.single_apply, eq_comm]
  rw [hm, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one, one_mul]

private theorem kernelFirstWedge_independent
    {V K W : Type u} [AddCommGroup V] [Module ℝ V] [AddCommGroup K] [Module ℝ K]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ K] [FiniteDimensional ℝ W]
    {k p : ℕ} (hk : finrank ℝ K = k) (hp : finrank ℝ W = p)
    {I : K →ₗ[ℝ] V} {L : V →ₗ[ℝ] W} (hI : Function.Injective I)
    (hker : LinearMap.range I = LinearMap.ker L)
    {s t : W →ₗ[ℝ] V} (hs : ∀ y, L (s y) = y) (ht : ∀ y, L (t y) = y)
    (ξ : ⋀[ℝ]^k K) (η : ⋀[ℝ]^p W) :
    kernelFirstWedge I s ξ η = kernelFirstWedge I t ξ η := by
  let D : W →ₗ[ℝ] LinearMap.range I := (t - s).codRestrict _ (fun y => by
    rw [hker, LinearMap.mem_ker, LinearMap.sub_apply, map_sub, hs, ht, sub_self])
  let A := (LinearEquiv.ofInjective I hI).symm.toLinearMap.comp D
  have hA (y : W) : I (A y) = t y - s y := LinearEquiv.ofInjective_symm_apply I (h := hI) (D y)
  let S := ((LinearMap.fst ℝ K W) + A.comp (LinearMap.snd ℝ K W)).prod
    (LinearMap.snd ℝ K W)
  have hcomp : (I.coprod s).comp S = I.coprod t := by
    apply LinearMap.ext
    rintro ⟨a,b⟩
    change I (a + A b) + s b = I a + t b
    rw [map_add, hA, add_assoc, sub_add_cancel]
  have hdet : S.det = 1 := shear_det A
  have hdim : finrank ℝ (K × W) = k+p := by rw [finrank_prod, hk, hp]
  rw [wedge_via_sum, wedge_via_sum, ← hcomp, exteriorPower.map_comp, LinearMap.comp_apply,
    topExterior_endomorphism hdim, hdet, one_smul]

private theorem split_bijective {V K W : Type u}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup K] [Module ℝ K]
    [AddCommGroup W] [Module ℝ W]
    {I : K →ₗ[ℝ] V} {L : V →ₗ[ℝ] W} (hI : Function.Injective I)
    (hker : LinearMap.range I = LinearMap.ker L)
    {s : W →ₗ[ℝ] V} (hs : ∀ y, L (s y) = y) :
    Function.Bijective (I.coprod s) := by
  have hzero (x : K) : L (I x) = 0 := by
    change I x ∈ LinearMap.ker L
    rw [← hker]
    exact LinearMap.mem_range_self I x
  constructor
  · rintro ⟨x,y⟩ ⟨x',y'⟩ h
    change I x + s y = I x' + s y' at h
    have hy : y = y' := by
      simpa only [map_add, hzero, hs, zero_add] using congrArg L h
    subst y'
    exact Prod.ext (hI (add_right_cancel h)) rfl
  · intro v
    have hv : v - s (L v) ∈ LinearMap.range I := by
      rw [hker, LinearMap.mem_ker, map_sub, hs, sub_self]
    obtain ⟨x, hx⟩ := hv
    exact ⟨(x, L v), by change I x + s (L v) = v; rw [hx, sub_add_cancel]⟩

theorem kernelFirstOrientation_conditional : kernelFirstOrientationType.{u} := by
  intro V K W _ _ _ _ _ _ _ _ _ k p hk hp I L hI hker hsurj r t
  obtain ⟨s, hs₀⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hsurj)
  have hs (y : W) : L (s y) = y := LinearMap.congr_fun hs₀ y
  let E := LinearEquiv.ofBijective (I.coprod s) (split_bijective hI hker hs)
  let F : (⋀[ℝ]^k K) →ₗ[ℝ] (⋀[ℝ]^(k+p) V) :=
    LinearMap.applyₗ (R := ℝ) t.someVector ∘ₗ kernelFirstWedge I s
  have hF (ξ : ⋀[ℝ]^k K) :
      F ξ = determinantMap (k+p) E (orderedWedge k p K W ξ t.someVector) :=
    wedge_via_sum I s ξ t.someVector
  have hi : Function.Injective F := by
    intro x y h
    by_contra hne
    have hh : F (x - y) = 0 := by rw [map_sub, h, sub_self]
    rw [hF, LinearEquiv.map_eq_zero_iff] at hh
    exact orderedWedge_ne_zero hk hp (sub_ne_zero.mpr hne) t.someVector_ne_zero hh
  have hdim : finrank ℝ V = k+p := by rw [← E.finrank_eq, finrank_prod, hk, hp]
  have hS : Function.Surjective F := by
    have heq : finrank ℝ (⋀[ℝ]^k K) = finrank ℝ (⋀[ℝ]^(k+p) V) := by
      simp [exteriorPower.finrank_eq, hk, hdim]
    exact (LinearEquiv.ofInjectiveOfFinrankEq F hi heq).surjective
  let G := LinearEquiv.ofBijective F ⟨hi, hS⟩
  let o := Module.Ray.map G.symm r
  have hpos (ξ : ⋀[ℝ]^k K) : IsPositive o ξ ↔ IsPositive r (F ξ) := by
    have h := positive_map_iff G.symm r (G ξ)
    rw [G.symm_apply_apply] at h
    exact h
  have htarget : IsPositive t t.someVector := ⟨t.someVector_ne_zero, t.someVector_ray⟩
  refine ⟨o, ?_, ?_⟩
  · intro s' hs' ξ η hη
    have hη' := hη
    rw [← t.someVector_ray, SmoothManifolds.OrientationResults.positive_iff_pos_smul] at hη'
    obtain ⟨a, ha, rfl⟩ := hη'
    rw [← kernelFirstWedge_independent hk hp hI hker hs hs', map_smul, positive_smul_iff _ _ ha]
    exact hpos ξ
  · intro o' ho'
    have hξ := (ho' s hs o'.someVector t.someVector htarget).mp
      ⟨o'.someVector_ne_zero, o'.someVector_ray⟩
    have hξ' := (hpos o'.someVector).mpr hξ
    exact o'.someVector_ray.symm.trans hξ'.2

theorem coordinateKernelOrientation_conditional : coordinateKernelOrientationType.{u,v,w} := by
  intro m n p M N P _ _ _ S T D f g hf hg hm C E z a b ha hza hb hzb labels d hd hzd e he hze
  obtain ⟨_, hI, hker, hL⟩ := coordinateKernelExact_conditional S T f g hf hg hm C E z a b
    ha hza hb hzb labels d hd hzd e he hze
  dsimp only
  intro r t
  exact kernelFirstOrientation_conditional (by simp [Euclidean]) (by simp [Euclidean]) _ _ hI hker
    (fun y => let ⟨v, _, hv⟩ := hL y; ⟨v, hv⟩) r t

theorem kernelFirstFaceSign_conditional : kernelFirstFaceSignType.{u} := by
  intro V K W F B _ _ _ _ _ _ _ _ _ _ k p I D J G L s h hs v ε r rF t q qB qF hq hqF hB hF η
  let θ := t.someVector
  have hθ : IsPositive t θ := ⟨t.someVector_ne_zero, t.someVector_ray⟩
  calc
    IsPositive qB η ↔ IsPositive q (normalWedge J v η) := hB η
    _ ↔ IsPositive r (kernelFirstWedge I (D.comp s) (normalWedge J v η) θ) :=
      hq (D.comp s) hs _ _ hθ
    _ ↔ IsPositive r (castExterior (Nat.add_right_comm k p 1)
        (normalWedge D (I v) (kernelFirstWedge G s η θ))) := by
      rw [normalKernelWedge_conditional I D J G s h]
    _ ↔ IsPositive rF (ε • kernelFirstWedge G s η θ) := (hF _).symm
    _ ↔ IsPositive qF (ε • η) := by
      simpa only [map_smul, LinearMap.smul_apply] using (hqF s hs (ε • η) θ hθ).symm

theorem kernelFirstRay_changeCoordinates {K V W K' V' W' : Type u}
    [AddCommGroup K] [Module ℝ K] [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] [AddCommGroup K'] [Module ℝ K']
    [AddCommGroup V'] [Module ℝ V'] [AddCommGroup W'] [Module ℝ W']
    {k p : ℕ} {I : K →ₗ[ℝ] V} {L : V →ₗ[ℝ] W} {I' : K' →ₗ[ℝ] V'} {L' : V' →ₗ[ℝ] W'}
    (A : K ≃ₗ[ℝ] K') (B : V ≃ₗ[ℝ] V') (C : W ≃ₗ[ℝ] W')
    (hI : I'.comp A.toLinearMap = B.toLinearMap.comp I)
    (hL : L'.comp B.toLinearMap = C.toLinearMap.comp L)
    {r : Ray ℝ (⋀[ℝ]^(k+p) V)} {t : Ray ℝ (⋀[ℝ]^p W)} {o : Ray ℝ (⋀[ℝ]^k K)}
    (h : IsKernelFirstRay I L r t o) :
    IsKernelFirstRay I' L' (Ray.map (determinantMap (k+p) B) r)
      (Ray.map (determinantMap p C) t) (Ray.map (determinantMap k A) o) := by
  intro s' hs' ξ' η' hη'
  obtain ⟨ξ, rfl⟩ := (determinantMap k A).surjective ξ'
  obtain ⟨η, rfl⟩ := (determinantMap p C).surjective η'
  let s := B.symm.toLinearMap.comp (s'.comp C.toLinearMap)
  have hconj : s'.comp C.toLinearMap = B.toLinearMap.comp s := by
    apply LinearMap.ext
    intro y
    exact (B.apply_symm_apply (s' (C y))).symm
  have hs (y : W) : L (s y) = y := by
    apply C.injective
    have he := DFunLike.congr_fun hL (s y)
    change L' (B (s y)) = C (L (s y)) at he
    rw [← he]
    change L' (B (B.symm (s' (C y)))) = C y
    rw [B.apply_symm_apply, hs']
  have hwedge :
      kernelFirstWedge I' s' (determinantMap k A ξ) (determinantMap p C η) =
        determinantMap (k+p) B (kernelFirstWedge I s ξ η) := by
    apply Subtype.ext
    simp only [coe_kernelFirstWedge, coe_determinantMap, exteriorMap_comp_apply, map_mul, hI, hconj]
  rw [hwedge, positive_map_iff, positive_map_iff]
  exact h s hs ξ η ((positive_map_iff _ _ _).mp hη')

theorem kernelFirst_sign_locallyConstant {X : Type w} {K V W : Type u} [TopologicalSpace X]
    [NormedAddCommGroup K] [NormedSpace ℝ K] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    {k p : ℕ} (bK : Basis (Fin k) ℝ K) (bV : Basis (Fin (k+p)) ℝ V)
    (bW : Basis (Fin p) ℝ W) {I : X → K →L[ℝ] V} {L : X → V →L[ℝ] W}
    (hI : Continuous I) (hL : Continuous L) (hIinj : ∀ x, Function.Injective (I x))
    (hker : ∀ x, LinearMap.range (I x).toLinearMap = LinearMap.ker (L x).toLinearMap)
    (hsurj : ∀ x, Function.Surjective (L x))
    (r : Ray ℝ (⋀[ℝ]^(k+p) V)) (t : Ray ℝ (⋀[ℝ]^p W))
    (o : X → Ray ℝ (⋀[ℝ]^k K))
    (ho : ∀ x, IsKernelFirstRay (I x).toLinearMap (L x).toLinearMap r t (o x)) :
    IsLocallyConstant (fun x => IsPositive (o x) (exteriorPower.ιMulti ℝ k bK)) := by
  classical
  let τ := exteriorPower.ιMulti ℝ k bK
  let ξ := exteriorPower.ιMulti ℝ (k+p) bV
  let η := exteriorPower.ιMulti ℝ p bW
  have hV : finrank ℝ V = k+p := by simpa using (Module.finrank_eq_card_basis bV)
  have hW : finrank ℝ W = p := by simpa using (Module.finrank_eq_card_basis bW)
  have hlineV : finrank ℝ (⋀[ℝ]^(k+p) V) = 1 := by simp [exteriorPower.finrank_eq, hV]
  have hlineW : finrank ℝ (⋀[ℝ]^p W) = 1 := by simp [exteriorPower.finrank_eq, hW]
  have hξ : ξ ≠ 0 := SmoothManifolds.OrientationProducts.basisWedge_ne_zero bV
  obtain ⟨α, hα⟩ := exists_smul_eq_of_finrank_eq_one hlineW
    (SmoothManifolds.OrientationProducts.basisWedge_ne_zero bW) t.someVector
  obtain ⟨μ, hμ⟩ := exists_smul_eq_of_finrank_eq_one hlineV hξ r.someVector
  have hμ₀ : μ ≠ 0 := by
    intro h
    exact r.someVector_ne_zero (by simp [← hμ, h])
  have htarget : IsPositive t t.someVector := ⟨t.someVector_ne_zero, t.someVector_ray⟩
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  obtain ⟨s, hs, hsRight⟩ := local_rightInverse hL.continuousAt (hsurj x)
  have hsx := hsRight.self_of_nhds
  let frame (y : X) : Fin (k+p) → V :=
    Fin.append (fun i => I y (bK i)) (fun j => s y (bW j))
  let coefficient (y : X) : ℝ := (α * bV.det (frame y)) / μ
  have hframe (i : Fin (k+p)) : ContinuousAt (fun y => frame y i) x := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa [frame] using hI.continuousAt.clm_apply (continuousAt_const (y := bK j))
    · simpa [frame] using hs.clm_apply (continuousAt_const (y := bW j))
  have hcoef : ContinuousAt coefficient x := by
    unfold coefficient
    apply (continuousAt_const.mul ?_).div_const
    simp only [Basis.det_apply]
    have hmatrix : ContinuousAt (fun y => bV.toMatrix (frame y)) x :=
      continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j =>
        (bV.coord i).toContinuousLinearMap.continuous.continuousAt.comp (hframe j)
    have hdet : Continuous (Matrix.det : Matrix (Fin (k+p)) (Fin (k+p)) ℝ → ℝ) :=
      continuous_id.matrix_det
    exact hdet.continuousAt.comp hmatrix
  have wedge_eq (y : X) : kernelFirstWedge (I y).toLinearMap (s y).toLinearMap τ t.someVector =
      coefficient y • r.someVector := by
    rw [← hα, map_smul, wedge_via_sum, SmoothManifolds.OrientationProducts.orderedWedge_basis,
      exteriorPower.map_apply_ιMulti]
    have hframe' :
        ((I y).toLinearMap.coprod (s y).toLinearMap) ∘
          Fin.append (fun i => (bK i, (0 : W))) (fun j => ((0 : K), bW j)) =
        frame y := by
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [frame]
    have hbasis : exteriorPower.ιMulti ℝ (k+p) (frame y) = bV.det (frame y) • ξ := by
      obtain ⟨a, ha⟩ := exists_smul_eq_of_finrank_eq_one hlineV hξ
        (exteriorPower.ιMulti ℝ (k+p) (frame y))
      have he := congrArg (exteriorPower.alternatingMapLinearEquiv bV.det) ha
      have ha' : a = bV.det (frame y) := by
        simpa [ξ, Basis.det_self, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti] using he
      exact ha' ▸ ha.symm
    rw [hframe', hbasis, smul_smul, ← hμ, smul_smul]
    congr 1
    exact (div_mul_cancel₀ _ hμ₀).symm
  have htest (y : X) (hy : ∀ w, L y (s y w) = w) :
      IsPositive (o y) τ ↔ 0 < coefficient y := by
    have hpositive := SmoothManifolds.OrientationResults.positive_iff_pos_smul
      r.someVector r.someVector_ne_zero (coefficient y • r.someVector)
    rw [r.someVector_ray] at hpositive
    rw [ho y (s y).toLinearMap hy _ _ htarget, wedge_eq, hpositive]
    constructor
    · rintro ⟨a, ha, he⟩
      exact (smul_left_injective ℝ r.someVector_ne_zero he).symm ▸ ha
    · intro h
      exact ⟨coefficient y, h, rfl⟩
  have hne : coefficient x ≠ 0 := by
    intro hzero
    have hz : kernelFirstWedge (I x).toLinearMap (s x).toLinearMap τ t.someVector = 0 := by
      simp [wedge_eq, hzero]
    let E := LinearEquiv.ofBijective _ (split_bijective (hIinj x) (hker x) hsx)
    have heq := wedge_via_sum (I x).toLinearMap (s x).toLinearMap τ t.someVector
    rw [hz] at heq
    have hmap : determinantMap (k+p) E (orderedWedge k p K W τ t.someVector) = 0 := heq.symm
    let := bK.finiteDimensional_of_finite
    exact orderedWedge_ne_zero (by simpa using Module.finrank_eq_card_basis bK) hW
      (SmoothManifolds.OrientationProducts.basisWedge_ne_zero bK) t.someVector_ne_zero
      ((LinearEquiv.map_eq_zero_iff _).mp hmap)
  rcases lt_or_gt_of_ne hne with hn | hp
  · have hnear : ∀ᶠ y in 𝓝 x, coefficient y < 0 := hcoef (Iio_mem_nhds hn)
    filter_upwards [hsRight, hnear] with y hy hy'
    exact propext ((htest y hy).trans ((iff_of_false hy'.not_gt hn.not_gt).trans (htest x hsx).symm))
  · have hnear : ∀ᶠ y in 𝓝 x, 0 < coefficient y := hcoef (Ioi_mem_nhds hp)
    filter_upwards [hsRight, hnear] with y hy hy'
    exact propext ((htest y hy).trans ((iff_of_true hy' hp).trans (htest x hsx).symm))

set_option maxHeartbeats 420000 in
theorem coordinateKernelOrientationLocallyConstant_conditional :
    coordinateKernelOrientationLocallyConstantType.{u,v,w} := by
  intro m n p M N P _ _ _ S T D f g hf hg hm C E a b ha hb labels d hd e he
  dsimp only
  intro r t
  let X := {z : fiberProduct f g | z ∈ e.2.source ∧ z.val.1 ∈ a.2.source ∧
    z.val.2 ∈ b.2.source ∧ f z.val.1 ∈ d.source}
  let c := productChart C a b
  let I (z : X) := cornerChartDerivative e c (Subtype.val : fiberProduct f g → M × N) z.val
  let L (z : X) := coordinateDifference C a b d f g z.val.val
  have hexact (z : X) := coordinateKernelExact_conditional S T f g hf hg hm C E z.val a b
    ha z.property.2.1 hb z.property.2.2.1 labels d hd z.property.2.2.2 e he z.property.1
  have horient (z : X) : ∃ o, IsKernelFirstRay (I z).toLinearMap (L z).toLinearMap r t o :=
    (coordinateKernelOrientation_conditional S T f g hf hg hm C E z.val a b ha z.property.2.1
      hb z.property.2.2.1 labels d hd z.property.2.2.2 e he z.property.1 r t).exists
  choose o ho using horient
  refine ⟨o, ho, ?_⟩
  have hc : c ∈ cornerMaximalExtension (productAtlas C S.atlas T.atlas) :=
    (Geo06.CornerManifolds.maximalExtensionAt_isMaximal
      (product_atlas C _ _ S.maximal.1 T.maximal.1)).2 ⟨a, ha, b, hb, rfl⟩
  have hzc (z : X) : z.val.val ∈ c.2.source := by
    rw [(SmoothManifolds.CornerProducts.product_chart C a b).1]
    exact ⟨z.property.2.1, z.property.2.2.1⟩
  have hi : Continuous I := by
    let j (z : X) : {q : fiberProduct f g | q ∈ e.2.source ∧ q.val ∈ c.2.source} :=
      ⟨z.val, z.property.1, hzc z⟩
    have hj : Continuous j := continuous_subtype_val.subtype_mk _
    exact (cornerChartDerivative_continuous E.inclusion he hc).comp hj
  have hl : Continuous L := by
    let j₁ (z : X) : {x : M | x ∈ a.2.source ∧ f x ∈ d.source} :=
      ⟨z.val.val.1, z.property.2.1, z.property.2.2.2⟩
    let j₂ (z : X) : {y : N | y ∈ b.2.source ∧ g y ∈ d.source} :=
      ⟨z.val.val.2, z.property.2.2.1, z.val.property ▸ z.property.2.2.2⟩
    have hj₁ : Continuous j₁ :=
      (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
    have hj₂ : Continuous j₂ :=
      (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
    have h₁ : Continuous (fun z : X => ordinaryChartDerivative a d f z.val.val.1) :=
      (ordinaryChartDerivative_continuous hf ha hd).comp hj₁
    have h₂ : Continuous (fun z : X => ordinaryChartDerivative b d g z.val.val.2) :=
      (ordinaryChartDerivative_continuous hg hb hd).comp hj₂
    have h₁' := h₁.clm_comp_const (ContinuousLinearMap.fst ℝ (Euclidean m) (Euclidean n))
    have h₂' := h₂.clm_comp_const (ContinuousLinearMap.snd ℝ (Euclidean m) (Euclidean n))
    exact (h₁'.sub h₂').clm_comp_const (C a.1 b.1).linearEquiv.symm.toContinuousLinearMap
  let bI := Pi.basisFun ℝ (Fin (m+n-p))
  let bL := Pi.basisFun ℝ (Fin p)
  have hloc (hdim : (m+n-p)+p = m+n) := kernelFirst_sign_locallyConstant bI
    ((Pi.basisFun ℝ (Fin (m+n))).reindex (finCongr hdim.symm)) bL hi hl
    (fun z => (hexact z).2.1) (fun z => (hexact z).2.2.1)
    (fun z y => let ⟨v, _, hv⟩ := (hexact z).2.2.2 y; ⟨v, hv⟩) r t o ho
  by_cases hne : Nonempty X
  · exact hloc (hexact hne.some).1
  · let : IsEmpty X := not_nonempty_iff.mp hne
    exact IsLocallyConstant.of_discrete _


section ChartOrientations

open Module Filter
open SmoothManifolds.CornerData (OrthantExtension)
open SmoothManifolds.CornerOrientationData (CornerOrientation CoordinatePositive coordinateVolume)
open SmoothManifolds.OrientationData (SignedCharts signValue transitionDeterminant)
open SmoothManifolds.OrientationResults (standardRayEquiv)
open SmoothManifolds.CornerFaceOrientations (standardRayEquiv_positive_iff real_sign_eq_signType)
open SmoothManifolds.OrientationProducts (orderedProductRay orderedProductRay_positive
  orderedProductRay_natural determinantMap_trans rayMap_trans)
open SmoothManifolds.FiniteRegularityData (chartDerivative)
open Specs.Geo06.CornerManifolds (CornerChartAt transitionDerivative)

open private standard_positive standard_transport_iff chartCoordinates chartCoordinates_change chartCoordinates_apply
  from MathGenome.Internal.SmoothManifoldCalculus.Geo06.ResolvedFaceOrientation
open private corner_derivative_change ordinary_derivative_change_target
  coordinate_derivative_comp from MathGenome.Internal.SmoothManifoldCalculus.Geo06.CornerTransverseInverseImage
open private product_projection_derivatives product_projections_smooth from MathGenome.Internal.SmoothManifoldCalculus.Geo06.CornerFiberProduct

private def determinantGrade {V : Type u} [AddCommGroup V] [Module ℝ V]
    {a b : ℕ} (h : a = b) : (⋀[ℝ]^a V) ≃ₗ[ℝ] (⋀[ℝ]^b V) := by
  subst b
  exact LinearEquiv.refl _ _

private theorem determinantGrade_apply {V : Type u} [AddCommGroup V] [Module ℝ V]
    {a b : ℕ} (h : a = b) (x : ⋀[ℝ]^a V) :
    determinantGrade h x = castExterior h x := by
  subst b
  rfl

private theorem determinantGrade_symm {V : Type u} [AddCommGroup V] [Module ℝ V]
    {a b : ℕ} (h : a = b) :
    (determinantGrade (V := V) h).symm = determinantGrade h.symm := by
  subst b
  rfl

private theorem determinantGrade_natural {V W : Type u}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    {a b : ℕ} (h : a = b) (E : V ≃ₗ[ℝ] W) :
    (determinantGrade h).trans (determinantMap b E) =
      (determinantMap a E).trans (determinantGrade h) := by
  subst b
  rfl

private theorem cornerTransition_ray {d : ℕ} {X : Type u} [TopologicalSpace X]
    {S : CornerManifold d X} (o : CornerOrientation S) {x : X}
    (a b : CornerChartAt S.atlas x) :
    ∃ E : Euclidean d ≃ₗ[ℝ] Euclidean d,
      E.toLinearMap = (transitionDerivative a.val b.val x).toLinearMap ∧
      Ray.map (determinantMap d E)
        (standardRayEquiv d (o.sign a.val a.property.1 ⟨x, a.property.2⟩)) =
      standardRayEquiv d (o.sign b.val b.property.1 ⟨x, b.property.2⟩) := by
  let h := S.maximal.1.2 a.val a.property.1 b.val b.property.1
  let tr := a.val.2.symm.trans b.val.2
  have hmem : a.val.2 x ∈ tr.source := by
    refine ⟨a.val.2.map_source a.property.2, ?_⟩
    change a.val.2.symm (a.val.2 x) ∈ b.val.2.source
    rw [a.val.2.left_inv a.property.2]
    exact b.property.2
  obtain ⟨U,hU,hxU,F,hF,hEq⟩ := h.1 ⟨a.val.2 x,hmem⟩
  let H : OrthantExtension tr.source tr (a.val.2 x) :=
    ⟨U, hU, hxU, F, hF, fun z hz hzU => hEq ⟨z,hz⟩ hzU⟩
  let E := (chartCoordinates S x a).symm.trans (chartCoordinates S x b)
  have he := chartCoordinates_change S x a b H
  refine ⟨E, he.trans ?_, (standard_transport_iff E _ _).2 ?_⟩
  · exact congrArg ContinuousLinearMap.toLinearMap
      (Geo06.CornerManifolds.orthantDerivative_eq_fderiv tr.open_source hmem hU hxU
        ((hF.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by simp)) H.agrees).symm
  · rw [he]
    exact o.compatible a.val b.val a.property.1 b.property.1 x a.property.2 b.property.2 H

private abbrev OrdinaryChartAt {d : ℕ} {P : Type w} [TopologicalSpace P]
    (R : SmoothManifold d .euclidean P) (x : P) :=
  {c : ModelChart d .euclidean P // c ∈ R.smoothStructure.val ∧ x ∈ c.source}

private theorem ordinaryTransition_ray {d : ℕ} {P : Type w} [TopologicalSpace P]
    {R : SmoothManifold d .euclidean P} (o : SignedCharts R) {x : P}
    (a b : OrdinaryChartAt R x) :
    ∃ E : Euclidean d ≃ₗ[ℝ] Euclidean d,
      E.toLinearMap = (chartDerivative a.val b.val id x).toLinearMap ∧
      Ray.map (determinantMap d E)
        (standardRayEquiv d (o.sign a.val a.property.1 ⟨x, a.property.2⟩)) =
      standardRayEquiv d (o.sign b.val b.property.1 ⟨x, b.property.2⟩) := by
  obtain ⟨K⟩ := Geo06.TangentBundleStructure.fiberCoordinates_exists R
  let A := K.equiv a.val a.property.1 x a.property.2
  let B := K.equiv b.val b.property.1 x b.property.2
  let E := A.symm.trans B
  have hab := R.smoothStructure.property.1.2 a.val a.property.1 b.val b.property.1
  obtain ⟨U,hU,hxU,F,hF,hrep⟩ :=
    SmoothManifolds.chartContDiffAt_of_compatible hab a.property.2 b.property.2
  have hf := (hF.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by simp)
  have hD : chartDerivative a.val b.val id x = fderiv ℝ F (a.val x).val :=
    SmoothManifolds.FiniteRegularity.coordinateDerivative_eq a.val (fun y => (b.val y).val) x
      a.property.2 _ ⟨F,hf.hasFDerivAt,hrep⟩
  have hj := Geo06.TangentBundleStructure.transition_jacobian_conditional R K a.val b.val
    a.property.1 b.property.1 x a.property.2 b.property.2 U F hU hxU hF hrep
  refine ⟨E, ?_, (standard_transport_iff E _ _).2 ?_⟩
  · rw [hD]
    exact LinearMap.ext (fun y => by simpa [E,A,B] using hj (A.symm y))
  · rw [real_sign_eq_signType]
    exact o.compatible K a.val b.val a.property.1 b.property.1 ⟨x,a.property.2,b.property.2⟩


variable {m n p : ℕ} {M N : Type u} {P : Type w}
  [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]
  {S : CornerManifold m M} {T : CornerManifold n N}
  {R : SmoothManifold p .euclidean P} {f : M → P} {g : N → P}
  {C : ProductCoordinateFamily m n}
  {E : EmbeddedCornerSubset ⊤ (cornerMaximalExtension (productAtlas C S.atlas T.atlas))
    (fiberProduct f g) (m+n-p)}

open Specs.Geo06.CornerFiberProductFaceTangent
  (pairedProjectionDerivativeValue differenceDerivativeValue)

private noncomputable abbrev factorInclusion :=
  @pairedProjectionDerivativeValue

private noncomputable abbrev factorDifference :=
  @differenceDerivativeValue

private theorem fiberProjectionSmooth (E : EmbeddedCornerSubset ⊤
    (cornerMaximalExtension (productAtlas C S.atlas T.atlas)) (fiberProduct f g) (m+n-p)) :
    CornerMapContDiffIn ⊤ E.manifold.atlas S.atlas (fun z => z.val.1) ∧
    CornerMapContDiffIn ⊤ E.manifold.atlas T.atlas (fun z => z.val.2) := by
  have ha := (Geo06.CornerManifolds.maximalExtensionAt_isMaximal
      (product_atlas C S.atlas T.atlas S.maximal.1 T.maximal.1)).1.1
  obtain ⟨hf,hg⟩ := product_projections_smooth S.maximal.1 T.maximal.1 C
  exact ⟨corner_comp ha E.inclusion hf, corner_comp ha E.inclusion hg⟩

private theorem factorInclusion_product (E : EmbeddedCornerSubset ⊤
    (cornerMaximalExtension (productAtlas C S.atlas T.atlas)) (fiberProduct f g) (m+n-p))
    {z : fiberProduct f g} (e : CornerChartAt E.manifold.atlas z)
    (a : CornerChartAt S.atlas z.val.1) (b : CornerChartAt T.atlas z.val.2) :
    factorInclusion z e.val a.val b.val =
      (C a.val.1 b.val.1).linearEquiv.symm.toLinearEquiv.toLinearMap.comp
        (cornerChartDerivative e.val (productChart C a.val b.val)
          (Subtype.val : fiberProduct f g → M × N) z).toLinearMap := by
  let c := productChart C a.val b.val
  have hc : c ∈ cornerMaximalExtension (productAtlas C S.atlas T.atlas) :=
    (Geo06.CornerManifolds.maximalExtensionAt_isMaximal
      (product_atlas C S.atlas T.atlas S.maximal.1 T.maximal.1)).2
      ⟨a.val,a.property.1,b.val,b.property.1,rfl⟩
  have hz : z.val ∈ c.2.source := by
    rw [(SmoothManifolds.CornerProducts.product_chart C a.val b.val).1]
    exact ⟨a.property.2,b.property.2⟩
  obtain ⟨h₁,h₂⟩ := product_projections_smooth S.maximal.1 T.maximal.1 C
  obtain ⟨h₁',h₂'⟩ := product_projection_derivatives C a.val b.val a.property.2 b.property.2
  have H₁ := coordinate_derivative_comp one_le_smooth e.val c a.val.2.source
    a.val.2.open_source (fun y => (a.val.2 y).val)
    (g := (Subtype.val : fiberProduct f g → M × N)) (f := Prod.fst)
    continuous_subtype_val continuous_fst (E.inclusion.2 _ e.property.1 _ hc)
    (h₁.2 _ hc _ a.property.1) e.property.2 hz a.property.2
  have H₂ := coordinate_derivative_comp one_le_smooth e.val c b.val.2.source
    b.val.2.open_source (fun y => (b.val.2 y).val)
    (g := (Subtype.val : fiberProduct f g → M × N)) (f := Prod.snd)
    continuous_subtype_val continuous_snd (E.inclusion.2 _ e.property.1 _ hc)
    (h₂.2 _ hc _ b.property.1) e.property.2 hz b.property.2
  change cornerChartDerivative e.val a.val _ z = (cornerChartDerivative c a.val Prod.fst z.val).comp _ at H₁
  change cornerChartDerivative e.val b.val _ z = (cornerChartDerivative c b.val Prod.snd z.val).comp _ at H₂
  rw [h₁'] at H₁
  rw [h₂'] at H₂
  apply LinearMap.ext
  intro v
  apply Prod.ext
  · exact DFunLike.congr_fun H₁ v
  · exact DFunLike.congr_fun H₂ v

private theorem factorExact
    (hf : CornerOrdinaryContDiff ⊤ S.atlas R.smoothStructure.val f)
    (hg : CornerOrdinaryContDiff ⊤ T.atlas R.smoothStructure.val g)
    (hm : StratumwiseMatching S.atlas T.atlas R.smoothStructure.val f g)
    (labels : ∀ a b, Nonempty (ProductLabels (C a b)))
    (E : EmbeddedCornerSubset ⊤
      (cornerMaximalExtension (productAtlas C S.atlas T.atlas)) (fiberProduct f g) (m+n-p))
    {z : fiberProduct f g} (e : CornerChartAt E.manifold.atlas z)
    (a : CornerChartAt S.atlas z.val.1) (b : CornerChartAt T.atlas z.val.2)
    (d : OrdinaryChartAt R (f z.val.1)) :
    (m+n-p)+p = m+n ∧ Function.Injective (factorInclusion z e.val a.val b.val) ∧
      LinearMap.range (factorInclusion z e.val a.val b.val) =
        LinearMap.ker (factorDifference z a.val b.val d.val) ∧
      Function.Surjective (factorDifference z a.val b.val d.val) := by
  obtain ⟨hdim,hinj,hker,hL⟩ := coordinateKernelExact_conditional S T f g hf hg hm C E z
    a.val b.val a.property.1 a.property.2 b.property.1 b.property.2
    (labels a.val.1 b.val.1).some d.val d.property.1 d.property.2 e.val e.property.1 e.property.2
  let B := (C a.val.1 b.val.1).linearEquiv.toLinearEquiv
  let L := factorDifference z a.val b.val d.val
  change LinearMap.range _ = LinearMap.ker (L.comp B.symm.toLinearMap) at hker
  change ∀ y, _ at hL
  rw [factorInclusion_product E e a b]
  refine ⟨hdim,B.symm.injective.comp hinj,?_,?_⟩
  · rw [LinearMap.range_comp,hker]
    ext v
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact hw
    · intro hv
      exact ⟨B v, by simpa [LinearMap.mem_ker] using hv, B.symm_apply_apply v⟩
  · intro y
    obtain ⟨v,_,hv⟩ := hL y
    exact ⟨B.symm v,hv⟩


private theorem corner_derivative_square {a b : ℕ} {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] {A : Set (CornerChart a X)}
    {B : Set (CornerChart b Y)} (hA : IsCornerAtlas ⊤ A) (hB : IsCornerAtlas ⊤ B)
    {f : X → Y} (hf : CornerMapContDiffIn ⊤ A B f) {x : X}
    (e e' : CornerChartAt A x) (c c' : CornerChartAt B (f x)) :
    (cornerChartDerivative e'.val c'.val f x).comp (transitionDerivative e.val e'.val x) =
      (transitionDerivative c.val c'.val (f x)).comp (cornerChartDerivative e.val c.val f x) := by
  have h₁ := corner_derivative_change one_le_smooth hA hB hf e e' c' c'
  have h₂ := corner_derivative_change one_le_smooth hA hB hf e e c' c
  rw [Geo06.CornerManifolds.transitionDerivative_id _ _ c'.property.2,
    ContinuousLinearMap.id_comp] at h₁
  rw [Geo06.CornerManifolds.transitionDerivative_id _ _ e.property.2,
    ContinuousLinearMap.comp_id] at h₂
  exact h₁.symm.trans h₂

private theorem ordinary_derivative_square {a : ℕ} {X : Type u} [TopologicalSpace X]
    {A : Set (CornerChart a X)} (hA : IsCornerAtlas ⊤ A)
    {f : X → P} (hf : CornerOrdinaryContDiff ⊤ A R.smoothStructure.val f) {x : X}
    (e e' : CornerChartAt A x) (d d' : OrdinaryChartAt R (f x)) :
    (ordinaryChartDerivative e'.val d'.val f x).comp (transitionDerivative e.val e'.val x) =
      (chartDerivative d.val d'.val id (f x)).comp (ordinaryChartDerivative e.val d.val f x) := by
  have h₁ := ordinary_derivative_comp one_le_smooth e.val e'.val d'.val
    (g := id) (f := f) continuous_id hf.1 (hA.2 _ e.property.1 _ e'.property.1).1
    (hf.2 _ e'.property.1 _ d'.property.1) e.property.2 e'.property.2 d'.property.2
  change ordinaryChartDerivative e.val d'.val f x = _ at h₁
  exact h₁.symm.trans (ordinary_derivative_change_target one_le_smooth hf
    R.smoothStructure.property.1 e.property.1 e.property.2 d.property.1 d'.property.1
    d.property.2 d'.property.2)

private noncomputable def orderedFactorRay (h : m+n = q+p) (a b : Bool) :
    Ray ℝ (⋀[ℝ]^(q+p) (Euclidean m × Euclidean n)) :=
  Ray.map (determinantGrade h) (orderedProductRay
    (show finrank ℝ (Euclidean m) = m by simp [Euclidean])
    (show finrank ℝ (Euclidean n) = n by simp [Euclidean])
    (standardRayEquiv m a) (standardRayEquiv n b))

private theorem orderedFactorRay_natural {q : ℕ} (h : m+n = q+p)
    (A : Euclidean m ≃ₗ[ℝ] Euclidean m) (B : Euclidean n ≃ₗ[ℝ] Euclidean n)
    {a a' b b' : Bool}
    (ha : Ray.map (determinantMap m A) (standardRayEquiv m a) = standardRayEquiv m a')
    (hb : Ray.map (determinantMap n B) (standardRayEquiv n b) = standardRayEquiv n b') :
    Ray.map (determinantMap (q+p) (A.prodCongr B)) (orderedFactorRay h a b) =
      orderedFactorRay h a' b' := by
  have hm : finrank ℝ (Euclidean m) = m := by simp [Euclidean]
  have hn : finrank ℝ (Euclidean n) = n := by simp [Euclidean]
  unfold orderedFactorRay
  rw [← rayMap_trans, determinantGrade_natural, rayMap_trans,
    orderedProductRay_natural hm hn hm hn, ha, hb]

private theorem orderedFactorRay_positive_iff {q : ℕ} (h : m+n = q+p)
    (a b : Bool) (ξ : ⋀[ℝ]^(q+p) (Euclidean m × Euclidean n)) :
    IsPositive (orderedFactorRay h a b) ξ ↔
      ∃ t : ℝ, 0 < t ∧ castExterior h.symm ξ = t • orderedWedge m n _ _
        (signValue a • coordinateVolume m) (signValue b • coordinateVolume n) := by
  have hm : finrank ℝ (Euclidean m) = m := by simp [Euclidean]
  have hn : finrank ℝ (Euclidean n) = n := by simp [Euclidean]
  let r := orderedProductRay hm hn (standardRayEquiv m a) (standardRayEquiv n b)
  have hr := orderedProductRay_positive hm hn _ _ (standard_positive (n := m) a)
    (standard_positive (n := n) b)
  have heq := positive_map_iff (determinantGrade h) r ((determinantGrade h).symm ξ)
  rw [LinearEquiv.apply_symm_apply] at heq
  change IsPositive (orderedFactorRay h a b) ξ ↔ IsPositive (orderedProductRay hm hn _ _) _ at heq
  rw [← hr.2, SmoothManifolds.OrientationResults.positive_iff_pos_smul] at heq
  rw [determinantGrade_symm, determinantGrade_apply] at heq
  exact heq

private def cornerSign {a : ℕ} {X : Type u} [TopologicalSpace X]
    {S : CornerManifold a X} (o : CornerOrientation S) {x : X}
    (c : CornerChartAt S.atlas x) := o.sign c.val c.property.1 ⟨x,c.property.2⟩

private theorem sheetOrientationSign_of_local {a b : ℕ} {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y]
    {S : CornerManifold a X} {T : CornerManifold b Y}
    (oS : CornerOrientation S) (oT : CornerOrientation T) {h : X → Y} {ε : ℝ}
    (hs : CornerMapContDiffIn ⊤ S.atlas T.atlas h)
    (hlocal : ∀ x, ∃ (c : CornerChartAt S.atlas x) (d : CornerChartAt T.atlas (h x))
      (hdim : a = b), ∀ ξ : ⋀[ℝ]^a (Euclidean a),
        CoordinatePositive (cornerSign oS c) ξ ↔
          CoordinatePositive (cornerSign oT d)
            (castExterior hdim (exteriorPower.map a (cornerChartDerivative c.val d.val h x).toLinearMap
              (ε • ξ)))) :
    HasSheetOrientationSign oS oT h ε := by
  intro x c hc hxc d hd hxd
  obtain ⟨c₀, d₀, hdim, h₀⟩ := hlocal x
  subst b
  let C : CornerChartAt S.atlas x := ⟨c, hc, hxc⟩
  let D : CornerChartAt T.atlas (h x) := ⟨d, hd, hxd⟩
  obtain ⟨A, hA, hAr⟩ := cornerTransition_ray oS C c₀
  obtain ⟨B, hB, hBr⟩ := cornerTransition_ray oT D d₀
  change Ray.map (determinantMap a A) (standardRayEquiv a (cornerSign oS C)) =
    standardRayEquiv a (cornerSign oS c₀) at hAr
  change Ray.map (determinantMap a B) (standardRayEquiv a (cornerSign oT D)) =
    standardRayEquiv a (cornerSign oT d₀) at hBr
  have hcomm :
      (cornerChartDerivative c₀.val d₀.val h x).toLinearMap.comp A.toLinearMap =
        B.toLinearMap.comp (cornerChartDerivative c d h x).toLinearMap := by
    rw [hA, hB]
    exact congrArg ContinuousLinearMap.toLinearMap
      (corner_derivative_square S.maximal.1 T.maximal.1 hs C c₀ D d₀)
  refine ⟨rfl, fun ξ => ?_⟩
  change CoordinatePositive (cornerSign oS C) ξ ↔
    CoordinatePositive (cornerSign oT D)
      (exteriorPower.map a (cornerChartDerivative c d h x).toLinearMap (ε • ξ))
  have hsource := positive_map_iff (determinantMap a A)
    (standardRayEquiv a (cornerSign oS C)) ξ
  rw [hAr, standardRayEquiv_positive_iff, standardRayEquiv_positive_iff] at hsource
  have htarget := positive_map_iff (determinantMap a B)
    (standardRayEquiv a (cornerSign oT D))
    (exteriorPower.map a (cornerChartDerivative c d h x).toLinearMap (ε • ξ))
  rw [hBr, standardRayEquiv_positive_iff, standardRayEquiv_positive_iff] at htarget
  have hmap : exteriorPower.map a (cornerChartDerivative c₀.val d₀.val h x).toLinearMap
      (ε • determinantMap a A ξ) =
      determinantMap a B (exteriorPower.map a (cornerChartDerivative c d h x).toLinearMap (ε • ξ)) := by
    change exteriorPower.map a (cornerChartDerivative c₀.val d₀.val h x).toLinearMap
        (ε • exteriorPower.map a A.toLinearMap ξ) =
      exteriorPower.map a B.toLinearMap
        (exteriorPower.map a (cornerChartDerivative c d h x).toLinearMap (ε • ξ))
    rw [← map_smul, ← LinearMap.comp_apply, ← exteriorPower.map_comp, hcomm,
      exteriorPower.map_comp, LinearMap.comp_apply]
  have hlocal' := h₀ (determinantMap a A ξ)
  change CoordinatePositive (cornerSign oS c₀) (determinantMap a A ξ) ↔
    CoordinatePositive (cornerSign oT d₀)
      (exteriorPower.map a (cornerChartDerivative c₀.val d₀.val h x).toLinearMap
        (ε • determinantMap a A ξ)) at hlocal'
  rw [hmap] at hlocal'
  exact hsource.symm.trans (hlocal'.trans htarget)


private def ordinarySign {x : P} (o : SignedCharts R) (c : OrdinaryChartAt R x) :=
  o.sign c.val c.property.1 ⟨x,c.property.2⟩

private theorem factorKernelRay_transport
    (hf : CornerOrdinaryContDiff ⊤ S.atlas R.smoothStructure.val f)
    (hg : CornerOrdinaryContDiff ⊤ T.atlas R.smoothStructure.val g)
    (E : EmbeddedCornerSubset ⊤
      (cornerMaximalExtension (productAtlas C S.atlas T.atlas)) (fiberProduct f g) (m+n-p))
    (oS : CornerOrientation S) (oT : CornerOrientation T) (oR : SignedCharts R)
    (hn : m+n = (m+n-p)+p) {z : fiberProduct f g}
    (e e' : CornerChartAt E.manifold.atlas z)
    (a a' : CornerChartAt S.atlas z.val.1) (b b' : CornerChartAt T.atlas z.val.2)
    (d d' : OrdinaryChartAt R (f z.val.1))
    {r : Ray ℝ (⋀[ℝ]^(m+n-p) (Euclidean (m+n-p)))}
    (hr : IsKernelFirstRay (factorInclusion z e.val a.val b.val) (factorDifference z a.val b.val d.val)
      (orderedFactorRay hn (cornerSign oS a) (cornerSign oT b))
      (standardRayEquiv p (ordinarySign oR d)) r) :
    ∃ F : Euclidean (m+n-p) ≃ₗ[ℝ] Euclidean (m+n-p),
      F.toLinearMap = (transitionDerivative e.val e'.val z).toLinearMap ∧
      IsKernelFirstRay (factorInclusion z e'.val a'.val b'.val) (factorDifference z a'.val b'.val d'.val)
        (orderedFactorRay hn (cornerSign oS a') (cornerSign oT b'))
        (standardRayEquiv p (ordinarySign oR d'))
        (Ray.map (determinantMap (m+n-p) F) r) := by
  let Q := smoothCornerStructure E.manifold
  let F := (chartCoordinates Q z e).symm.trans (chartCoordinates Q z e')
  obtain ⟨A,hA,hAr⟩ := cornerTransition_ray oS a a'
  obtain ⟨B,hB,hBr⟩ := cornerTransition_ray oT b b'
  obtain ⟨D,hD,hDr⟩ := ordinaryTransition_ray oR d d'
  have hF : F.toLinearMap = (transitionDerivative e.val e'.val z).toLinearMap := by
    apply LinearMap.ext
    intro v
    let w := (chartCoordinates Q z e).symm v
    change chartCoordinates Q z e' w = transitionDerivative e.val e'.val z v
    have eVal := chartCoordinates_apply Q z e w
    have e'Val := chartCoordinates_apply Q z e' w
    change chartCoordinates Q z e w = w.val e at eVal
    change chartCoordinates Q z e' w = w.val e' at e'Val
    rw [e'Val, ← w.property e e', ← eVal, (chartCoordinates Q z e).apply_symm_apply]
  obtain ⟨hp,hq⟩ := fiberProjectionSmooth E
  have hI : (factorInclusion z e'.val a'.val b'.val).comp F.toLinearMap =
      (A.prodCongr B).toLinearMap.comp (factorInclusion z e.val a.val b.val) := by
    have h₁ := corner_derivative_square E.manifold.maximal.1 S.maximal.1 hp e e' a a'
    have h₂ := corner_derivative_square E.manifold.maximal.1 T.maximal.1 hq e e' b b'
    apply LinearMap.ext
    intro v
    apply Prod.ext
    · change cornerChartDerivative e'.val a'.val _ z (F v) =
        A (cornerChartDerivative e.val a.val _ z v)
      rw [show F v = transitionDerivative e.val e'.val z v from DFunLike.congr_fun hF v,
        show ∀ w, A w = transitionDerivative a.val a'.val z.val.1 w from DFunLike.congr_fun hA]
      exact DFunLike.congr_fun h₁ v
    · change cornerChartDerivative e'.val b'.val _ z (F v) =
        B (cornerChartDerivative e.val b.val _ z v)
      rw [show F v = transitionDerivative e.val e'.val z v from DFunLike.congr_fun hF v,
        show ∀ w, B w = transitionDerivative b.val b'.val z.val.2 w from DFunLike.congr_fun hB]
      exact DFunLike.congr_fun h₂ v
  have hL : (factorDifference z a'.val b'.val d'.val).comp (A.prodCongr B).toLinearMap =
      D.toLinearMap.comp (factorDifference z a.val b.val d.val) := by
    have h₁ := ordinary_derivative_square S.maximal.1 hf a a' d d'
    let dd : OrdinaryChartAt R (g z.val.2) := ⟨d.val,d.property.1,z.property ▸ d.property.2⟩
    let dd' : OrdinaryChartAt R (g z.val.2) := ⟨d'.val,d'.property.1,z.property ▸ d'.property.2⟩
    have h₂ := ordinary_derivative_square T.maximal.1 hg b b' dd dd'
    change (ordinaryChartDerivative b'.val d'.val g z.val.2).comp
      (transitionDerivative b.val b'.val z.val.2) =
      (chartDerivative d.val d'.val id (g z.val.2)).comp (ordinaryChartDerivative b.val d.val g z.val.2) at h₂
    rw [← z.property] at h₂
    apply LinearMap.ext
    rintro ⟨v,w⟩
    change ordinaryChartDerivative a'.val d'.val f z.val.1 (A v) -
      ordinaryChartDerivative b'.val d'.val g z.val.2 (B w) = D (_ - _)
    rw [map_sub,
      show A v = transitionDerivative a.val a'.val z.val.1 v from DFunLike.congr_fun hA v,
      show B w = transitionDerivative b.val b'.val z.val.2 w from DFunLike.congr_fun hB w,
      show ∀ y, D y = chartDerivative d.val d'.val id (f z.val.1) y from DFunLike.congr_fun hD,
      (show _ = _ from DFunLike.congr_fun h₁ v :
        ordinaryChartDerivative a'.val d'.val f z.val.1 (transitionDerivative a.val a'.val z.val.1 v) = _),
      (show _ = _ from DFunLike.congr_fun h₂ w :
        ordinaryChartDerivative b'.val d'.val g z.val.2 (transitionDerivative b.val b'.val z.val.2 w) = _),
      show ∀ y, D y = chartDerivative d.val d'.val id (f z.val.1) y from DFunLike.congr_fun hD]
    rfl
  refine ⟨F,hF,?_⟩
  have ht := kernelFirstRay_changeCoordinates F (A.prodCongr B) D hI hL hr
  change Ray.map (determinantMap m A) (standardRayEquiv m (cornerSign oS a)) =
    standardRayEquiv m (cornerSign oS a') at hAr
  change Ray.map (determinantMap n B) (standardRayEquiv n (cornerSign oT b)) =
    standardRayEquiv n (cornerSign oT b') at hBr
  change Ray.map (determinantMap p D) (standardRayEquiv p (ordinarySign oR d)) =
    standardRayEquiv p (ordinarySign oR d') at hDr
  rw [orderedFactorRay_natural hn A B hAr hBr, hDr] at ht
  exact ht


private theorem ambient_to_factor_ray
    (E : EmbeddedCornerSubset ⊤
      (cornerMaximalExtension (productAtlas C S.atlas T.atlas)) (fiberProduct f g) (m+n-p))
    {z : fiberProduct f g} (e : CornerChartAt E.manifold.atlas z)
    (a : CornerChartAt S.atlas z.val.1) (b : CornerChartAt T.atlas z.val.2)
    (d : ModelChart p .euclidean P)
    (r : Ray ℝ (⋀[ℝ]^((m+n-p)+p) (Euclidean m × Euclidean n)))
    (t : Ray ℝ (⋀[ℝ]^p (Euclidean p)))
    (o : Ray ℝ (⋀[ℝ]^(m+n-p) (Euclidean (m+n-p))))
    (ho : IsKernelFirstRay
      (cornerChartDerivative e.val (productChart C a.val b.val)
        (Subtype.val : fiberProduct f g → M × N) z).toLinearMap
      (coordinateDifference C a.val b.val d f g z.val).toLinearMap
      (Ray.map (determinantMap ((m+n-p)+p) (C a.val.1 b.val.1).linearEquiv.toLinearEquiv) r) t o) :
    IsKernelFirstRay (factorInclusion z e.val a.val b.val) (factorDifference z a.val b.val d) r t o := by
  let B := (C a.val.1 b.val.1).linearEquiv.toLinearEquiv
  have hI : (factorInclusion z e.val a.val b.val).comp (LinearMap.id : Euclidean (m+n-p) →ₗ[ℝ] _) =
      B.symm.toLinearMap.comp (cornerChartDerivative e.val (productChart C a.val b.val)
        (Subtype.val : fiberProduct f g → M × N) z).toLinearMap := by
    rw [LinearMap.comp_id, factorInclusion_product E e a b]
    rfl
  have hL : (factorDifference z a.val b.val d).comp B.symm.toLinearMap =
      (LinearMap.id : Euclidean p →ₗ[ℝ] _).comp
        (coordinateDifference C a.val b.val d f g z.val).toLinearMap := by
    rw [LinearMap.id_comp]
    rfl
  have H := kernelFirstRay_changeCoordinates (LinearEquiv.refl ℝ _) B.symm
    (LinearEquiv.refl ℝ _) hI hL ho
  rw [SmoothManifolds.OrientationProducts.determinantMap_symm, ← Ray.map_symm,
    Equiv.symm_apply_apply] at H
  have hRefl {n : ℕ} : determinantMap n (LinearEquiv.refl ℝ (Euclidean n)) =
      LinearEquiv.refl ℝ _ := by
    apply LinearEquiv.toLinearMap_injective
    exact exteriorPower.map_id
  simpa only [hRefl, Ray.map_refl, Equiv.refl_apply] using H

private theorem locallyConstant_bool_of_positive {d : ℕ} {X : Type u} [TopologicalSpace X]
    {r : X → Ray ℝ (⋀[ℝ]^d (Euclidean d))}
    (h : IsLocallyConstant (fun x => IsPositive (r x) (coordinateVolume d))) :
    IsLocallyConstant (fun x => (standardRayEquiv d).symm (r x)) := by
  have test (b : Bool) : IsPositive (standardRayEquiv d b) (coordinateVolume d) ↔ b = true := by
    rw [standardRayEquiv_positive_iff]
    cases b with
    | true =>
      exact iff_of_true ⟨1, one_pos, by simp [signValue]⟩ rfl
    | false =>
      refine iff_of_false (fun ⟨s,hs,he⟩ => ?_) Bool.false_ne_true
      have he' : (1 : ℝ) • coordinateVolume d = (-s) • coordinateVolume d := by
        simpa only [signValue, Bool.false_eq_true, ite_false, smul_smul, mul_neg, mul_one, one_smul] using he
      have := smul_left_injective ℝ (SmoothManifolds.CornerFaceOrientations.coordinateVolume_ne_zero d) he'
      linarith
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  filter_upwards [h.eventually_eq x] with y hy
  have hx : r x = standardRayEquiv d ((standardRayEquiv d).symm (r x)) :=
    ((standardRayEquiv d).apply_symm_apply (r x)).symm
  have hy' : r y = standardRayEquiv d ((standardRayEquiv d).symm (r y)) :=
    ((standardRayEquiv d).apply_symm_apply (r y)).symm
  have eqTrue :
      ((standardRayEquiv d).symm (r y) = true) ↔ ((standardRayEquiv d).symm (r x) = true) :=
    (test _).symm.trans ((Iff.of_eq (by rw [← hy', ← hx]; exact hy)).trans (test _))
  cases h₁ : (standardRayEquiv d).symm (r x) <;>
    cases h₂ : (standardRayEquiv d).symm (r y) <;> simp only [h₁,h₂,Bool.false_eq_true] at eqTrue ⊢ <;> tauto

private theorem factorKernelRay_exists
    (hf : CornerOrdinaryContDiff ⊤ S.atlas R.smoothStructure.val f)
    (hg : CornerOrdinaryContDiff ⊤ T.atlas R.smoothStructure.val g)
    (hm : StratumwiseMatching S.atlas T.atlas R.smoothStructure.val f g)
    (labels : ∀ a b, Nonempty (ProductLabels (C a b)))
    (E : EmbeddedCornerSubset ⊤
      (cornerMaximalExtension (productAtlas C S.atlas T.atlas)) (fiberProduct f g) (m+n-p))
    (oS : CornerOrientation S) (oT : CornerOrientation T) (oR : SignedCharts R)
    (hn : m+n = (m+n-p)+p) {z : fiberProduct f g} (e : CornerChartAt E.manifold.atlas z)
    (a : CornerChartAt S.atlas z.val.1) (b : CornerChartAt T.atlas z.val.2)
    (d : OrdinaryChartAt R (f z.val.1)) :
    ∃! r, IsKernelFirstRay (factorInclusion z e.val a.val b.val) (factorDifference z a.val b.val d.val)
      (orderedFactorRay hn (cornerSign oS a) (cornerSign oT b))
      (standardRayEquiv p (ordinarySign oR d)) r := by
  obtain ⟨_,hI,hker,hL⟩ := factorExact hf hg hm labels E e a b d
  exact kernelFirstOrientation_conditional (by simp [Euclidean]) (by simp [Euclidean]) _ _ hI hker hL _ _

private theorem fiberRay_local
    (hf : CornerOrdinaryContDiff ⊤ S.atlas R.smoothStructure.val f)
    (hg : CornerOrdinaryContDiff ⊤ T.atlas R.smoothStructure.val g)
    (hm : StratumwiseMatching S.atlas T.atlas R.smoothStructure.val f g)
    (labels : ∀ a b, Nonempty (ProductLabels (C a b)))
    (E : EmbeddedCornerSubset ⊤
      (cornerMaximalExtension (productAtlas C S.atlas T.atlas)) (fiberProduct f g) (m+n-p))
    (oS : CornerOrientation S) (oT : CornerOrientation T) (oR : SignedCharts R)
    (hn : m+n = (m+n-p)+p)
    (r : ∀ z : fiberProduct f g, CornerChartAt E.manifold.atlas z →
      Ray ℝ (⋀[ℝ]^(m+n-p) (Euclidean (m+n-p))))
    (hr : ∀ (z : fiberProduct f g) (e : CornerChartAt E.manifold.atlas z)
      (a : CornerChartAt S.atlas z.val.1) (b : CornerChartAt T.atlas z.val.2)
      (d : OrdinaryChartAt R (f z.val.1)),
      IsKernelFirstRay (factorInclusion z e.val a.val b.val) (factorDifference z a.val b.val d.val)
        (orderedFactorRay hn (cornerSign oS a) (cornerSign oT b))
        (standardRayEquiv p (ordinarySign oR d)) (r z e))
    (e : CornerChart (m+n-p) (fiberProduct f g)) (he : e ∈ E.manifold.atlas) :
    IsLocallyConstant (fun z : e.2.source =>
      IsPositive (r z.val ⟨e,he,z.property⟩) (coordinateVolume (m+n-p))) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro z
  obtain ⟨a,ha,haz⟩ := S.maximal.1.1 z.val.val.1
  obtain ⟨b,hb,hbz⟩ := T.maximal.1.1 z.val.val.2
  obtain ⟨d,hd,hdz⟩ := R.smoothStructure.property.1.1 (f z.val.val.1)
  let X := {w : fiberProduct f g | w ∈ e.2.source ∧ w.val.1 ∈ a.2.source ∧
    w.val.2 ∈ b.2.source ∧ f w.val.1 ∈ d.source}
  have hX : IsOpen (X : Set (fiberProduct f g)) :=
    e.2.open_source.inter ((a.2.open_source.preimage (continuous_fst.comp continuous_subtype_val)).inter
      ((b.2.open_source.preimage (continuous_snd.comp continuous_subtype_val)).inter
        (d.open_source.preimage (hf.1.comp (continuous_fst.comp continuous_subtype_val)))))
  let z' : X := ⟨z.val,z.property,haz,hbz,hdz⟩
  let j (w : X) : e.2.source := ⟨w.val,w.property.1⟩
  have hj : map j (𝓝 z') = 𝓝 z := by
    have hs : IsOpen {w : e.2.source | w.val ∈ X} := hX.preimage continuous_subtype_val
    let J : X ≃ₜ {w : e.2.source | w.val ∈ X} :=
      { toFun := fun w => ⟨j w,w.property⟩
        invFun := fun w => ⟨w.val.val,w.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
        continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
    change map (Subtype.val ∘ J) (𝓝 z') = _
    rw [← map_map, J.map_nhds_eq, hs.isOpenEmbedding_subtypeVal.map_nhds_eq]
    rfl
  rw [← hj]
  change ∀ᶠ w : X in 𝓝 z', _ 
  let ja (w : X) : a.2.source := ⟨w.val.val.1,w.property.2.1⟩
  let jb (w : X) : b.2.source := ⟨w.val.val.2,w.property.2.2.1⟩
  let jd (w : X) : d.source := ⟨f w.val.val.1,w.property.2.2.2⟩
  have hja : Continuous ja :=
    (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
  have hjb : Continuous jb :=
    (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
  have hjd : Continuous jd :=
    (hf.1.comp (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val))).subtype_mk _
  have hsa := ((oS.locallyConstant a ha).comp_continuous hja).eventually_eq z'
  have hsb := ((oT.locallyConstant b hb).comp_continuous hjb).eventually_eq z'
  have hsd := ((oR.locallyConstant d hd).comp_continuous hjd).eventually_eq z'
  let r₀ := orderedFactorRay hn (oS.sign a ha (ja z')) (oT.sign b hb (jb z'))
  let t₀ := standardRayEquiv p (oR.sign d hd (jd z'))
  obtain ⟨k,hk,hloc⟩ := coordinateKernelOrientationLocallyConstant_conditional S T f g hf hg hm C E a b
    ha hb (labels a.1 b.1).some d hd e he
    (Ray.map (determinantMap ((m+n-p)+p) (C a.1 b.1).linearEquiv.toLinearEquiv) r₀) t₀
  have hchar (w : X) (sa : oS.sign a ha (ja w) = oS.sign a ha (ja z'))
      (sb : oT.sign b hb (jb w) = oT.sign b hb (jb z'))
      (sd : oR.sign d hd (jd w) = oR.sign d hd (jd z')) :
      k w = r w.val ⟨e,he,w.property.1⟩ := by
    let a' : CornerChartAt S.atlas w.val.val.1 := ⟨a,ha,w.property.2.1⟩
    let b' : CornerChartAt T.atlas w.val.val.2 := ⟨b,hb,w.property.2.2.1⟩
    let d' : OrdinaryChartAt R (f w.val.val.1) := ⟨d,hd,w.property.2.2.2⟩
    let e' : CornerChartAt E.manifold.atlas w.val := ⟨e,he,w.property.1⟩
    have hh := ambient_to_factor_ray E e' a' b' d r₀ t₀ (k w) (hk w)
    change IsKernelFirstRay _ _ (orderedFactorRay hn (oS.sign a ha (ja z')) (oT.sign b hb (jb z')))
      (standardRayEquiv p (oR.sign d hd (jd z'))) (k w) at hh
    rw [← sa, ← sb, ← sd] at hh
    exact (factorKernelRay_exists hf hg hm labels E oS oT oR hn e' a' b' d').unique hh
      (hr _ e' a' b' d')
  have hnow := hchar z' rfl rfl rfl
  filter_upwards [hsa,hsb,hsd,hloc.eventually_eq z'] with w wa wb wd hw
  change IsPositive (k w) (coordinateVolume (m+n-p)) =
    IsPositive (k z') (coordinateVolume (m+n-p)) at hw
  rw [hchar w wa wb wd,hnow] at hw
  exact hw



set_option maxHeartbeats 650000 in
theorem kernelFirstChartOrientation_conditional : kernelFirstChartOrientationType.{u,w} := by
  intro m n p M N P _ _ _ S T R oS oT oR f g hf hg hm C labels E
  classical
  let Q := smoothCornerStructure E.manifold
  by_cases hne : Nonempty (fiberProduct f g)
  · have hn : m+n = (m+n-p)+p := by
      let z := hne.some
      obtain ⟨a,ha,haz⟩ := S.maximal.1.1 z.val.1
      obtain ⟨b,hb,hbz⟩ := T.maximal.1.1 z.val.2
      obtain ⟨d,hd,hdz⟩ := R.smoothStructure.property.1.1 (f z.val.1)
      obtain ⟨e,he,hez⟩ := E.manifold.maximal.1.1 z
      exact (factorExact hf hg hm labels E ⟨e,he,hez⟩ ⟨a,ha,haz⟩ ⟨b,hb,hbz⟩ ⟨d,hd,hdz⟩).1.symm
    have hpoint (z : fiberProduct f g) (e : CornerChartAt E.manifold.atlas z) :
        ∃ r, ∀ (a : CornerChartAt S.atlas z.val.1) (b : CornerChartAt T.atlas z.val.2)
          (d : OrdinaryChartAt R (f z.val.1)),
          IsKernelFirstRay (factorInclusion z e.val a.val b.val) (factorDifference z a.val b.val d.val)
            (orderedFactorRay hn (cornerSign oS a) (cornerSign oT b))
            (standardRayEquiv p (ordinarySign oR d)) r := by
      obtain ⟨a,ha,haz⟩ := S.maximal.1.1 z.val.1
      obtain ⟨b,hb,hbz⟩ := T.maximal.1.1 z.val.2
      obtain ⟨d,hd,hdz⟩ := R.smoothStructure.property.1.1 (f z.val.1)
      obtain ⟨r,hr,_⟩ := factorKernelRay_exists hf hg hm labels E oS oT oR hn e
        ⟨a,ha,haz⟩ ⟨b,hb,hbz⟩ ⟨d,hd,hdz⟩
      refine ⟨r,fun a' b' d' => ?_⟩
      obtain ⟨F,hF,hres⟩ := factorKernelRay_transport hf hg E oS oT oR hn e e
        ⟨a,ha,haz⟩ a' ⟨b,hb,hbz⟩ b' ⟨d,hd,hdz⟩ d' hr
      have hid : F = LinearEquiv.refl ℝ _ := by
        apply LinearEquiv.toLinearMap_injective
        rw [hF, Geo06.CornerManifolds.transitionDerivative_id _ _ e.property.2]
        rfl
      have hMap : determinantMap (m+n-p) F = LinearEquiv.refl ℝ _ := by
        rw [hid]
        apply LinearEquiv.toLinearMap_injective
        exact exteriorPower.map_id
      simpa only [hMap, Ray.map_refl, Equiv.refl_apply] using hres
    choose r hr using hpoint
    let sign (e : CornerChart (m+n-p) (fiberProduct f g)) (he : e ∈ Q.atlas) (z : e.2.source) :=
      (standardRayEquiv (m+n-p)).symm (r z.val ⟨e,he,z.property⟩)
    have sign_spec (z : fiberProduct f g) (e : CornerChartAt Q.atlas z) :
        standardRayEquiv (m+n-p) (sign e.val e.property.1 ⟨z,e.property.2⟩) = r z e :=
      (standardRayEquiv _).apply_symm_apply _
    have localSign (e) (he : e ∈ Q.atlas) : IsLocallyConstant (sign e he) :=
      locallyConstant_bool_of_positive (fiberRay_local hf hg hm labels E oS oT oR hn r hr e he)
    let oQ : CornerOrientation Q :=
      { sign := sign
        locallyConstant := localSign
        compatible := by
          intro e e' he he' z hz hz' H
          let e₀ : CornerChartAt Q.atlas z := ⟨e,he,hz⟩
          let e₁ : CornerChartAt Q.atlas z := ⟨e',he',hz'⟩
          obtain ⟨a,ha,haz⟩ := S.maximal.1.1 z.val.1
          obtain ⟨b,hb,hbz⟩ := T.maximal.1.1 z.val.2
          obtain ⟨d,hd,hdz⟩ := R.smoothStructure.property.1.1 (f z.val.1)
          let aa : CornerChartAt S.atlas z.val.1 := ⟨a,ha,haz⟩
          let bb : CornerChartAt T.atlas z.val.2 := ⟨b,hb,hbz⟩
          let dd : OrdinaryChartAt R (f z.val.1) := ⟨d,hd,hdz⟩
          obtain ⟨F,hF,hres⟩ := factorKernelRay_transport hf hg E oS oT oR hn e₀ e₁
            aa aa bb bb dd dd (hr z e₀ aa bb dd)
          have heq := (factorKernelRay_exists hf hg hm labels E oS oT oR hn e₁ aa bb dd).unique
            hres (hr z e₁ aa bb dd)
          have hsign := (standard_transport_iff F (sign e he ⟨z,hz⟩)
            (sign e' he' ⟨z,hz'⟩)).1 (by
              change Ray.map (determinantMap _ F)
                (standardRayEquiv _ (sign e₀.val e₀.property.1 ⟨z,e₀.property.2⟩)) =
                standardRayEquiv _ (sign e₁.val e₁.property.1 ⟨z,e₁.property.2⟩)
              exact (congrArg (Ray.map (determinantMap _ F)) (sign_spec z e₀)).trans
                (heq.trans (sign_spec z e₁).symm))
          have heF := chartCoordinates_change Q z e₀ e₁ H
          have eF : F.toLinearMap = (fderiv ℝ H.map (e.2 z).val).toLinearMap := by
            have heqF : (chartCoordinates Q z e₀).symm.trans (chartCoordinates Q z e₁) = F := by
              apply LinearEquiv.toLinearMap_injective
              rw [hF]
              apply LinearMap.ext
              intro v
              let w := (chartCoordinates Q z e₀).symm v
              change chartCoordinates Q z e₁ w = _
              rw [chartCoordinates_apply, ← w.property e₀ e₁, ← chartCoordinates_apply Q z e₀,
                (chartCoordinates Q z e₀).apply_symm_apply]
              rfl
            simpa only [heqF] using heF
          rw [eF] at hsign
          exact hsign }
    refine ⟨oQ,?_⟩
    intro z e he hze a ha hza b hb hzb d hd hzd
    let ee : CornerChartAt Q.atlas z := ⟨e,he,hze⟩
    let aa : CornerChartAt S.atlas z.val.1 := ⟨a,ha,hza⟩
    let bb : CornerChartAt T.atlas z.val.2 := ⟨b,hb,hzb⟩
    let dd : OrdinaryChartAt R (f z.val.1) := ⟨d,hd,hzd⟩
    refine ⟨hn.symm,?_⟩
    dsimp only
    intro s hs ξ
    have h := hr z ee aa bb dd s hs ξ
      (signValue (ordinarySign oR dd) • coordinateVolume p) (standard_positive _)
    rw [orderedFactorRay_positive_iff] at h
    have hPos : CoordinatePositive (oQ.sign e he ⟨z,hze⟩) ξ ↔ IsPositive (r z ee) ξ := by
      rw [← sign_spec z ee, standardRayEquiv_positive_iff]
    exact hPos.trans h
  · let oQ : CornerOrientation Q :=
      { sign := fun _ _ _ => true
        locallyConstant := fun _ _ => IsLocallyConstant.const _
        compatible := fun _ _ _ _ z => (hne ⟨z⟩).elim }
    exact ⟨oQ, fun z => (hne ⟨z⟩).elim⟩


end ChartOrientations



section FaceDeterminants

open Module
open SmoothManifolds.ModelData (Euclidean)
open SmoothManifolds.OrientationData (IsPositive signValue)
open SmoothManifolds.OrientationProductData (orderedWedge)
open SmoothManifolds.BoundaryOrientationData (castExterior normalWedge)
open SmoothManifolds.CornerOrientationData (CoordinatePositive coordinateVolume faceInsertion)
open SmoothManifolds.CornerFaceOrientations (standardRayEquiv_positive_iff)
open SmoothManifolds.OrientationResults (standardRayEquiv positive_iff_pos_smul)
open SmoothManifolds.OrientationProducts (orderedProductRay orderedProductRay_positive)

private theorem signedCoordinatePositive {d : ℕ} (b : Bool) :
    IsPositive (standardRayEquiv d b) (signValue b • coordinateVolume d) :=
  (standardRayEquiv_positive_iff _ _).mpr ⟨1, zero_lt_one, (one_smul ℝ _).symm⟩

private noncomputable def chartProductRay {m n : ℕ} (a b : Bool) :=
  orderedProductRay
    (show finrank ℝ (Euclidean m) = m by simp [Euclidean])
    (show finrank ℝ (Euclidean n) = n by simp [Euclidean])
    (standardRayEquiv m a) (standardRayEquiv n b)

private theorem chartProductRay_positive {m n : ℕ} (a b : Bool) :
    Specs.Geo06.CornerFiberProductFaceDeterminants.IsOrderedProductRay
      (standardRayEquiv m a) (standardRayEquiv n b) (chartProductRay a b) :=
  fun _ _ hα hβ => orderedProductRay_positive _ _ _ _ hα hβ

private abbrev ChartKernelTest {m n q p : ℕ} (h : q+p = m+n)
    (I : Euclidean q →ₗ[ℝ] Euclidean m × Euclidean n)
    (s : Euclidean p →ₗ[ℝ] Euclidean m × Euclidean n) (a b c t : Bool) :=
  ∀ ξ : ⋀[ℝ]^q (Euclidean q), CoordinatePositive c ξ ↔
    ∃ u : ℝ, 0 < u ∧
      castExterior h (kernelFirstWedge I s ξ (signValue t • coordinateVolume p)) =
        u • orderedWedge m n _ _
          (signValue a • coordinateVolume m) (signValue b • coordinateVolume n)

private theorem chartKernelFirstRay {m n q p : ℕ} {h : q+p = m+n}
    {I : Euclidean q →ₗ[ℝ] Euclidean m × Euclidean n}
    {s : Euclidean p →ₗ[ℝ] Euclidean m × Euclidean n} {a b c t : Bool}
    (test : ChartKernelTest h I s a b c t) :
    Specs.Geo06.CornerFiberProductFaceDeterminants.IsKernelFirstRay h I s
      (signValue t • coordinateVolume p) (chartProductRay a b) (standardRayEquiv q c) := by
  intro ξ
  have pos := chartProductRay_positive a b _ _
    (signedCoordinatePositive (d := m) a) (signedCoordinatePositive (d := n) b)
  rw [standardRayEquiv_positive_iff, ← wedge_via_sum, ← pos.2, positive_iff_pos_smul]
  exact test ξ

private theorem faceInsertion_injective {n : ℕ} (i : Fin (n+1)) :
    Function.Injective (faceInsertion i) := by
  intro x y h
  have h' := congrArg (i.removeNth : Euclidean (n+1) → Euclidean n) h
  simpa only [faceInsertion, LinearMap.coe_mk, AddHom.coe_mk, Fin.removeNth_insertNth] using h'

private theorem faceDeterminantLeft_chart
    (hdet : Specs.Geo06.CornerFiberProductFaceDeterminants.faceDeterminantLeftType.{0})
    {m n q r p : ℕ} (hFace : r+p = m+n) (hBulk : (q+1)+p = (m+1)+n) (hDim : r = q)
    (i : Fin (m+1)) (j : Fin (q+1))
    (I : Euclidean (q+1) →ₗ[ℝ] Euclidean (m+1) × Euclidean (n))
    (G : Euclidean r →ₗ[ℝ] Euclidean m × Euclidean n)
    (J : Euclidean r →ₗ[ℝ] Euclidean q)
    (L : (Euclidean (m+1) × Euclidean (n)) →ₗ[ℝ] Euclidean p)
    (s : Euclidean p →ₗ[ℝ] Euclidean m × Euclidean n) :
    let D := (faceInsertion i).prodMap (LinearMap.id : Euclidean n →ₗ[ℝ] Euclidean n)
    I.comp ((faceInsertion j).comp J) = D.comp G → Function.Bijective J →
    (∀ y, L (D (s y)) = y) →
    ∀ (v : Euclidean (q+1)) (a a' b c c' k t : Bool),
      (∀ α, IsPositive (standardRayEquiv m a) α ↔
        IsPositive (standardRayEquiv (m+1) a')
          (normalWedge (faceInsertion i) (I v).1 α)) →
      (∀ η, IsPositive (standardRayEquiv q c') η ↔
        IsPositive (standardRayEquiv (q+1) k) (normalWedge (faceInsertion j) v η)) →
      ChartKernelTest hFace G s a b c t →
      ChartKernelTest hBulk I (D.comp s) a' b k t →
      ∀ ξ, CoordinatePositive c ξ ↔ CoordinatePositive c'
        (castExterior hDim (exteriorPower.map r J ξ)) := by
  subst r
  intro D hcomm hJ hs v a a' b c c' k t ha hq hFu hBu ξ
  let e := LinearEquiv.ofBijective J hJ
  have hτ := (signedCoordinatePositive (d := p) t).1
  have h := hdet (A := Euclidean m) (V := Euclidean (m+1)) (W := Euclidean (n))
    (B := Euclidean q) (F := Euclidean q) (K := Euclidean (q+1)) (T := Euclidean p)
    (m := m) (n := n) (k := q) (p := p)
    (by simp [Euclidean]) (by simp [Euclidean]) (by simp [Euclidean])
    (by simp [Euclidean]) (by simp [Euclidean]) (by simp [Euclidean]) (by simp [Euclidean])
    hFace hBulk (faceInsertion i) (faceInsertion_injective i)
    I G (faceInsertion j) e L s hcomm hs v _ hτ
    (standardRayEquiv m a) (standardRayEquiv (m+1) a')
    (standardRayEquiv (n) b)
    (chartProductRay a b) (chartProductRay a' b)
    (standardRayEquiv q c) (standardRayEquiv q c') (standardRayEquiv (q+1) k)
    ha (chartProductRay_positive a b) (chartProductRay_positive a' b)
    (chartKernelFirstRay hFu) (chartKernelFirstRay hBu) hq ξ
  rw [standardRayEquiv_positive_iff, standardRayEquiv_positive_iff] at h
  exact h

private theorem faceDeterminantRight_chart
    (hdet : Specs.Geo06.CornerFiberProductFaceDeterminants.faceDeterminantRightType.{0})
    {m n q r p : ℕ} (hFace : r+p = m+n) (hBulk : (q+1)+p = m+(n+1)) (hDim : r = q)
    (i : Fin (n+1)) (j : Fin (q+1))
    (I : Euclidean (q+1) →ₗ[ℝ] Euclidean (m) × Euclidean (n+1))
    (G : Euclidean r →ₗ[ℝ] Euclidean m × Euclidean n)
    (J : Euclidean r →ₗ[ℝ] Euclidean q)
    (L : (Euclidean (m) × Euclidean (n+1)) →ₗ[ℝ] Euclidean p)
    (s : Euclidean p →ₗ[ℝ] Euclidean m × Euclidean n) :
    let D := (LinearMap.id : Euclidean m →ₗ[ℝ] Euclidean m).prodMap (faceInsertion i)
    I.comp ((faceInsertion j).comp J) = D.comp G → Function.Bijective J →
    (∀ y, L (D (s y)) = y) →
    ∀ (v : Euclidean (q+1)) (a a' b c c' k t : Bool),
      (∀ α, IsPositive (standardRayEquiv n a) α ↔
        IsPositive (standardRayEquiv (n+1) a')
          (normalWedge (faceInsertion i) (I v).2 α)) →
      (∀ η, IsPositive (standardRayEquiv q c') η ↔
        IsPositive (standardRayEquiv (q+1) k) (normalWedge (faceInsertion j) v η)) →
      ChartKernelTest hFace G s b a c t →
      ChartKernelTest hBulk I (D.comp s) b a' k t →
      ∀ ξ, CoordinatePositive c ξ ↔ CoordinatePositive c'
        (castExterior hDim (exteriorPower.map r J ((-1 : ℝ)^m • ξ))) := by
  subst r
  intro D hcomm hJ hs v a a' b c c' k t ha hq hFu hBu ξ
  let e := LinearEquiv.ofBijective J hJ
  have hτ := (signedCoordinatePositive (d := p) t).1
  have h := hdet (A := Euclidean n) (V := Euclidean (m)) (W := Euclidean (n+1))
    (B := Euclidean q) (F := Euclidean q) (K := Euclidean (q+1)) (T := Euclidean p)
    (m := m) (n := n) (k := q) (p := p)
    (by simp [Euclidean]) (by simp [Euclidean]) (by simp [Euclidean])
    (by simp [Euclidean]) (by simp [Euclidean]) (by simp [Euclidean]) (by simp [Euclidean])
    hFace hBulk (faceInsertion i) (faceInsertion_injective i)
    I G (faceInsertion j) e L s hcomm hs v _ hτ
    (standardRayEquiv n a) (standardRayEquiv (m) b)
    (standardRayEquiv (n+1) a')
    (chartProductRay b a) (chartProductRay b a')
    (standardRayEquiv q c) (standardRayEquiv q c') (standardRayEquiv (q+1) k)
    ha (chartProductRay_positive b a) (chartProductRay_positive b a')
    (chartKernelFirstRay hFu) (chartKernelFirstRay hBu) hq ξ
  rw [standardRayEquiv_positive_iff, standardRayEquiv_positive_iff] at h
  exact h

end FaceDeterminants


section FaceComparison

open Module Filter
open SmoothManifolds.CornerData (faceConstraintCount modelCone)
open SmoothManifolds.CornerOrientationData (CornerOrientation CoordinatePositive coordinateVolume)
open SmoothManifolds.OrientationData (SignedCharts signValue)
open SmoothManifolds.OrientationResults (standardRayEquiv)
open SmoothManifolds.CornerFaceOrientations (standardRayEquiv_positive_iff)
open SmoothManifolds.OrientationProducts (orderedProductRay orderedProductRay_positive)
open SmoothManifolds.CornerOrientationData (faceInsertion faceSign)
open SmoothManifolds.FiniteRegularityData (chartDerivative)
open Specs.Geo06.CornerManifolds (CornerChartAt transitionDerivative)
open Specs.Geo06.ResolvedCornerBoundary (faceSheet IsResolvedFaceChart)
open private coordinate_derivative_comp from MathGenome.Internal.SmoothManifoldCalculus.Geo06.CornerTransverseInverseImage
open private standard_positive from MathGenome.Internal.SmoothManifoldCalculus.Geo06.ResolvedFaceOrientation

private theorem cornerManifold_atlas_ext {d : ℕ} {X : Type u} [TopologicalSpace X]
    {S T : CornerManifold d X} (h : S.atlas = T.atlas) : S = T := by
  cases S
  cases T
  cases h
  rfl

private theorem resolvedOrientation {d : ℕ} {X : Type u} [TopologicalSpace X]
    {S : CornerManifold d X} (o : CornerOrientation S) :
    ∃ oB : CornerOrientation (resolvedManifold S), IsOutwardFirstChartOrientation o oB := by
  cases d with
  | zero =>
    let B := resolvedManifold S
    let oB : CornerOrientation B :=
      { sign := fun _ _ _ => true
        locallyConstant := fun _ _ => IsLocallyConstant.const _
        compatible := fun _ _ _ _ z => (no_resolved_face_zero z).elim }
    exact ⟨oB,fun _ _ i => i.elim0⟩
  | succ d =>
    obtain ⟨B,oB,hoB,_⟩ := Geo06.ResolvedFaceOrientation.resolved_orientation o
    have hB : B = resolvedManifold S := cornerManifold_atlas_ext hoB.1.1
    subst B
    refine ⟨oB,?_⟩
    intro c hc i hi e he hcount hsource hcoord z hz hp
    have hce : e.1 = faceConstraintCount c.1 := Fin.ext hcount
    exact hoB.1.2 c hc i hi e he hce hsource hcoord z hz hp

private theorem faceChart_outward {n : ℕ} {X : Type u} [TopologicalSpace X]
    {S : CornerManifold (n+1) X} {x : ResolvedFaceSpace S.atlas} (A : Specs.Geo06.CornerFiberProductFaceTangent.FaceChartAtValue S.atlas x)
    (o : CornerOrientation S) (oB : CornerOrientation (resolvedManifold S))
    (hB : IsOutwardFirstChartOrientation o oB) {v : Euclidean (n+1)} (hv : v A.index < 0)
    (η : ⋀[ℝ]^n (Euclidean n)) :
    IsPositive (standardRayEquiv n (cornerSign oB A.face)) η ↔
      IsPositive (standardRayEquiv (n+1) (cornerSign o A.bulk))
        (normalWedge (faceInsertion A.index) v η) := by
  have hsign := hB A.bulk.val A.bulk.property.1 A.index A.constrained A.face.val
    A.face.property.1 (congrArg Fin.val A.count) A.source A.coords x A.face.property.2 A.bulk.property.2
  obtain ⟨r,⟨hp,hout⟩,_⟩ := SmoothManifolds.CornerFaceOrientations.local_face_ray A.index _
    (SmoothManifolds.OrientationResults.signValue_ne_zero _)
    (standardRayEquiv (n+1) (cornerSign o A.bulk)) (standard_positive _)
  have heq : standardRayEquiv n (cornerSign oB A.face) = r := by
    have hp' := standard_positive (n := n) (cornerSign oB A.face)
    change signValue (cornerSign oB A.face) = faceSign (signValue (cornerSign o A.bulk)) A.index at hsign
    rw [hsign] at hp'
    exact SmoothManifolds.OrientationProducts.positive_ray_eq hp' hp
  rw [heq]
  exact hout v hv η

open Specs.Geo06.CornerFiberProductFaceTangent
  (FaceChartAtValue faceChartAt_existsType left_face_tangentType right_face_tangentType
    ProjectionExactValue HasFaceTangentComparisonValue)
open Specs.Geo06.CornerFiberProductFaceDeterminants (faceDeterminantLeftType faceDeterminantRightType)

private theorem factorExact_forDimension
    {m n p q : ℕ} {M N : Type u} {P : Type w}
    [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]
    {S : CornerManifold m M} {T : CornerManifold n N}
    {R : SmoothManifold p .euclidean P} {f : M → P} {g : N → P}
    {C : ProductCoordinateFamily m n}
    (hf : CornerOrdinaryContDiff ⊤ S.atlas R.smoothStructure.val f)
    (hg : CornerOrdinaryContDiff ⊤ T.atlas R.smoothStructure.val g)
    (hm : StratumwiseMatching S.atlas T.atlas R.smoothStructure.val f g)
    (labels : ∀ a b, Nonempty (ProductLabels (C a b)))
    (E : EmbeddedCornerSubset ⊤
      (cornerMaximalExtension (productAtlas C S.atlas T.atlas)) (fiberProduct f g) q)
    (hq : q = m + n - p)
    {z : fiberProduct f g} (e : CornerChartAt E.manifold.atlas z)
    (a : CornerChartAt S.atlas z.val.1) (b : CornerChartAt T.atlas z.val.2)
    (d : OrdinaryChartAt R (f z.val.1)) :
    q + p = m + n ∧ ProjectionExactValue (factorInclusion z e.val a.val b.val)
      (factorDifference z a.val b.val d.val) := by
  subst q
  exact factorExact hf hg hm labels E e a b d

private theorem cornerSign_congr_point
    {d : ℕ} {X : Type u} [TopologicalSpace X]
    {S : CornerManifold d X} (o : CornerOrientation S) {x y : X}
    (c : CornerChartAt S.atlas x) (e : CornerChartAt S.atlas y)
    (hxy : x = y) (hce : c.val = e.val) :
    cornerSign o c = cornerSign o e := by
  subst y
  rw [show c = e from Subtype.ext hce]

private theorem ordinarySign_congr_point
    {d : ℕ} {P : Type w} [TopologicalSpace P]
    {R : SmoothManifold d .euclidean P} (o : SignedCharts R) {x y : P}
    (c : OrdinaryChartAt R x) (e : OrdinaryChartAt R y)
    (hxy : x = y) (hce : c.val = e.val) :
    ordinarySign o c = ordinarySign o e := by
  subst y
  rw [show c = e from Subtype.ext hce]

private theorem leftSheetSign
    (hdet : faceDeterminantLeftType.{0}) (hchart : faceChartAt_existsType.{u})
    (htan : left_face_tangentType.{u,u,w})
    {m n p q : ℕ} {M N : Type u} {P : Type w}
    [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]
    {S : CornerManifold m M} {T : CornerManifold n N}
    {R : SmoothManifold p .euclidean P} {f : M → P} {g : N → P}
    {C : ProductCoordinateFamily m n} {Cₗ : ProductCoordinateFamily (m-1) n}
    (hf : CornerOrdinaryContDiff ⊤ S.atlas R.smoothStructure.val f)
    (hg : CornerOrdinaryContDiff ⊤ T.atlas R.smoothStructure.val g)
    (hm : StratumwiseMatching S.atlas T.atlas R.smoothStructure.val f g)
    (labels : ∀ a b, Nonempty (ProductLabels (C a b)))
    (labelsₗ : ∀ a b, Nonempty (ProductLabels (Cₗ a b)))
    (E : EmbeddedCornerSubset ⊤ (cornerMaximalExtension (productAtlas C S.atlas T.atlas))
      (fiberProduct f g) q)
    (hq : q = m + n - p)
    (Eₗ : EmbeddedCornerSubset ⊤
      (cornerMaximalExtension (productAtlas Cₗ (resolvedAtlas ⊤ S.atlas) T.atlas))
      (fiberProduct (f ∘ faceProjection S.atlas) g) (m-1+n-p))
    (H : fiberProduct (f ∘ faceProjection S.atlas) g → ResolvedFaceSpace E.manifold.atlas)
    (hH : CornerMapContDiffIn ⊤ Eₗ.manifold.atlas (resolvedAtlas ⊤ E.manifold.atlas) H)
    (hbase : ∀ z, (faceProjection E.manifold.atlas (H z)).val =
      (faceProjection S.atlas z.val.1, z.val.2))
    {oS : CornerOrientation S} {oT : CornerOrientation T} {oR : SignedCharts R}
    {oQ : CornerOrientation (smoothCornerStructure E.manifold)}
    {oₗ : CornerOrientation (smoothCornerStructure Eₗ.manifold)}
    {oS' : CornerOrientation (resolvedManifold S)}
    {oQ' : CornerOrientation (resolvedManifold (smoothCornerStructure E.manifold))}
    (hQ : IsKernelFirstChartOrientation oS oT oR oQ)
    (hₗ : IsKernelFirstChartOrientation oS' oT oR oₗ)
    (hS' : IsOutwardFirstChartOrientation oS oS')
    (hQ' : IsOutwardFirstChartOrientation oQ oQ') :
    HasSheetOrientationSign oₗ oQ' H 1 := by
  cases m with
  | zero =>
    intro z
    exact (no_resolved_face_zero z.val.1).elim
  | succ m =>
    cases q with
    | zero =>
      intro z
      exact (no_resolved_face_zero (H z)).elim
    | succ q =>
      apply sheetOrientationSign_of_local oₗ oQ' hH
      intro z
      obtain ⟨A⟩ := hchart S.atlas z.val.1 S.maximal.1
      obtain ⟨B⟩ := hchart E.manifold.atlas (H z) E.manifold.maximal.1
      obtain ⟨b₀, hb₀, hzb₀⟩ := T.maximal.1.1 z.val.2
      obtain ⟨e₀, he₀, hze₀⟩ := Eₗ.manifold.maximal.1.1 z
      obtain ⟨d₀, hd₀, hzd₀⟩ := R.smoothStructure.property.1.1 (f (H z).1.val.1)
      have hx : (H z).1.val.1 = z.val.1.1 := congrArg Prod.fst (hbase z)
      have hy : (H z).1.val.2 = z.val.2 := congrArg Prod.snd (hbase z)
      let a : CornerChartAt S.atlas (H z).1.val.1 := ⟨A.bulk.val, A.bulk.property.1,
        by simpa only [hx] using A.bulk.property.2⟩
      let b : CornerChartAt T.atlas z.val.2 := ⟨b₀, hb₀, hzb₀⟩
      let b' : CornerChartAt T.atlas (H z).1.val.2 := ⟨b₀, hb₀, by simpa only [hy] using hzb₀⟩
      let e : CornerChartAt Eₗ.manifold.atlas z := ⟨e₀, he₀, hze₀⟩
      let d : OrdinaryChartAt R (f (H z).1.val.1) := ⟨d₀, hd₀, hzd₀⟩
      let d' : OrdinaryChartAt R ((f ∘ faceProjection S.atlas) z.val.1) :=
        ⟨d₀, hd₀, by
          change f z.val.1.1 ∈ d₀.source
          rw [← hx]
          exact hzd₀⟩
      obtain ⟨hf', _, hmₗ, _⟩ := resolvedMatching_conditional S T f g hf hg hm
      obtain ⟨_, hexQ⟩ := factorExact_forDimension hf hg hm labels E hq B.bulk a b' d
      obtain ⟨_, hexₗ⟩ := factorExact (S := resolvedManifold S) hf' hg hmₗ labelsₗ Eₗ e A.face b d'
      let I := factorInclusion (H z).1 B.bulk.val a.val b'.val
      let G := factorInclusion z e.val A.face.val b.val
      let L := factorDifference (H z).1 a.val b'.val d.val
      let Lₗ := factorDifference z A.face.val b.val d'.val
      let D := LinearMap.prodMap (faceInsertion A.index) (LinearMap.id : Euclidean n →ₗ[ℝ] Euclidean n)
      let J := (cornerChartDerivative e.val B.face.val H z).toLinearMap
      have hcompare : HasFaceTangentComparisonValue I G L Lₗ D J B.index
          (fun v => v.1 A.index) :=
        htan S T R f g hf hg E Eₗ H hH hbase z A B b e d₀ hd₀ hzd₀ hexQ hexₗ
      obtain ⟨hcomm, _, hdim, hJ, ⟨s, hsectionₗ, hsection⟩, v, hvQ, hvS⟩ := hcompare
      obtain ⟨hBulk, htestQ⟩ := hQ (H z).1 B.bulk.val B.bulk.property.1 B.bulk.property.2
        a.val a.property.1 a.property.2 b'.val b'.property.1 b'.property.2 d₀ hd₀ hzd₀
      obtain ⟨hFace, htestₗ⟩ := hₗ z e.val e.property.1 e.property.2
        A.face.val A.face.property.1 A.face.property.2 b.val b.property.1 b.property.2
        d₀ hd₀ d'.property.2
      have hs := LinearMap.congr_fun hsection
      have htestBulk := htestQ (D.comp s) hs
      have htestFace := htestₗ s (LinearMap.congr_fun hsectionₗ)
      have hsignS := cornerSign_congr_point oS a A.bulk hx rfl
      have hsignT := cornerSign_congr_point oT b' b hy rfl
      have hsignR := ordinarySign_congr_point oR d d' (congrArg f hx) rfl
      change ChartKernelTest hBulk I (D.comp s)
        (cornerSign oS a) (cornerSign oT b') (cornerSign oQ B.bulk) (ordinarySign oR d) at htestBulk
      change ChartKernelTest hFace G s
        (cornerSign oS' A.face) (cornerSign oT b) (cornerSign oₗ e) (ordinarySign oR d') at htestFace
      rw [hsignS, hsignT, hsignR] at htestBulk
      refine ⟨e, B.face, hdim, fun ξ => ?_⟩
      simp only [one_smul]
      exact faceDeterminantLeft_chart hdet hFace hBulk hdim A.index B.index I G J L s hcomm hJ hs v
        (cornerSign oS' A.face) (cornerSign oS A.bulk) (cornerSign oT b)
        (cornerSign oₗ e) (cornerSign oQ' B.face) (cornerSign oQ B.bulk) (ordinarySign oR d')
        (faceChart_outward A oS oS' hS' hvS)
        (faceChart_outward (S := smoothCornerStructure E.manifold) B oQ oQ' hQ' hvQ)
        htestFace htestBulk ξ

private theorem rightSheetSign
    (hdet : faceDeterminantRightType.{0}) (hchart : faceChartAt_existsType.{u})
    (htan : right_face_tangentType.{u,u,w})
    {m n p q : ℕ} {M N : Type u} {P : Type w}
    [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]
    {S : CornerManifold m M} {T : CornerManifold n N}
    {R : SmoothManifold p .euclidean P} {f : M → P} {g : N → P}
    {C : ProductCoordinateFamily m n} {Cᵣ : ProductCoordinateFamily m (n-1)}
    (hf : CornerOrdinaryContDiff ⊤ S.atlas R.smoothStructure.val f)
    (hg : CornerOrdinaryContDiff ⊤ T.atlas R.smoothStructure.val g)
    (hm : StratumwiseMatching S.atlas T.atlas R.smoothStructure.val f g)
    (labels : ∀ a b, Nonempty (ProductLabels (C a b)))
    (labelsᵣ : ∀ a b, Nonempty (ProductLabels (Cᵣ a b)))
    (E : EmbeddedCornerSubset ⊤ (cornerMaximalExtension (productAtlas C S.atlas T.atlas))
      (fiberProduct f g) q)
    (hq : q = m + n - p)
    (Eᵣ : EmbeddedCornerSubset ⊤
      (cornerMaximalExtension (productAtlas Cᵣ S.atlas (resolvedAtlas ⊤ T.atlas)))
      (fiberProduct f (g ∘ faceProjection T.atlas)) (m+(n-1)-p))
    (H : fiberProduct f (g ∘ faceProjection T.atlas) → ResolvedFaceSpace E.manifold.atlas)
    (hH : CornerMapContDiffIn ⊤ Eᵣ.manifold.atlas (resolvedAtlas ⊤ E.manifold.atlas) H)
    (hbase : ∀ z, (faceProjection E.manifold.atlas (H z)).val =
      (z.val.1, faceProjection T.atlas z.val.2))
    {oS : CornerOrientation S} {oT : CornerOrientation T} {oR : SignedCharts R}
    {oQ : CornerOrientation (smoothCornerStructure E.manifold)}
    {oᵣ : CornerOrientation (smoothCornerStructure Eᵣ.manifold)}
    {oT' : CornerOrientation (resolvedManifold T)}
    {oQ' : CornerOrientation (resolvedManifold (smoothCornerStructure E.manifold))}
    (hQ : IsKernelFirstChartOrientation oS oT oR oQ)
    (hᵣ : IsKernelFirstChartOrientation oS oT' oR oᵣ)
    (hT' : IsOutwardFirstChartOrientation oT oT')
    (hQ' : IsOutwardFirstChartOrientation oQ oQ') :
    HasSheetOrientationSign oᵣ oQ' H ((-1 : ℝ)^m) := by
  cases n with
  | zero =>
    intro z
    exact (no_resolved_face_zero z.val.2).elim
  | succ n =>
    cases q with
    | zero =>
      intro z
      exact (no_resolved_face_zero (H z)).elim
    | succ q =>
      apply sheetOrientationSign_of_local oᵣ oQ' hH
      intro z
      obtain ⟨A⟩ := hchart T.atlas z.val.2 T.maximal.1
      obtain ⟨B⟩ := hchart E.manifold.atlas (H z) E.manifold.maximal.1
      obtain ⟨b₀, hb₀, hzb₀⟩ := S.maximal.1.1 z.val.1
      obtain ⟨e₀, he₀, hze₀⟩ := Eᵣ.manifold.maximal.1.1 z
      obtain ⟨d₀, hd₀, hzd₀⟩ := R.smoothStructure.property.1.1 (f (H z).1.val.1)
      have hx : (H z).1.val.1 = z.val.1 := congrArg Prod.fst (hbase z)
      have hy : (H z).1.val.2 = z.val.2.1 := congrArg Prod.snd (hbase z)
      let a : CornerChartAt T.atlas (H z).1.val.2 := ⟨A.bulk.val, A.bulk.property.1,
        by simpa only [hy] using A.bulk.property.2⟩
      let b : CornerChartAt S.atlas z.val.1 := ⟨b₀, hb₀, hzb₀⟩
      let b' : CornerChartAt S.atlas (H z).1.val.1 := ⟨b₀, hb₀, by simpa only [hx] using hzb₀⟩
      let e : CornerChartAt Eᵣ.manifold.atlas z := ⟨e₀, he₀, hze₀⟩
      let d : OrdinaryChartAt R (f (H z).1.val.1) := ⟨d₀, hd₀, hzd₀⟩
      let d' : OrdinaryChartAt R (f z.val.1) := ⟨d₀, hd₀, by simpa only [hx] using hzd₀⟩
      obtain ⟨_, hg', _, hmᵣ⟩ := resolvedMatching_conditional S T f g hf hg hm
      obtain ⟨_, hexQ⟩ := factorExact_forDimension hf hg hm labels E hq B.bulk b' a d
      obtain ⟨_, hexᵣ⟩ := factorExact (T := resolvedManifold T) hf hg' hmᵣ labelsᵣ Eᵣ e b A.face d'
      let I := factorInclusion (H z).1 B.bulk.val b'.val a.val
      let G := factorInclusion z e.val b.val A.face.val
      let L := factorDifference (H z).1 b'.val a.val d.val
      let Lᵣ := factorDifference z b.val A.face.val d'.val
      let D := LinearMap.prodMap (LinearMap.id : Euclidean m →ₗ[ℝ] Euclidean m) (faceInsertion A.index)
      let J := (cornerChartDerivative e.val B.face.val H z).toLinearMap
      have hcompare : HasFaceTangentComparisonValue I G L Lᵣ D J B.index
          (fun v => v.2 A.index) :=
        htan S T R f g hf hg E Eᵣ H hH hbase z A B b e d₀ hd₀ hzd₀ hexQ hexᵣ
      obtain ⟨hcomm, _, hdim, hJ, ⟨s, hsectionᵣ, hsection⟩, v, hvQ, hvT⟩ := hcompare
      obtain ⟨hBulk, htestQ⟩ := hQ (H z).1 B.bulk.val B.bulk.property.1 B.bulk.property.2
        b'.val b'.property.1 b'.property.2 a.val a.property.1 a.property.2 d₀ hd₀ hzd₀
      obtain ⟨hFace, htestᵣ⟩ := hᵣ z e.val e.property.1 e.property.2
        b.val b.property.1 b.property.2 A.face.val A.face.property.1 A.face.property.2
        d₀ hd₀ d'.property.2
      have hs := LinearMap.congr_fun hsection
      have htestBulk := htestQ (D.comp s) hs
      have htestFace := htestᵣ s (LinearMap.congr_fun hsectionᵣ)
      have hsignS := cornerSign_congr_point oS b' b hx rfl
      have hsignT := cornerSign_congr_point oT a A.bulk hy rfl
      have hsignR := ordinarySign_congr_point oR d d' (congrArg f hx) rfl
      change ChartKernelTest hBulk I (D.comp s)
        (cornerSign oS b') (cornerSign oT a) (cornerSign oQ B.bulk) (ordinarySign oR d) at htestBulk
      change ChartKernelTest hFace G s
        (cornerSign oS b) (cornerSign oT' A.face) (cornerSign oᵣ e) (ordinarySign oR d') at htestFace
      rw [hsignS, hsignT, hsignR] at htestBulk
      refine ⟨e, B.face, hdim, fun ξ => ?_⟩
      exact faceDeterminantRight_chart hdet hFace hBulk hdim A.index B.index I G J L s hcomm hJ hs v
        (cornerSign oT' A.face) (cornerSign oT A.bulk) (cornerSign oS b)
        (cornerSign oᵣ e) (cornerSign oQ' B.face) (cornerSign oQ B.bulk) (ordinarySign oR d')
        (faceChart_outward A oT oT' hT' hvT)
        (faceChart_outward (S := smoothCornerStructure E.manifold) B oQ oQ' hQ' hvQ)
        htestFace htestBulk ξ

theorem orientedBoundaryDiffeomorphism_conditional.{u',w'}
    (hdetₗ : Specs.Geo06.CornerFiberProductFaceDeterminants.faceDeterminantLeftType.{0})
    (hdetᵣ : Specs.Geo06.CornerFiberProductFaceDeterminants.faceDeterminantRightType.{0})
    (hchart : Specs.Geo06.CornerFiberProductFaceTangent.faceChartAt_existsType.{u'})
    (htanₗ : Specs.Geo06.CornerFiberProductFaceTangent.left_face_tangentType.{u',u',w'})
    (htanᵣ : Specs.Geo06.CornerFiberProductFaceTangent.right_face_tangentType.{u',u',w'}) :
    orientedBoundaryDiffeomorphismType.{u',w'} := by
  intro m n p M N P _ _ _ S T R oS oT oP f g hf hg hmatch C hC U hU
  let := S.hausdorff
  let := T.hausdorff
  let := S.secondCountable
  let := T.secondCountable
  have hmax := (Geo06.CornerManifolds.maximalExtensionAt_isMaximal (r := ⊤)
    (product_atlas C _ _ S.maximal.1 T.maximal.1)).1
  have hUAtlas : U.atlas = cornerMaximalExtension (productAtlas C S.atlas T.atlas) :=
    (U.maximal.2 _ hmax.1 (fun c hc d hd => U.maximal.1.2 c hc d (hU hd))).symm
  let U₀ : CornerManifold (m+n) (M × N) :=
    ⟨inferInstance, inferInstance, cornerMaximalExtension (productAtlas C S.atlas T.atlas), hmax⟩
  have hU₀ : U = U₀ := cornerManifold_atlas_ext hUAtlas
  subst U
  intro E S' T' hSAtlas hTAtlas Cₗ Cᵣ hCₗ hCᵣ
  have hS' : S' = resolvedManifold S := cornerManifold_atlas_ext hSAtlas
  have hT' : T' = resolvedManifold T := cornerManifold_atlas_ext hTAtlas
  subst S'
  subst T'
  dsimp only
  intro Eₗ Eᵣ J H hJ hrestrict hsheetₗ hsheetᵣ
  obtain ⟨hf', hg', hmatchₗ, hmatchᵣ⟩ := resolvedMatching_conditional S T f g hf hg hmatch
  obtain ⟨oS', hoS'⟩ := resolvedOrientation oS
  obtain ⟨oT', hoT'⟩ := resolvedOrientation oT
  obtain ⟨oQ, hoQ⟩ := kernelFirstChartOrientation_conditional S T R oS oT oP f g hf hg hmatch C hC E
  obtain ⟨oQ', hoQ'⟩ := resolvedOrientation oQ
  obtain ⟨oₗ, hoₗ⟩ := kernelFirstChartOrientation_conditional (resolvedManifold S) T R oS' oT oP
    (f ∘ faceProjection S.atlas) g hf' hg hmatchₗ Cₗ hCₗ Eₗ
  obtain ⟨oᵣ, hoᵣ⟩ := kernelFirstChartOrientation_conditional S (resolvedManifold T) R oS oT' oP
    f (g ∘ faceProjection T.atlas) hf hg' hmatchᵣ Cᵣ hCᵣ Eᵣ
  have hbaseₗ (z : fiberProduct (f ∘ faceProjection S.atlas) g) :
      (faceProjection E.manifold.atlas (H (.inl z))).val =
        (faceProjection S.atlas z.val.1, z.val.2) :=
    (hrestrict (.inl z)).choose.trans (productFace_base hJ (.inl z.val))
  have hbaseᵣ (z : fiberProduct f (g ∘ faceProjection T.atlas)) :
      (faceProjection E.manifold.atlas (H (.inr z))).val =
        (z.val.1, faceProjection T.atlas z.val.2) :=
    (hrestrict (.inr z)).choose.trans (productFace_base hJ (.inr z.val))
  refine ⟨resolvedManifold (smoothCornerStructure E.manifold), oQ, oQ', oS', oT', oₗ, oᵣ,
    rfl, hoS', hoT', hoQ', hoQ, hoₗ, hoᵣ, ?_, ?_⟩
  · exact leftSheetSign hdetₗ hchart htanₗ hf hg hmatch hC hCₗ E rfl Eₗ
      (fun z => H (.inl z)) hsheetₗ.1 hbaseₗ hoQ hoₗ hoS' hoQ'
  · exact rightSheetSign hdetᵣ hchart htanᵣ hf hg hmatch hC hCᵣ E rfl Eᵣ
      (fun z => H (.inr z)) hsheetᵣ.1 hbaseᵣ hoQ hoᵣ hoT' hoQ'

end FaceComparison

end Determinants

end Geo06.CornerFiberProductBoundary

universe v8_closure_d0233772240e96a9_u0 v8_closure_d0233772240e96a9_u1 v8_closure_d0233772240e96a9_u2
theorem _root_.«Geo06».«CornerFiberProductBoundary».«boundaryDiffeomorphism» : _root_.«Specs».«Geo06».«CornerFiberProductBoundary».«boundaryDiffeomorphismType».{v8_closure_d0233772240e96a9_u0, v8_closure_d0233772240e96a9_u1} :=
  @_root_.«Geo06».«CornerFiberProductBoundary».«boundaryDiffeomorphism_conditional».{v8_closure_d0233772240e96a9_u0, v8_closure_d0233772240e96a9_u1}
theorem _root_.«Geo06».«CornerFiberProductBoundary».«boundaryHomeomorph» : _root_.«Specs».«Geo06».«CornerFiberProductBoundary».«boundaryHomeomorphType».{v8_closure_d0233772240e96a9_u0, v8_closure_d0233772240e96a9_u1} :=
  @_root_.«Geo06».«CornerFiberProductBoundary».«boundaryHomeomorph_conditional».{v8_closure_d0233772240e96a9_u0, v8_closure_d0233772240e96a9_u1}
theorem _root_.«Geo06».«CornerFiberProductBoundary».«coordinateKernelExact» : _root_.«Specs».«Geo06».«CornerFiberProductBoundary».«coordinateKernelExactType».{v8_closure_d0233772240e96a9_u0, v8_closure_d0233772240e96a9_u1, v8_closure_d0233772240e96a9_u2} :=
  @_root_.«Geo06».«CornerFiberProductBoundary».«coordinateKernelExact_conditional».{v8_closure_d0233772240e96a9_u0, v8_closure_d0233772240e96a9_u1, v8_closure_d0233772240e96a9_u2}
theorem _root_.«Geo06».«CornerFiberProductBoundary».«coordinateKernelOrientation» : _root_.«Specs».«Geo06».«CornerFiberProductBoundary».«coordinateKernelOrientationType».{v8_closure_d0233772240e96a9_u0, v8_closure_d0233772240e96a9_u1, v8_closure_d0233772240e96a9_u2} :=
  @_root_.«Geo06».«CornerFiberProductBoundary».«coordinateKernelOrientation_conditional».{v8_closure_d0233772240e96a9_u0, v8_closure_d0233772240e96a9_u1, v8_closure_d0233772240e96a9_u2}
theorem _root_.«Geo06».«CornerFiberProductBoundary».«coordinateKernelOrientationLocallyConstant» : _root_.«Specs».«Geo06».«CornerFiberProductBoundary».«coordinateKernelOrientationLocallyConstantType».{v8_closure_d0233772240e96a9_u0, v8_closure_d0233772240e96a9_u1, v8_closure_d0233772240e96a9_u2} :=
  @_root_.«Geo06».«CornerFiberProductBoundary».«coordinateKernelOrientationLocallyConstant_conditional».{v8_closure_d0233772240e96a9_u0, v8_closure_d0233772240e96a9_u1, v8_closure_d0233772240e96a9_u2}
theorem _root_.«Geo06».«CornerFiberProductBoundary».«fiberProductBoundary» : _root_.«Specs».«Geo06».«CornerFiberProductBoundary».«fiberProductBoundaryType».{v8_closure_d0233772240e96a9_u0, v8_closure_d0233772240e96a9_u1} :=
  @_root_.«Geo06».«CornerFiberProductBoundary».«fiberProductBoundary_conditional».{v8_closure_d0233772240e96a9_u0, v8_closure_d0233772240e96a9_u1}
theorem _root_.«Geo06».«CornerFiberProductBoundary».«kernelFirstChartOrientation» : _root_.«Specs».«Geo06».«CornerFiberProductBoundary».«kernelFirstChartOrientationType».{v8_closure_d0233772240e96a9_u0, v8_closure_d0233772240e96a9_u1} :=
  @_root_.«Geo06».«CornerFiberProductBoundary».«kernelFirstChartOrientation_conditional».{v8_closure_d0233772240e96a9_u0, v8_closure_d0233772240e96a9_u1}
theorem _root_.«Geo06».«CornerFiberProductBoundary».«kernelFirstFaceSign» : _root_.«Specs».«Geo06».«CornerFiberProductBoundary».«kernelFirstFaceSignType».{v8_closure_d0233772240e96a9_u0} :=
  @_root_.«Geo06».«CornerFiberProductBoundary».«kernelFirstFaceSign_conditional».{v8_closure_d0233772240e96a9_u0}
theorem _root_.«Geo06».«CornerFiberProductBoundary».«kernelFirstOrientation» : _root_.«Specs».«Geo06».«CornerFiberProductBoundary».«kernelFirstOrientationType».{v8_closure_d0233772240e96a9_u0} :=
  @_root_.«Geo06».«CornerFiberProductBoundary».«kernelFirstOrientation_conditional».{v8_closure_d0233772240e96a9_u0}
theorem _root_.«Geo06».«CornerFiberProductBoundary».«normalKernelWedge» : _root_.«Specs».«Geo06».«CornerFiberProductBoundary».«normalKernelWedgeType».{v8_closure_d0233772240e96a9_u0} :=
  @_root_.«Geo06».«CornerFiberProductBoundary».«normalKernelWedge_conditional».{v8_closure_d0233772240e96a9_u0}
theorem _root_.«Geo06».«CornerFiberProductBoundary».«orientedBoundaryDiffeomorphism» : _root_.«Specs».«Geo06».«CornerFiberProductBoundary».«orientedBoundaryDiffeomorphismType».{v8_closure_d0233772240e96a9_u0, v8_closure_d0233772240e96a9_u1} :=
  @_root_.«Geo06».«CornerFiberProductBoundary».«orientedBoundaryDiffeomorphism_conditional».{v8_closure_d0233772240e96a9_u0, v8_closure_d0233772240e96a9_u1} (@_root_.«Geo06».«CornerFiberProductFaceDeterminants».«faceDeterminantLeft».{0}) (@_root_.«Geo06».«CornerFiberProductFaceDeterminants».«faceDeterminantRight».{0}) (@_root_.«Geo06».«CornerFiberProductFaceTangent».«faceChartAt_exists».{v8_closure_d0233772240e96a9_u0}) (@_root_.«Geo06».«CornerFiberProductFaceTangent».«left_face_tangent».{v8_closure_d0233772240e96a9_u0, v8_closure_d0233772240e96a9_u0, v8_closure_d0233772240e96a9_u1}) (@_root_.«Geo06».«CornerFiberProductFaceTangent».«right_face_tangent».{v8_closure_d0233772240e96a9_u0, v8_closure_d0233772240e96a9_u0, v8_closure_d0233772240e96a9_u1})
theorem _root_.«Geo06».«CornerFiberProductBoundary».«outwardKernelLift» : _root_.«Specs».«Geo06».«CornerFiberProductBoundary».«outwardKernelLiftType».{v8_closure_d0233772240e96a9_u0, v8_closure_d0233772240e96a9_u1} :=
  @_root_.«Geo06».«CornerFiberProductBoundary».«outwardKernelLift_conditional».{v8_closure_d0233772240e96a9_u0, v8_closure_d0233772240e96a9_u1}
theorem _root_.«Geo06».«CornerFiberProductBoundary».«resolvedMatching» : _root_.«Specs».«Geo06».«CornerFiberProductBoundary».«resolvedMatchingType».{v8_closure_d0233772240e96a9_u0, v8_closure_d0233772240e96a9_u1, v8_closure_d0233772240e96a9_u2} :=
  @_root_.«Geo06».«CornerFiberProductBoundary».«resolvedMatching_conditional».{v8_closure_d0233772240e96a9_u0, v8_closure_d0233772240e96a9_u1, v8_closure_d0233772240e96a9_u2}
theorem _root_.«Geo06».«CornerFiberProductBoundary».«sliceOutwardVector» : _root_.«Specs».«Geo06».«CornerFiberProductBoundary».«sliceOutwardVectorType».{v8_closure_d0233772240e96a9_u0} :=
  @_root_.«Geo06».«CornerFiberProductBoundary».«sliceOutwardVector_conditional».{v8_closure_d0233772240e96a9_u0}
