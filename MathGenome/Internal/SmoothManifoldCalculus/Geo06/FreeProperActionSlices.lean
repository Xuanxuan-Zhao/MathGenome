import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.FreeProperActionSlices
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.OpenSubmanifoldsAndProducts
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch08.FreeProperSlices

namespace Geo06.FreeProperActionSlices

open SmoothManifolds (ModelKind)
open SmoothManifolds.AtlasData SmoothManifolds.MapData SmoothManifolds.TangentData
  SmoothManifolds.DifferentialData SmoothManifolds.FreeProperSliceData
open Specs.Geo06.FreeProperActionSlices
open Set

universe u

theorem smoothLieAction_of_products : smoothLieAction_of_productsType.{u} := by
  intro d n a b c e G M _ _ _ _ A B P Q hA hB hP hQ hmul hinv hact
  obtain ⟨AG, AG', hAG, hGA, hAG', hG'A, C, P', _, hP', _, hprodP⟩ :=
    Geo06.OpenSubmanifoldsAndProducts.exists_product_boundaryless.{u,u,u} A A hA hA
  obtain ⟨BG, BM, hBG, hGB, hBM, hMB, D, Q', _, hQ', _, hprodQ⟩ :=
    Geo06.OpenSubmanifoldsAndProducts.exists_product_boundaryless.{u,u,u} A B hA hB
  have hPP : IsSmoothMap P' P id := (hP.2.2 P' id).mpr ⟨hprodP.1, hprodP.2.1⟩
  have hQQ : IsSmoothMap Q' Q id := (hQ.2.2 Q' id).mpr ⟨hprodQ.1, hprodQ.2.1⟩
  exact ⟨{
    group_boundary := hA
    space_boundary := hB
    groupProduct := ⟨AG, AG', hAG, hGA, hAG', hG'A, C, P', hP'⟩
    actionProduct := ⟨BG, BM, hBG, hGB, hBM, hMB, D, Q', hQ'⟩
    smooth_mul := SmoothManifolds.FreeProperSlices.smooth_comp hPP hmul
    smooth_inv := hinv
    smooth_action := SmoothManifolds.FreeProperSlices.smooth_comp hQQ hact
  }⟩

/-- Restricting a chart to an open subspace leaves its coordinate germs
unchanged under pullback by the inclusion. -/
private theorem openInclusion_differential {n : ℕ} {b : ModelKind}
    {M : Type u} [TopologicalSpace M] (B : SmoothManifold n b M)
    {U : Set M} (hU : IsOpen U) (R : SmoothManifold n b U)
    (hR : R.smoothStructure.val = SmoothManifolds.AtlasData.maximalExtension (⊤ : ℕ∞)
      (openSubsetAtlas B.smoothStructure.val U hU)) :
    IsSmoothMap R B Subtype.val ∧
      ∀ x : U, ∃ E : TangentSpace R x ≃ₗ[ℝ] TangentSpace B x.val,
        IsDifferential R B Subtype.val x E.toLinearMap := by
  obtain ⟨R', _, hR', hinc'⟩ := SmoothManifolds.exists_openSubset_smoothManifold B U hU
  have hinc : IsSmoothMap R B Subtype.val := by
    have hs : R.smoothStructure.val = R'.smoothStructure.val := hR.trans hR'.symm
    unfold IsSmoothMap
    rw [hs]
    exact hinc'
  refine ⟨hinc, fun x => ?_⟩
  obtain ⟨c, hc, hx⟩ := B.smoothStructure.property.1.1 x.val
  let c' := c.subtypeRestr (s := ⟨U, hU⟩) ⟨x⟩
  have hc' : c' ∈ R.smoothStructure.val := by
    rw [hR]
    exact SmoothManifolds.subset_maximalExtension
      (SmoothManifolds.openSubsetAtlas_isContDiffAtlas _ _ B.smoothStructure.property.1 U hU)
      ⟨⟨x⟩, c, hc, rfl⟩
  have hx' : x ∈ c'.source := by
    simpa [c'] using hx
  obtain ⟨g, _, E, hg, hE, _, _⟩ :=
    SmoothManifolds.coordinate_tangent_model R x c' hc' hx'
  obtain ⟨h, _, F, hh, hF, _, _⟩ :=
    SmoothManifolds.coordinate_tangent_model B x.val c hc hx
  obtain ⟨L, hL, _⟩ := SmoothManifolds.differential_exists R B Subtype.val hinc x
  have heq (v : TangentSpace R x) : F (L v) = E v := by
    funext i
    rw [hF, hE]
    exact hL v (h i) (g i) (fun y => (c y).val i) (hh i).symm (hg i).symm
  refine ⟨E.trans F.symm, ?_⟩
  have hmap : (E.trans F.symm).toLinearMap = L := by
    apply LinearMap.ext
    intro v
    apply F.injective
    change F (F.symm (E v)) = F (L v)
    rw [F.apply_symm_apply, heq]
  rwa [hmap]

private theorem constant_differential {m n : ℕ} {a b : ModelKind}
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (A : SmoothManifold m a X) (B : SmoothManifold n b Y) (x : X) (y : Y) :
    IsDifferential A B (fun _ => y) x 0 := by
  intro v g k r _ hk
  have hk' : k = algebraMap ℝ (SmoothGerm A x) (r y) := by
    apply Subtype.ext
    exact hk.symm
  change (0 : ℝ) = v.val k
  rw [hk', SmoothManifolds.derivation_kills_constants]

/-- Differentiate the actual action product and identify its two axes with
the orbit map and the slice inclusion. -/
private theorem slice_tangent_complement {d n : ℕ} {a b : ModelKind} {G M : Type u}
    [TopologicalSpace G] [TopologicalSpace M] [Group G] [MulAction G M]
    {A : SmoothManifold d a G} {B : SmoothManifold n b M}
    (H : SmoothLieAction A B) (p : M) (S : GlobalSlice A B p)
    (L : TangentSpace A (1 : G) →ₗ[ℝ] TangentSpace B ((1 : G) • p))
    (hL : ∀ K, IsDifferential A B (fun g : G => g • p) 1 K → K = L) :
    ∃ J : TangentSpace S.slice (⟨p, S.contains⟩ : S.carrier) →ₗ[ℝ]
        TangentSpace B ((1 : G) • p),
      IsDifferential S.slice B (fun s : S.carrier => (1 : G) • s.val)
        ⟨p, S.contains⟩ J ∧
      IsCompl (LinearMap.range L) (LinearMap.range J) := by
  let s : S.carrier := ⟨p, S.contains⟩
  let z : G × S.carrier := (1, s)
  let P := S.product.manifold
  let f : G × S.carrier → M := fun q => q.1 • q.2.val
  obtain ⟨hinc, hincDiff⟩ :=
    openInclusion_differential B S.saturated_open S.neighborhood S.neighborhood_atlas
  have hf : IsSmoothMap P B f :=
    SmoothManifolds.FreeProperSlices.smooth_restricted_action H S.carrier S.slice
      S.product S.embedding.1
  obtain ⟨D, hD⟩ : ∃ D : TangentSpace P z ≃ₗ[ℝ] TangentSpace B (f z),
      IsDifferential P B f z D.toLinearMap := by
    have ha : Subtype.val ∘ S.trivialization.toEquiv = f := funext S.action_eq
    rw [← ha]
    obtain ⟨I, hI⟩ := hincDiff (S.trivialization.toEquiv z)
    obtain ⟨T, hT⟩ :=
      SmoothManifolds.differential_diffeomorph P S.neighborhood S.trivialization z
    exact ⟨T.trans I, SmoothManifolds.differential_comp P S.neighborhood B
      S.trivialization.toEquiv Subtype.val S.trivialization.contDiff_toFun hinc z
      T.toLinearMap I.toLinearMap hT hI⟩
  obtain ⟨_, _, hprod⟩ := SmoothManifolds.differential_product S.product.left
    S.product.right S.product.coordinates P S.product.atlas_eq
  obtain ⟨E, hfst, hsnd⟩ := hprod z
  let Dl : Diffeomorph A.smoothStructure.val S.product.left.smoothStructure.val :=
    ⟨Equiv.refl G, S.product.left_to, S.product.left_from⟩
  let Dr : Diffeomorph S.slice.smoothStructure.val S.product.right.smoothStructure.val :=
    ⟨Equiv.refl S.carrier, S.product.right_to, S.product.right_from⟩
  obtain ⟨El, hEl⟩ := SmoothManifolds.differential_diffeomorph A S.product.left Dl (1 : G)
  obtain ⟨Er, hEr⟩ := SmoothManifolds.differential_diffeomorph S.slice S.product.right Dr s
  let left : G → G × S.carrier := fun g => (g, s)
  let right : S.carrier → G × S.carrier := fun t => (1, t)
  obtain ⟨hleft, hleft_pair⟩ := SmoothManifolds.differential_pair S.product.left
    S.product.right A S.product.coordinates P S.product.atlas_eq
    id (fun _ : G => s) S.product.left_to
    (SmoothManifolds.FreeProperSlices.smooth_const A S.product.right s)
  obtain ⟨hright, hright_pair⟩ := SmoothManifolds.differential_pair S.product.left
    S.product.right S.slice S.product.coordinates P S.product.atlas_eq
    (fun _ : S.carrier => (1 : G)) id
    (SmoothManifolds.FreeProperSlices.smooth_const S.slice S.product.left 1) S.product.right_to
  obtain ⟨Kl, hKl, _⟩ := SmoothManifolds.differential_exists A P left hleft (1 : G)
  obtain ⟨Kr, hKr, _⟩ := SmoothManifolds.differential_exists S.slice P right hright s
  have hEl' : IsDifferential A S.product.left id (1 : G) El.toLinearMap := hEl
  have hEr' : IsDifferential S.slice S.product.right id s Er.toLinearMap := hEr
  have hl := hleft_pair (1 : G) El.toLinearMap 0 Kl E hEl'
    (constant_differential A S.product.right 1 s) hKl hfst hsnd
  have hr := hright_pair s 0 Er.toLinearMap Kr E
    (constant_differential S.slice S.product.left s 1) hEr' hKr hfst hsnd
  let J := D.toLinearMap.comp Kr
  have hJ : IsDifferential S.slice B (fun t : S.carrier => (1 : G) • t.val) s J :=
    SmoothManifolds.differential_comp S.slice P B right f hright hf s Kr D.toLinearMap hKr hD
  have hLo : D.toLinearMap.comp Kl = L :=
    hL _ (SmoothManifolds.differential_comp A P B left f hleft hf 1 Kl D.toLinearMap hKl hD)
  let F : (TangentSpace A (1 : G) × TangentSpace S.slice s) ≃ₗ[ℝ] TangentSpace B (f z) :=
    (El.prodCongr Er).trans (E.symm.trans D)
  have hl' : F.toLinearMap.comp (LinearMap.inl ℝ _ _) = L := by
    rw [← hLo]
    apply LinearMap.ext
    intro v
    change D (E.symm (El v, Er 0)) = D (Kl v)
    have hv : E (Kl v) = (El v, 0) := DFunLike.congr_fun hl v
    simp only [map_zero]
    exact (congrArg (fun w => D (E.symm w)) hv.symm).trans
      (congrArg D (E.symm_apply_apply _))
  have hr' : F.toLinearMap.comp (LinearMap.inr ℝ _ _) = J := by
    apply LinearMap.ext
    intro v
    change D (E.symm (El 0, Er v)) = D (Kr v)
    have hv : E (Kr v) = (0, Er v) := DFunLike.congr_fun hr v
    simp only [map_zero]
    exact (congrArg (fun w => D (E.symm w)) hv.symm).trans
      (congrArg D (E.symm_apply_apply _))
  refine ⟨J, hJ, ?_⟩
  rw [← hl', ← hr', LinearMap.range_comp, LinearMap.range_comp]
  exact Submodule.isCompl_map F LinearMap.isCompl_range_inl_inr

theorem free_proper_slices : free_proper_slicesType.{u} := by
  intro d n a b G M _ _ _ _ _ A B H hfree hproper
  obtain ⟨horbit, hdim, hslices⟩ :=
    SmoothManifolds.FreeProperSlices.free_proper_slices A B H hfree hproper
  refine ⟨hdim, fun p => ?_⟩
  obtain ⟨L, hL, hinj, huniq⟩ := horbit p
  obtain ⟨S⟩ := hslices p
  exact ⟨L, hL, hinj, huniq, S, slice_tangent_complement H p S L huniq⟩

end Geo06.FreeProperActionSlices
