import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.BasedFibreRestriction
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch03.SubmanifoldRestrictions
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Foundations.Products

set_option autoImplicit false

namespace Geo0702.Holonomy.BasedFibreRestriction

open Set Filter
open SmoothManifolds.ModelData SmoothManifolds.AtlasData
  SmoothManifolds.MapData SmoothManifolds.MapClassData SmoothManifolds.VectorFieldData

open SmoothManifolds (manifoldContDiff_comp manifoldContDiff_restrict_open
  exists_openSubset_smoothManifold openSubsetAtlas_isContDiffAtlas manifoldContDiff_id
  subset_maximalExtension)

universe u

private theorem smooth_into_open {n m : ℕ} {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set (ModelChart n .euclidean X)} {B : Set (ModelChart m .euclidean Y)}
    {V : Set Y} (hV : IsOpen V) (f : X → V)
    (hf : ManifoldSmooth A B (fun x => (f x).val)) :
    ManifoldSmooth A (openSubsetAtlas B V hV) f := by
  intro x
  refine ⟨Topology.IsInducing.subtypeVal.continuousAt_iff.mpr (hf x).1, ?_⟩
  rintro c hc _ ⟨hne, d, hd, rfl⟩ hx hfx
  exact (hf x).2 c hc d hd hx (by simpa only [OpenPartialHomeomorph.subtypeRestr_source,
    mem_preimage] using hfx)

private theorem openMap_of_localDiffeomorphism
    {n m : ℕ} {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {S : SmoothManifold n .euclidean X} {T : SmoothManifold m .euclidean Y}
    {f : X → Y} (hf : IsLocalDiffeomorphism S T f) : IsOpenMap f := by
  apply IsLocalHomeomorph.isOpenMap
  apply isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr
  intro x
  obtain ⟨U, V, hU, hV, hx, _, e, he⟩ := hf.2 x
  refine ⟨U, hU.mem_nhds hx, ?_⟩
  have hh : U.domRestrict f = Subtype.val ∘ e.toHomeomorph := funext fun y => (he y).symm
  rw [hh]
  exact hV.isOpenEmbedding_subtypeVal.comp e.toHomeomorph.isOpenEmbedding

theorem restrictLocalDiffeomorphism :
    Specs.Geo0702.Holonomy.BasedFibreRestriction.RestrictLocalDiffeomorphism.{u} := by
  intro n k' k N M Q' Q _ _ _ _ T S R' R π q' q f hπ hq' _ _ _ hf hcomm
    x F' F hi' hi hMaps
  let L' : Set Q' := q' ⁻¹' {x}
  let L : Set Q := q ⁻¹' {π x}
  let fF : L' → L := fun y => ⟨f y.val, hMaps y.property⟩
  change IsLocalDiffeomorphism F' F fF ∧ IsOpenMap fF
  suffices hlocal : IsLocalDiffeomorphism F' F fF from
    ⟨hlocal, openMap_of_localDiffeomorphism hlocal⟩
  have hq'c : Continuous q' := continuous_iff_continuousAt.mpr fun y => (hq' y).1
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun y => (hf.1 y).1
  have hfcF : Continuous fF := (hfc.comp continuous_subtype_val).subtype_mk _
  have hFsmooth : IsSmoothMap F' F fF :=
    SmoothManifolds.SubmanifoldRestrictions.lift_through_immersion F' R F Subtype.val fF hi.1 hi.2.2.1
      hfcF (manifoldContDiff_comp ⊤ _ _ _ R'.smoothStructure.property.1.1
        Subtype.val f hi'.1 hf.1)
  refine ⟨hFsmooth, ?_⟩
  intro p
  obtain ⟨U, V, hU, hV, hpU, _, d, hd⟩ := hf.2 p.val
  obtain ⟨W, hW, hxW, hinj⟩ := hπ.1.isLocalHomeomorph.isLocallyInjective x
  let U₀ : Set L' := Subtype.val ⁻¹' U
  have hU₀ : IsOpen U₀ := hU.preimage continuous_subtype_val
  let g : V → Q' := fun y => (d.toEquiv.symm y).val
  have hg : Continuous g := continuous_subtype_val.comp d.toHomeomorph.symm.continuous
  have hfg (y : V) : f (g y) = y.val :=
    (hd (d.toEquiv.symm y)).symm.trans (congrArg Subtype.val (d.toEquiv.apply_symm_apply y))
  -- Shrink the target to where the inverse stays over the chosen sheet.
  let V₁ : Set V := (q' ∘ g) ⁻¹' W
  let V₀ : Set L := Subtype.val ⁻¹' ((Subtype.val : V → Q) '' V₁)
  have hV₀ : IsOpen V₀ :=
    (hV.isOpenEmbedding_subtypeVal.isOpenMap V₁ (hW.preimage (hq'c.comp hg))).preimage
      continuous_subtype_val
  let j (y : V₀) : V :=
    ⟨y.val.val, by
      obtain ⟨z, _, hz⟩ := y.property
      exact hz ▸ z.property⟩
  have hj (y : V₀) : q' (g (j y)) ∈ W := by
    obtain ⟨z, hz, he⟩ := y.property
    have hjz : j y = z := Subtype.ext he.symm
    rw [hjz]
    exact hz
  have hqg (y : V₀) : q' (g (j y)) = x := by
    apply hinj (hj y) hxW
    calc
      π (q' (g (j y))) = q (f (g (j y))) := (congrFun hcomm _).symm
      _ = q y.val.val := congrArg q (hfg (j y))
      _ = π x := y.val.property
  have hforward (y : U₀) : fF y.val ∈ V₀ := by
    let z : U := ⟨y.val.val, y.property⟩
    refine ⟨d.toEquiv z, ?_, hd z⟩
    change q' (d.toEquiv.symm (d.toEquiv z)).val ∈ W
    rw [d.toEquiv.symm_apply_apply]
    exact (show q' z.val = x from y.val.property).symm ▸ hxW
  let e : U₀ ≃ V₀ :=
    { toFun := fun y => ⟨fF y.val, hforward y⟩
      invFun := fun y => ⟨⟨g (j y), hqg y⟩, (d.toEquiv.symm (j y)).property⟩
      left_inv := by
        intro y
        have hjy : j ⟨fF y.val, hforward y⟩ = d.toEquiv ⟨y.val.val, y.property⟩ :=
          Subtype.ext (hd (⟨y.val.val, y.property⟩ : U)).symm
        apply Subtype.ext
        apply Subtype.ext
        change g (j ⟨fF y.val, hforward y⟩) = y.val.val
        rw [hjy]
        exact congrArg Subtype.val (d.toEquiv.symm_apply_apply ⟨y.val.val, y.property⟩)
      right_inv := by
        intro y
        apply Subtype.ext
        apply Subtype.ext
        exact hfg (j y) }
  have hforwardSmooth :
      ManifoldSmooth (openSubsetAtlas F'.smoothStructure.val U₀ hU₀)
        (openSubsetAtlas F.smoothStructure.val V₀ hV₀) e :=
    smooth_into_open hV₀ e
      ((manifoldContDiff_restrict_open ⊤ _ _ fF U₀ hU₀).mp (fun y _ => hFsmooth y))
  obtain ⟨B, _, hB, hinc⟩ := exists_openSubset_smoothManifold F V₀ hV₀
  have hjSmooth : ManifoldSmooth B.smoothStructure.val
      (openSubsetAtlas R.smoothStructure.val V hV) j :=
    smooth_into_open hV j (manifoldContDiff_comp ⊤ _ _ _
      F.smoothStructure.property.1.1 Subtype.val Subtype.val hinc hi.1)
  have hgSmooth : ManifoldSmooth (openSubsetAtlas R.smoothStructure.val V hV)
      R'.smoothStructure.val g :=
    manifoldContDiff_comp ⊤ _ _ _
      (openSubsetAtlas_isContDiffAtlas ⊤ _ R'.smoothStructure.property.1 U hU).1
      d.toEquiv.symm Subtype.val d.contDiff_invFun
      ((manifoldContDiff_restrict_open ⊤ _ _ id U hU).mp
        (fun y _ => manifoldContDiff_id ⊤ _ R'.smoothStructure.property.1 y))
  have hbackAmbient : IsSmoothMap B R' (g ∘ j) :=
    manifoldContDiff_comp ⊤ _ _ _
      (openSubsetAtlas_isContDiffAtlas ⊤ _ R.smoothStructure.property.1 V hV).1
      j g hjSmooth hgSmooth
  have hbackContinuous : Continuous (fun y : V₀ => (e.symm y).val) := by
    have hjc : Continuous j := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    exact (hg.comp hjc).subtype_mk _
  -- Recover the smooth fibre-valued inverse from its ambient composite.
  have hbackLift : IsSmoothMap B F' (fun y : V₀ => (e.symm y).val) :=
    SmoothManifolds.SubmanifoldRestrictions.lift_through_immersion B R' F' Subtype.val _
      hi'.1 hi'.2.2.1 hbackContinuous hbackAmbient
  have hbackSmooth :
      ManifoldSmooth (openSubsetAtlas F.smoothStructure.val V₀ hV₀)
        (openSubsetAtlas F'.smoothStructure.val U₀ hU₀) e.symm := by
    apply smooth_into_open hU₀ e.symm
    intro y
    refine ⟨(hbackLift y).1, ?_⟩
    intro c hc
    exact (hbackLift y).2 c (hB.symm ▸ subset_maximalExtension
      (openSubsetAtlas_isContDiffAtlas ⊤ _ F.smoothStructure.property.1 V₀ hV₀) hc)
  exact ⟨U₀, V₀, hU₀, hV₀, hpU, hforward ⟨p, hpU⟩,
    ⟨e, hforwardSmooth, hbackSmooth⟩, fun _ => rfl⟩

end Geo0702.Holonomy.BasedFibreRestriction
