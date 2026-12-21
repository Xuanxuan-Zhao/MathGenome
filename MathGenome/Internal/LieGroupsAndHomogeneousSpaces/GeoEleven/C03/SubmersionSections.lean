import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C03.SubmersionSections
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.RankForms
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

open Set Filter Function
open scoped ContDiff Manifold Topology

namespace GeoEleven

open Specs.GeoEleven.SubmersionSections

/-- In projection coordinates, freeze the unused source coordinates at zero. -/
theorem submersionLocalSection : @submersionLocalSectionType := by
  intro E F M N _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p hp x
  obtain ⟨_, a, b, hax, ha0, hbx, hb0, hmap, hnormal⟩ :=
    submersionNormalForm hp.1 (hp.2 x)
  let r := Module.finrank ℝ F
  let lift : RankCoordinates r (r - r) → RankCoordinates r (Module.finrank ℝ E - r) :=
    fun z => (z.1, 0)
  have hlift : ContMDiff 𝓘(ℝ, _) 𝓘(ℝ, _) ∞ lift :=
    (contDiff_fst.prodMk contDiff_const).contMDiff
  have hbase : lift (b (p x)) = a x := by
    rw [hb0, ha0]
    rfl
  let V := b.source ∩ (lift ∘ b) ⁻¹' a.target
  have hcomp := hlift.comp_contMDiffOn b.contMDiffOn
  have hV : IsOpen V :=
    hcomp.continuousOn.isOpen_inter_preimage b.open_source a.open_target
  have hpV : p x ∈ V := by
    refine ⟨hbx, ?_⟩
    change lift (b (p x)) ∈ a.target
    rw [hbase]
    exact a.map_source hax
  refine ⟨V, a.symm ∘ lift ∘ b, hV, hpV, ?_, ?_, ?_⟩
  · exact a.symm.contMDiffOn.comp' hcomp
  · change a.symm (lift (b (p x))) = x
    rw [hbase]
    exact a.left_inv hax
  · intro y hy
    have hyb : y ∈ b.source := hy.1
    have hya : lift (b y) ∈ a.target := hy.2
    have hs : a.symm (lift (b y)) ∈ a.source := a.map_target hya
    have hzero : Subsingleton (EuclideanSpace ℝ (Fin (r - r))) :=
      (Module.finrank_zero_iff (R := ℝ)).mp (by rw [finrank_euclideanSpace_fin, Nat.sub_self])
    change p (a.symm (lift (b y))) = y
    apply b.toPartialEquiv.injOn (hmap hs) hyb
    calc
      b (p (a.symm (lift (b y)))) = ((a (a.symm (lift (b y)))).1, 0) :=
        hnormal _ hs
      _ = b y := by
        have he : a (a.symm (lift (b y))) = lift (b y) := a.right_inv hya
        rw [he]
        exact Prod.ext rfl (Subsingleton.elim _ _)

/-- A section through a chosen preimage keeps nearby points in the given open set. -/
theorem submersionIsOpenMap : @submersionIsOpenMapType := by
  intro E F M N _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p hp U hU
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨V, s, hV, hxV, hs, hsx, hsec⟩ := submersionLocalSection hp x
  have hopen := hs.continuousOn.isOpen_inter_preimage hV hU
  have hxU : s (p x) ∈ U := by rwa [hsx]
  have hmem : p x ∈ V ∩ s ⁻¹' U := ⟨hxV, hxU⟩
  exact Filter.mem_of_superset (hopen.mem_nhds hmem) fun y hy =>
    ⟨s y, hy.2, hsec y hy.1⟩

/-- Local sections recover a map from its pullback on an open neighborhood of every point. -/
theorem surjectiveSubmersion_contMDiff_iff : @surjectiveSubmersion_contMDiff_iffType := by
  intro E F G M N P _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p hp hsurj g
  refine ⟨fun hg => hg.comp hp.1, ?_⟩
  intro hg y
  obtain ⟨x, rfl⟩ := hsurj y
  obtain ⟨V, s, hV, hxV, hs, _, hsec⟩ := submersionLocalSection hp x
  have hlocal := hg.comp_contMDiffOn hs
  exact (hlocal.congr (fun z hz => (congrArg g (hsec z hz)).symm)).contMDiffAt
    (hV.mem_nhds hxV)

/-- Choose a representative in each fiber and use the pullback criterion for smoothness. -/
theorem surjectiveSubmersion_descend : @surjectiveSubmersion_descendType := by
  intro E F G M N P _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p hp hsurj f hf hfiber
  let g := f ∘ surjInv hsurj
  have hg : g ∘ p = f :=
    funext fun x => hfiber _ x (surjInv_eq hsurj (p x))
  refine ⟨g, ⟨(surjectiveSubmersion_contMDiff_iff hp hsurj g).2 (hg.symm ▸ hf), hg⟩, ?_⟩
  intro g' hg'
  funext y
  obtain ⟨x, rfl⟩ := hsurj y
  exact congrFun (hg'.2.trans hg.symm) x

/-- The derivative of the parameterized map is the product with the identity derivative. -/
theorem submersionProdId : @submersionProdIdType := by
  intro E F G M N P _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p hp
  have hid : ContMDiff 𝓘(ℝ, G) 𝓘(ℝ, G) ∞ (id : P → P) := contMDiff_id
  refine ⟨⟨hp.1.prodMap hid, ?_⟩, ?_⟩
  · intro z
    rw [mfderiv_prodMap (hp.1.mdifferentiableAt (by simp)) (hid.mdifferentiableAt (by simp)),
      mfderiv_id]
    intro w
    obtain ⟨v, hv⟩ := hp.2 z.1 w.1
    exact ⟨(v, w.2), Prod.ext hv rfl⟩
  · intro hsurj z
    obtain ⟨x, hx⟩ := hsurj z.1
    exact ⟨(x, z.2), Prod.ext hx rfl⟩

end GeoEleven
