import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.CartierFlatModuleCycles
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ChowCycleGroups
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierRestrictionStalks
import Batteries.Tactic.OpenPrivate
import Mathlib.RingTheory.LocalRing.Length

open AlgebraicGeometry CategoryTheory TopologicalSpace Topology Order
open scoped AlgebraicGeometry TensorProduct

universe u

namespace SchemeFoundations.CartierFlatModuleCycles

open ChowCycleSpecs CartierFlatModuleCycleSpecs CartierRestrictionStalkSpecs
open ChowCycleGroups (flatInverseImagePure moduleSupportClosed moduleCycleCoefficient
  closedModuleSupport negativeCycles)
open CartierRestrictionStalks (pullbackStalkTensor coherentPullback reducedClosureIdealOnChart
  closedSubschemeStalkLength)

open private quotientStalkAlgEquiv from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierRestrictionStalks
open private coherent_isQuasicoherent from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CoherentModules
open private flat_inverseImage_generic pointDim_closedImmersion eq_of_generic_specializes
  mem_genericPoints_of_specializes pointDim_residue_trdeg from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ChowCycleGroups

noncomputable section

set_option linter.style.haveILetI false

variable {X Y : Scheme.{u}}

private theorem support_pullback [IsLocallyNoetherian Y] (f : X ⟶ Y) [Flat f]
    (F : Y.Modules) (hF : IsCoherent F) :
    moduleSupport ((Scheme.Modules.pullback f).obj F) = f ⁻¹' moduleSupport F := by
  haveI := coherent_isQuasicoherent hF
  ext x
  let A := Y.presheaf.stalk (f x)
  let B := X.presheaf.stalk x
  letI : Algebra A B := (f.stalkMap x).hom.toAlgebra
  haveI : Module.Flat A B := Flat.stalkMap f x
  haveI : IsLocalHom (algebraMap A B) := f.toLRSHom.prop x
  haveI : Module.FaithfullyFlat A B := Module.FaithfullyFlat.of_flat_of_isLocalHom
  obtain ⟨iso⟩ := pullbackStalkTensor f F x
  exact iso.toEquiv.nontrivial_congr.trans
    (Module.FaithfullyFlat.nontrivial_tensorProduct_iff_right A B)

private theorem affine_comap_ofIdealTop [IsAffine X] [IsAffine Y]
    (f : X ⟶ Y) (J : Ideal Γ(Y, ⊤)) :
    (Scheme.IdealSheafData.ofIdealTop J).comap f =
      Scheme.IdealSheafData.ofIdealTop (J.map f.appTop.hom) := by
  let E (W : Scheme.{u}) [IsAffine W] :=
    (Scheme.IdealSheafData.equivOfIsAffine (X := W)).toOrderIso
  have h (K : X.IdealSheafData) :
      (Scheme.IdealSheafData.ofIdealTop J).comap f ≤ K ↔
        Scheme.IdealSheafData.ofIdealTop (J.map f.appTop.hom) ≤ K := by
    rw [← Scheme.IdealSheafData.le_map_iff_comap_le, Scheme.IdealSheafData.map,
      Scheme.ker_of_isAffine]
    conv_rhs => rw [← K.ker_subschemeι, Scheme.ker_of_isAffine]
    change (E Y).symm J ≤ (E Y).symm (RingHom.ker (K.subschemeι ≫ f).appTop.hom) ↔
      (E X).symm (J.map f.appTop.hom) ≤ (E X).symm (RingHom.ker K.subschemeι.appTop.hom)
    rw [(E Y).symm.le_iff_le, (E X).symm.le_iff_le, Scheme.Hom.comp_appTop,
      CommRingCat.hom_comp, ← RingHom.comap_ker, Ideal.map_le_iff_le_comap]
  exact le_antisymm ((h _).mpr le_rfl) ((h _).mp le_rfl)

set_option backward.isDefEq.respectTransparency false in
private theorem comap_open_ofIdealTop (I : X.IdealSheafData) (U : X.affineOpens) :
    I.comap U.1.ι = Scheme.IdealSheafData.ofIdealTop ((I.ideal U).map U.1.topIso.inv.hom) := by
  let E := Scheme.IdealSheafData.equivOfIsAffine (X := U.1.toScheme)
  apply E.injective
  change E (I.comap U.1.ι) = E (E.symm ((I.ideal U).map U.1.topIso.inv.hom))
  rw [E.apply_symm_apply]
  change (I.comap U.1.ι).ideal ⟨⊤, isAffineOpen_top _⟩ = _
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion, Scheme.Opens.ι_appIso, Iso.refl_inv]
  let V : X.affineOpens := ⟨U.1.ι ''ᵁ ⊤, (isAffineOpen_top _).image_of_isOpenImmersion _⟩
  change (I.ideal V).comap (RingHom.id _) = (I.ideal U).map U.1.topIso.inv.hom
  rw [Ideal.comap_id]
  exact (I.map_ideal' (U := V) (V := U) (eqToHom U.1.ι_image_top).op).symm

set_option backward.isDefEq.respectTransparency false in
private theorem chartIdeal_comap (I : Y.IdealSheafData) (f : X ⟶ Y) (U : Y.affineOpens)
    (V : X.affineOpens) (hVU : V.1 ≤ f ⁻¹ᵁ U.1) :
    (I.comap f).ideal V = (I.ideal U).map (f.appLE U.1 V.1 hVU).hom := by
  let E := Scheme.IdealSheafData.equivOfIsAffine (X := V.1.toScheme)
  have eq := congrArg (I.comap ·) (f.resLE_comp_ι hVU)
  rw [Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp,
    comap_open_ofIdealTop I U, comap_open_ofIdealTop (I.comap f) V,
    affine_comap_ofIdealTop] at eq
  have h := congrArg (fun J => (E J).map V.1.topIso.hom.hom) eq
  change ((E (E.symm _)).map _) = ((E (E.symm _)).map _) at h
  simp only [E.apply_symm_apply, Ideal.map_map, ← CommRingCat.hom_comp,
    Category.assoc, Iso.inv_hom_id, CommRingCat.hom_id, Ideal.map_id] at h
  have hg : (f.resLE U.1 V.1 hVU).appTop ≫ V.1.topIso.hom =
      U.1.topIso.hom ≫ f.appLE U.1 V.1 hVU :=
    (arrowResLEAppIso f U.1 V.1 hVU).hom.w.symm
  rw [hg, Iso.inv_hom_id_assoc] at h
  exact h.symm

set_option backward.isDefEq.respectTransparency false in
private theorem chartIdealStalk_inverseImageClosure (f : X ⟶ Y) (U : Y.affineOpens)
    (V : X.affineOpens) (hVU : V.1 ≤ f ⁻¹ᵁ U.1) (x : V.1) :
    chartIdealStalk (inverseImageClosure f (f x.1)) V x =
      (IsLocalRing.maximalIdeal (Y.presheaf.stalk (f x.1))).map (f.stalkMap x.1).hom := by
  let y : U.1 := ⟨f x.1, hVU x.2⟩
  let P := (U.2.primeIdealOf y).asIdeal
  letI := Y.presheaf.algebra_section_stalk y
  haveI : IsLocalization.AtPrime (Y.presheaf.stalk y.1) P := U.2.isLocalization_stalk y
  have hP : P.map (Y.presheaf.germ U.1 y.1 y.2).hom =
      IsLocalRing.maximalIdeal (Y.presheaf.stalk (f x.1)) :=
    IsLocalization.AtPrime.map_eq_maximalIdeal P _
  rw [← hP]
  change (((reducedClosureIdeal y.1).comap f).ideal V).map
      (X.presheaf.germ V.1 x.1 x.2).hom = _
  rw [chartIdeal_comap _ f U V hVU, reducedClosureIdealOnChart U y,
    Ideal.map_map, Ideal.map_map, ← CommRingCat.hom_comp, ← CommRingCat.hom_comp,
    f.germ_stalkMap]
  congr 2
  unfold Scheme.Hom.appLE
  rw [Category.assoc, X.presheaf.germ_res]

private theorem exists_chart_inverseImageClosure (f : X ⟶ Y) (x : X) :
    ∃ (V : X.affineOpens) (hx : x ∈ V.1),
      chartIdealStalk (inverseImageClosure f (f x)) V ⟨x, hx⟩ =
        (IsLocalRing.maximalIdeal (Y.presheaf.stalk (f x))).map (f.stalkMap x).hom := by
  obtain ⟨U, hU, hy, _⟩ := exists_isAffineOpen_mem_and_subset
    (TopologicalSpace.Opens.mem_top (f x))
  obtain ⟨V, hV, hx, hVU⟩ := exists_isAffineOpen_mem_and_subset
    (show x ∈ f ⁻¹ᵁ U from hy)
  exact ⟨⟨V, hV⟩, hx, chartIdealStalk_inverseImageClosure f ⟨U, hU⟩ ⟨V, hV⟩ hVU ⟨x, hx⟩⟩

/-- At a generic point of the inverse image of a reduced point closure, the local
ring of the inverse image is the local ring of the fibre over that point. -/
theorem inverseImageGenericStalkQuotient (f : X ⟶ Y) [Flat f] (y : Y)
    (z : (inverseImageClosure f y).subscheme)
    (hz : z ∈ genericPoints (inverseImageClosure f y).subscheme) :
    let I := inverseImageClosure f y
    let x := I.subschemeι z
    letI := (I.subschemeι.stalkMap z).hom.toAlgebra
    Nonempty (((X.presheaf.stalk x) ⧸
      (IsLocalRing.maximalIdeal (Y.presheaf.stalk (f x))).map (f.stalkMap x).hom)
        ≃ₐ[X.presheaf.stalk x] I.subscheme.presheaf.stalk z) := by
  let I := inverseImageClosure f y
  let x := I.subschemeι z
  letI := (I.subschemeι.stalkMap z).hom.toAlgebra
  obtain ⟨V, hx, hV⟩ := exists_chart_inverseImageClosure f x
  have hi : I = inverseImageClosure f (f x) :=
    congrArg (inverseImageClosure f) (flat_inverseImage_generic f y z hz).symm
  have hJ : chartIdealStalk I V ⟨x, hx⟩ =
      (IsLocalRing.maximalIdeal (Y.presheaf.stalk (f x))).map (f.stalkMap x).hom := by
    rw [hi]
    exact hV
  change Nonempty (((X.presheaf.stalk x) ⧸ _) ≃ₐ[X.presheaf.stalk x] I.subscheme.presheaf.stalk z)
  rw [← hJ]
  exact ⟨quotientStalkAlgEquiv I z V hx⟩

private theorem inverseImageClosureStalkLength (f : X ⟶ Y) (x : X) :
    Module.length (X.presheaf.stalk x)
      (ModuleStalk (closedModule (inverseImageClosure f (f x)).subschemeι) x) =
    Module.length (X.presheaf.stalk x) ((X.presheaf.stalk x) ⧸
      (IsLocalRing.maximalIdeal (Y.presheaf.stalk (f x))).map (f.stalkMap x).hom) := by
  obtain ⟨V, hx, hV⟩ := exists_chart_inverseImageClosure f x
  rw [(closedSubschemeStalkLength (inverseImageClosure f (f x)) V ⟨x, hx⟩).1, hV]

private theorem pullbackStalkLength [IsLocallyNoetherian Y] (f : X ⟶ Y) [Flat f]
    (F : Y.Modules) (hF : IsCoherent F) (x : X) :
    Module.length (X.presheaf.stalk x) (ModuleStalk ((Scheme.Modules.pullback f).obj F) x) =
      Module.length (Y.presheaf.stalk (f x)) (ModuleStalk F (f x)) *
      Module.length (X.presheaf.stalk x)
        (ModuleStalk (closedModule (inverseImageClosure f (f x)).subschemeι) x) := by
  haveI := coherent_isQuasicoherent hF
  let A := Y.presheaf.stalk (f x)
  let B := X.presheaf.stalk x
  letI : Algebra A B := (f.stalkMap x).hom.toAlgebra
  haveI : Module.Flat A B := Flat.stalkMap f x
  haveI : IsLocalHom (algebraMap A B) := f.toLRSHom.prop x
  obtain ⟨iso⟩ := pullbackStalkTensor f F x
  rw [iso.length_eq, IsLocalRing.length_baseChange, inverseImageClosureStalkLength]
  rfl

private theorem exists_generic_specializes {T : Type*} [TopologicalSpace T] [QuasiSober T] (x : T) :
    ∃ y ∈ genericPoints T, y ⤳ x := by
  let C : irreducibleComponents T :=
    ⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x⟩
  let y := genericPoints.ofComponent C
  exact ⟨y, y.2, (genericPoints.isGenericPoint_ofComponent C).specializes mem_irreducibleComponent⟩

private theorem range_inverseImageClosure (f : X ⟶ Y) (y : Y) :
    Set.range (inverseImageClosure f y).subschemeι = f ⁻¹' closure ({y} : Set Y) := by
  rw [Scheme.IdealSheafData.range_subschemeι]
  change (((reducedClosureIdeal y).comap f).support : Set X) = _
  rw [Scheme.IdealSheafData.support_comap]
  exact congrArg (f ⁻¹' ·) (Scheme.IdealSheafData.coe_support_vanishingIdeal _)

private theorem genericPointsIn_range {Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i] :
    genericPointsIn (Set.range i) = i '' genericPoints Z := by
  haveI : QuasiSober (Set.range i) := i.isClosedEmbedding.isClosed_range.isClosedEmbedding_subtypeVal.quasiSober
  ext x
  constructor
  · rintro ⟨⟨_, ⟨z, rfl⟩⟩, h, rfl⟩
    refine ⟨z, mem_genericPoints_of_specializes (fun w hw => ?_), rfl⟩
    let w' : Set.range i := ⟨i w, Set.mem_range_self w⟩
    exact i.isClosedEmbedding.injective (congrArg Subtype.val
      (eq_of_generic_specializes (y := w') h (IsInducing.subtypeVal.specializes_iff.mp
        (hw.map i.continuous))))
  · rintro ⟨z, hz, rfl⟩
    refine ⟨⟨i z, Set.mem_range_self z⟩, mem_genericPoints_of_specializes ?_, rfl⟩
    rintro ⟨_, ⟨w, rfl⟩⟩ hw
    have h : i w ⤳ i z := IsInducing.subtypeVal.specializes_iff.mpr hw
    rw [eq_of_generic_specializes hz (i.isClosedEmbedding.isInducing.specializes_iff.mp h)]

private theorem genericPointsIn_iff {s : Set X} (hs : IsClosed s) (x : X) :
    x ∈ genericPointsIn s ↔ x ∈ s ∧ ∀ y ∈ s, y ⤳ x → y = x := by
  haveI : QuasiSober s := hs.isClosedEmbedding_subtypeVal.quasiSober
  constructor
  · rintro ⟨⟨x, hx⟩, h, rfl⟩
    exact ⟨hx, fun y hy hsp => congrArg Subtype.val
      (eq_of_generic_specializes (y := ⟨y, hy⟩) h (IsInducing.subtypeVal.specializes_iff.mp hsp))⟩
  · rintro ⟨hx, h⟩
    exact ⟨⟨x, hx⟩, mem_genericPoints_of_specializes (fun y hsp =>
      Subtype.ext (h y y.2 (IsInducing.subtypeVal.specializes_iff.mpr hsp))), rfl⟩

private theorem pointDim_le_of_mem_closed {s : Set X} (hs : IsClosed s) {x : X} (hx : x ∈ s) :
    pointDim x ≤ topologicalKrullDim s :=
  (IsEmbedding.inclusion (closure_minimal (Set.singleton_subset_iff.mpr hx) hs)).isInducing.topologicalKrullDim_le

attribute [local instance] specializationOrder in
private theorem closureDim_eq_height {T : Type*} [TopologicalSpace T] [T0Space T] [QuasiSober T]
    (x : T) : topologicalKrullDim (closure ({x} : Set T)) = ↑(Order.height x) := by
  haveI : QuasiSober (closure ({x} : Set T)) :=
    isClosed_closure.isClosedEmbedding_subtypeVal.quasiSober

  let E : (IrreducibleCloseds (closure ({x} : Set T))) ≃ Set.Iic x :=
    irreducibleSetEquivPoints.toEquiv.trans (Set.equivOfEq (closure_singleton_eq_Iic x))
  let e : (IrreducibleCloseds (closure ({x} : Set T))) ≃o Set.Iic x :=
    { E with
      map_rel_iff' := by
        intro a b
        change ((irreducibleSetEquivPoints b).1 ⤳ (irreducibleSetEquivPoints a).1) ↔ a ≤ b
        rw [IsInducing.subtypeVal.specializes_iff]
        exact irreducibleSetEquivPoints.map_rel_iff }
  exact (Order.krullDim_eq_of_orderIso e).trans (Order.height_eq_krullDim_Iic x).symm

attribute [local instance] specializationOrder in
private theorem pointDim_add_one_le_of_specializes {x y : X} (h : y ⤳ x) (hne : x ≠ y) :
    pointDim x + 1 ≤ pointDim y := by
  unfold pointDim
  rw [closureDim_eq_height, closureDim_eq_height]
  exact_mod_cast Order.height_add_one_le (lt_of_le_of_ne (show x ≤ y from h) hne)

private theorem pointDim_mono {x y : X} (h : y ⤳ x) : pointDim x ≤ pointDim y :=
  pointDim_le_of_mem_closed isClosed_closure (specializes_iff_mem_closure.mp h)

attribute [local instance] specializationOrder in
private theorem dim_le_of_closureDim_le {T : Type*} [TopologicalSpace T] [T0Space T] [QuasiSober T]
    (d : WithBot ℕ∞) (h : ∀ x : T, topologicalKrullDim (closure ({x} : Set T)) ≤ d) :
    topologicalKrullDim T ≤ d := by
  rw [topologicalKrullDim, Order.krullDim_eq_of_orderIso irreducibleSetEquivPoints,
    Order.krullDim_eq_iSup_height]
  exact iSup_le fun x => (closureDim_eq_height x).ge.trans (h x)

private theorem supportDim_le_of_pointDim_le {s : Set X} (hs : IsClosed s) (d : WithBot ℕ∞)
    (h : ∀ x ∈ s, pointDim x ≤ d) : topologicalKrullDim s ≤ d := by
  haveI : QuasiSober s := hs.isClosedEmbedding_subtypeVal.quasiSober
  apply dim_le_of_closureDim_le
  intro x
  have himage : Subtype.val '' closure ({x} : Set s) = closure ({x.1} : Set X) := by
    rw [← hs.isClosedEmbedding_subtypeVal.closure_image_eq, Set.image_singleton]
  have hd := (hs.isClosedEmbedding_subtypeVal.isEmbedding.homeomorphImage
    (closure ({x} : Set s))).isHomeomorph.topologicalKrullDim_eq _
  rw [himage] at hd
  exact hd.le.trans (h x x.2)

private theorem exists_inverseImageGeneric {s : Set Y} (hs : IsClosed s) (f : X ⟶ Y)
    (x : X) (hx : f x ∈ s) :
    ∃ y ∈ genericPointsIn s, ∃ z ∈ genericPoints (inverseImageClosure f y).subscheme,
      (inverseImageClosure f y).subschemeι z ⤳ x := by
  haveI : QuasiSober s := hs.isClosedEmbedding_subtypeVal.quasiSober
  obtain ⟨y, hy, hyx⟩ := exists_generic_specializes (⟨f x, hx⟩ : s)
  have h : x ∈ Set.range (inverseImageClosure f y.1).subschemeι := by
    rw [range_inverseImageClosure]
    exact specializes_iff_mem_closure.mp (IsInducing.subtypeVal.specializes_iff.mpr hyx)
  obtain ⟨w, hw⟩ := h
  obtain ⟨z, hz, hzw⟩ := exists_generic_specializes w
  exact ⟨y, ⟨y, hy, rfl⟩, z, hz, hw ▸ hzw.map (inverseImageClosure f y.1).subschemeι.continuous⟩

section Dimensions

variable {k : Type u} [Field k] (p : Y ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
  (f : X ⟶ Y) [Flat f] [LocallyOfFiniteType f] [QuasiCompact f]
  (e : ℕ) (he : PureRelativeDimension f e)

include p he in
private theorem ambientDim_inverseImageGeneric {y : Y} {n : ℕ}
    (hy : pointDim y = (n : WithBot ℕ∞)) (z : (inverseImageClosure f y).subscheme)
    (hz : z ∈ genericPoints (inverseImageClosure f y).subscheme) :
    pointDim ((inverseImageClosure f y).subschemeι z) = ((n + e : ℕ) : WithBot ℕ∞) := by
  let y' : CyclePoint Y (n : ℤ) := ⟨y, by simpa [HasDimension] using hy⟩
  have hd := (flatInverseImagePure p f e he (n : ℤ) y' z hz).2
  have hnat : ((n : ℤ) + (e : ℤ)).toNat = n + e := by omega
  rw [hnat] at hd
  exact (pointDim_closedImmersion (inverseImageClosure f y).subschemeι z).trans hd

include p he in
private theorem pointDim_preimage_le {s : Set Y} (hs : IsClosed s) (n : ℕ)
    (hbound : topologicalKrullDim s ≤ (n : WithBot ℕ∞)) (x : X) (hx : f x ∈ s) :
    pointDim x ≤ ((n + e : ℕ) : WithBot ℕ∞) := by
  obtain ⟨y, hy, z, hz, hzsp⟩ := exists_inverseImageGeneric hs f x hx
  have hys := ((genericPointsIn_iff hs y).mp hy).1
  obtain ⟨m, hmy, _⟩ := pointDim_residue_trdeg p y
  have hmn : m ≤ n := by
    have h := (pointDim_le_of_mem_closed hs hys).trans hbound
    have hm : pointDim y = (m : WithBot ℕ∞) := hmy
    rw [hm] at h
    exact_mod_cast h
  exact (pointDim_mono hzsp).trans <|
    (ambientDim_inverseImageGeneric p f e he hmy z hz).le.trans (by exact_mod_cast Nat.add_le_add_right hmn e)

private theorem genericAt_topDimension {s : Set X} (hs : IsClosed s)
    (n : ℕ) (hbound : topologicalKrullDim s ≤ (n : WithBot ℕ∞))
    {x : X} (hx : x ∈ s) (hdim : pointDim x = (n : WithBot ℕ∞)) :
    x ∈ genericPointsIn s := by
  refine (genericPointsIn_iff hs x).mpr ⟨hx, fun y hy hsp => ?_⟩
  by_contra hn
  have h := (pointDim_add_one_le_of_specializes hsp (Ne.symm hn)).trans
    ((pointDim_le_of_mem_closed hs hy).trans hbound)
  rw [hdim] at h
  norm_cast at h
  omega

include p he in
private theorem imageAt_topDimension {s : Set Y} (hs : IsClosed s) (n : ℕ)
    (hbound : topologicalKrullDim s ≤ (n : WithBot ℕ∞))
    {x : X} (hx : f x ∈ s) (hdim : pointDim x = ((n + e : ℕ) : WithBot ℕ∞)) :
    pointDim (f x) = (n : WithBot ℕ∞) ∧ f x ∈ genericPointsIn s ∧
      x ∈ Set.range (inverseImageClosure f (f x)).subschemeι ∧
      x ∈ genericPointsIn (Set.range (inverseImageClosure f (f x)).subschemeι) := by
  obtain ⟨y, hy, z, hz, hzx⟩ := exists_inverseImageGeneric hs f x hx
  let i := (inverseImageClosure f y).subschemeι
  have hfy : f (i z) = y := flat_inverseImage_generic f y z hz
  have hb := pointDim_preimage_le p f e he hs n hbound (i z)
    (hfy.symm ▸ ((genericPointsIn_iff hs y).mp hy).1)
  have hix : i z = x := by
    by_contra hn
    have h := (pointDim_add_one_le_of_specializes hzx (Ne.symm hn)).trans hb
    rw [hdim] at h
    norm_cast at h
    omega
  have hfxy : f x = y := hix ▸ hfy
  obtain ⟨m, hmy, _⟩ := pointDim_residue_trdeg p y
  have hdim' := ambientDim_inverseImageGeneric p f e he hmy z hz
  rw [hix, hdim] at hdim'
  have hmn : n + e = m + e := by exact_mod_cast hdim'
  rw [hfxy]
  refine ⟨hmy.trans ?_, hy, ⟨z, hix⟩, ?_⟩
  · congr 1
    omega
  · rw [genericPointsIn_range]
    exact ⟨z, hz, hix⟩

end Dimensions

open scoped BigOperators

attribute [local instance] Classical.propDecidable in
private theorem closedCycle_apply [IsNoetherian X] (r : ℤ) (I : X.IdealSheafData)
    (x : CyclePoint X r) :
    closedCycle r I.subschemeι x =
      if x.1 ∈ I.subschemeι '' genericPoints I.subscheme then
        ((Module.length (X.presheaf.stalk x.1) (ModuleStalk (closedModule I.subschemeι) x.1)).toNat : ℤ)
      else 0 := by
  classical
  change (if x.1 ∈ genericPointsIn (closure (moduleSupport (closedModule I.subschemeι))) then
    _ else _) = _
  rw [closedModuleSupport I.subschemeι, I.subschemeι.isClosedEmbedding.isClosed_range.closure_eq,
    genericPointsIn_range]

private theorem flatPull_apply [IsNoetherian X] (f : X ⟶ Y) [Flat f]
    (r : ℤ) (e : ℕ) (he : PureRelativeDimension f e) (c : Cycles Y r)
    (x : CyclePoint X (r + (e : ℤ))) :
    flatPull f r e he c x = ∑ y ∈ c.support, c y *
      closedCycle (r + (e : ℤ)) (inverseImageClosure f y.1).subschemeι x := by
  simp only [flatPull, Finsupp.liftAddHom_apply, Finsupp.sum, Finsupp.finsetSum_apply,
    zmultiplesHom_apply, Finsupp.smul_apply, zsmul_eq_mul, Int.cast_id]

private theorem flatPull_term_zero [IsNoetherian X] (f : X ⟶ Y) [Flat f]
    {r s : ℤ} (y : CyclePoint Y r) (x : CyclePoint X s) (hxy : f x.1 ≠ y.1) :
    closedCycle s (inverseImageClosure f y.1).subschemeι x = 0 := by
  classical
  rw [closedCycle_apply, ite_eq_right]
  rintro ⟨z, hz, hzx⟩
  exact hxy (hzx ▸ flat_inverseImage_generic f y.1 z hz)

/-- For flat morphisms of pure relative dimension, the dimension cycle of a
pulled-back coherent module is the flat pullback of its dimension cycle. -/
theorem flatModuleCycle : FlatModuleCycle.{u} := by
  classical
  intro k _ X Y p _ _ f _ _ _ e he
  letI := noetherianSource p
  letI := noetherianSource f
  intro F r hF hbound
  let G := (Scheme.Modules.pullback f).obj F
  have hG := coherentPullback f F hF
  have hS := moduleSupportClosed F hF
  have hT := moduleSupportClosed G hG
  have hsupport : moduleSupport G = f ⁻¹' moduleSupport F := support_pullback f F hF
  have mem_support_iff (x : X) : x ∈ moduleSupport G ↔ f x ∈ moduleSupport F :=
    Iff.of_eq (congrArg (x ∈ ·) hsupport)
  by_cases hr : 0 ≤ r
  · have hre : 0 ≤ r + (e : ℤ) := by omega
    have hnat : (r + (e : ℤ)).toNat = r.toNat + e := by omega
    rw [dimBound, ite_eq_left hr] at hbound
    have hGbound : topologicalKrullDim (moduleSupport G) ≤ dimBound (r + (e : ℤ)) := by
      rw [dimBound, ite_eq_left hre, hnat]
      refine supportDim_le_of_pointDim_le hT _ (fun x hx => ?_)
      exact pointDim_preimage_le p f e he hS r.toNat hbound x ((mem_support_iff _).mp hx)
    ext x
    rw [moduleCycleCoefficient _ _ _ hG hGbound, flatPull_apply]
    by_cases hx : x.1 ∈ moduleSupport G
    · have hgx : x.1 ∈ genericPointsIn (moduleSupport G) := by
        apply genericAt_topDimension hT (r + (e : ℤ)).toNat _ hx x.2.2
        simpa only [dimBound, ite_eq_left hre] using hGbound
      have hdx := x.2.2
      rw [hnat] at hdx
      obtain ⟨hdy, hgy, _, hgz⟩ :=
        imageAt_topDimension p f e he hS r.toNat hbound ((mem_support_iff _).mp hx) hdx
      let y : CyclePoint Y r := ⟨f x.1, hr, hdy⟩
      have hgz' : x.1 ∈ (inverseImageClosure f (f x.1)).subschemeι ''
          genericPoints (inverseImageClosure f (f x.1)).subscheme := by
        rwa [genericPointsIn_range] at hgz
      rw [ite_eq_left hgx, Finset.sum_eq_single y]
      · rw [moduleCycleCoefficient _ _ _ hF (by simpa only [dimBound, ite_eq_left hr] using hbound),
          ite_eq_left hgy, closedCycle_apply, ite_eq_left hgz', pullbackStalkLength f F hF x.1,
          ENat.toNat_mul, Nat.cast_mul]
      · intro y' _ hne
        rw [flatPull_term_zero f y' x (fun heq => hne (Subtype.ext heq.symm)), mul_zero]
      · intro hy
        rw [Finsupp.notMem_support_iff.mp hy, zero_mul]
    · rw [ite_eq_right (fun hgx => hx ((genericPointsIn_iff hT x.1).mp hgx).1)]
      symm
      apply Finset.sum_eq_zero
      intro y hy
      have hgy : y.1 ∈ genericPointsIn (moduleSupport F) := by
        have hn := Finsupp.mem_support_iff.mp hy
        rw [moduleCycleCoefficient _ _ _ hF (by simpa only [dimBound, ite_eq_left hr] using hbound)] at hn
        by_contra hg
        exact hn (ite_eq_right hg)
      have hxy : f x.1 ≠ y.1 := fun hh =>
        hx ((mem_support_iff _).mpr (hh.symm ▸ ((genericPointsIn_iff hS y.1).mp hgy).1))
      rw [flatPull_term_zero f y x hxy, mul_zero]
  · have hneg : r < 0 := lt_of_not_ge hr
    letI := negativeCycles Y r hneg
    have hzero : moduleCycle r F = 0 := Subsingleton.elim _ _
    rw [hzero, map_zero]
    apply ChowCycleGroups.moduleCycleZero _ _ hG
    intro x hx
    have hy : f x.1 ∈ moduleSupport F :=
      (mem_support_iff _).mp ((genericPointsIn_iff hT x.1).mp hx).1
    have h := (pointDim_le_of_mem_closed hS hy).trans hbound
    obtain ⟨n, hn, _⟩ := pointDim_residue_trdeg p (f x.1)
    change pointDim (f x.1) = (n : WithBot ℕ∞) at hn
    rw [hn, dimBound, ite_eq_right hr] at h
    exact (not_le_of_gt (WithBot.bot_lt_coe (n : ℕ∞))) h

end

end SchemeFoundations.CartierFlatModuleCycles
