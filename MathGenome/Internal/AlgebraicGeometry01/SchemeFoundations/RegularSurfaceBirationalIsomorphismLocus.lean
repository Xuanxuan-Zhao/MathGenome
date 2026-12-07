import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.RegularSurfaceBirationalIsomorphismLocus
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ValuativeCriterionOfProperness
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import MathGenome.Internal.AdvancedCommutativeAlgebra.AdvCommAlg.Normality.RegularAndCohenMacaulayNormality
import MathGenome.Internal.AdvancedCommutativeAlgebra.AdvCommAlg.Normality.NormalityAndIntegralClosure

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Specs.SchemeFoundations.RegularSurfaceBirationalIsomorphismLocus

namespace SchemeFoundations.RegularSurfaceBirationalIsomorphismLocus

universe u

def isomorphismLocus : isomorphismLocusType.{u} := isomorphismLocusValue

variable {X Y : Scheme.{u}}

set_option backward.isDefEq.respectTransparency false

private theorem map_genericPoint (f : X ⟶ Y) [IsIntegral X] [IsIntegral Y]
    [IsDominant f] : f (genericPoint X) = genericPoint Y := by
  apply ((genericPoint_spec Y).eq _).symm
  simpa only [Set.image_univ, f.denseRange.closure_eq] using
    (genericPoint_spec X).image f.continuous

private noncomputable def functionFieldIso (f : X ⟶ Y) [IsIntegral X] [IsIntegral Y]
    [IsDominant f] [IsIso (f.stalkMap (genericPoint X))] :
    Y.functionField ≅ X.functionField :=
  (Y.presheaf.stalkCongr (.of_eq (map_genericPoint f).symm)) ≪≫
    asIso (f.stalkMap (genericPoint X))

private theorem affine_integrallyClosed [IsIntegral Y] [IsLocallyNoetherian Y]
    (hreg : ∀ y : Y, IsRegularLocalRing (Y.presheaf.stalk y))
    {U : Y.Opens} (hU : IsAffineOpen U) [Nonempty U] :
    IsIntegrallyClosed Γ(Y, U) := by
  have := IsLocallyNoetherian.component_noetherian (⟨U, hU⟩ : Y.affineOpens)
  apply (AdvCommAlg.Normality.isNormal_iff_isIntegrallyClosed Γ(Y, U)).mp
  apply AdvCommAlg.Normality.isNormal_of_regular_at_every_prime
  intro p
  have := hreg (hU.fromSpec p)
  have : IsIso (hU.fromSpec.stalkMap p) :=
    (IsOpenImmersion.iff_isIso_stalkMap.mp hU.isOpenImmersion_fromSpec).2 p
  exact IsRegularLocalRing.of_ringEquiv
    ((asIso (hU.fromSpec.stalkMap p)) ≪≫ Spec.stalkIso Γ(Y, U) p).commRingCatIsoToRingEquiv

private theorem isIso_app_of_finite_birational (f : X ⟶ Y) [IsIntegral X] [IsIntegral Y]
    [IsDominant f] [IsIso (f.stalkMap (genericPoint X))]
    {U : Y.Opens} (hU : IsAffineOpen U) [Nonempty U]
    (hfinite : (f.app U).hom.Finite)
    [IsIntegrallyClosed Γ(Y, U)] : IsIso (f.app U) := by
  have hη : f (genericPoint X) ∈ U := by
    rw [map_genericPoint f]
    exact (genericPoint_spec Y).mem_open_set_iff U.isOpen |>.mpr
      (by simpa using (inferInstance : Nonempty U))
  have : Nonempty (f ⁻¹ᵁ U : X.Opens) := ⟨⟨genericPoint X, hη⟩⟩
  let A := Γ(Y, U)
  let B := Γ(X, f ⁻¹ᵁ U)
  let K := X.functionField
  let e := functionFieldIso f
  have he : Y.germToFunctionField U ≫ e.hom =
      f.app U ≫ X.germToFunctionField (f ⁻¹ᵁ U) := by
    simp only [e, functionFieldIso, Iso.trans_hom, TopCat.Presheaf.stalkCongr_hom, asIso_hom,
      Scheme.germToFunctionField]
    rw [← Category.assoc, TopCat.Presheaf.germ_stalkSpecializes, f.germ_stalkMap]
  let : Algebra A B := (f.app U).hom.toAlgebra
  let : Algebra A K := (Y.germToFunctionField U ≫ e.hom).hom.toAlgebra
  let : IsFractionRing A Y.functionField := functionField_isFractionRing_of_isAffineOpen Y U hU
  let eA : Y.functionField ≃ₐ[A] K :=
    { e.commRingCatIsoToRingEquiv with
      commutes' := fun _ => rfl }
  let : IsFractionRing A K :=
    IsFractionRing.of_algEquiv eA
  have hcomm (a : A) :
      algebraMap A K a = X.germToFunctionField (f ⁻¹ᵁ U) (f.app U a) :=
    congrArg (fun g : A ⟶ K => g a) he
  let j : B →ₐ[A] K :=
    { (X.germToFunctionField (f ⁻¹ᵁ U)).hom with
      commutes' := fun a => (hcomm a).symm }
  have hj : Function.Injective j := X.germToFunctionField_injective _
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  refine ⟨fun a b hab => IsFractionRing.injective A K ((hcomm a).trans ?_), ?_⟩
  · rw [hab, hcomm]
  · intro b
    let : Module.Finite A B := hfinite
    obtain ⟨a, ha⟩ := (isIntegrallyClosed_iff (R := A) K).mp
      (inferInstance : IsIntegrallyClosed A) ((IsIntegral.of_finite A b).map j)
    exact ⟨a, hj ((hcomm a).symm.trans ha)⟩

private theorem finiteFiber_of_mem_isomorphismLocus (f : X ⟶ Y) (y : Y)
    (hy : y ∈ isomorphismLocus f) : Finite (f.fiber y) := by
  obtain ⟨U, hy, hU⟩ := hy
  refine (f.fiberHomeo y).toEquiv.finite_iff.mpr ?_
  let z : U := ⟨y, hy⟩
  have : Finite ((f ∣_ U) ⁻¹' {z}) := Set.finite_coe_iff.mpr
    ((f ∣_ U).finite_preimage_singleton z)
  let toOpen (x : f ⁻¹' {y}) : f ⁻¹ᵁ U := ⟨x.1, by
    change f x.1 ∈ U
    rw [Set.mem_singleton_iff.mp x.2]
    exact hy⟩
  refine Finite.of_injective (fun x : f ⁻¹' {y} =>
    (⟨(toOpen x), Set.mem_singleton_iff.mpr (Subtype.ext (by
      rw [morphismRestrict_base_coe]
      exact Set.mem_singleton_iff.mp x.2))⟩ :
      (f ∣_ U) ⁻¹' {z})) ?_
  intro x x' heq
  exact Subtype.ext (congrArg (fun a : (f ∣_ U) ⁻¹' {z} => a.1.1) heq)

private theorem mem_isomorphismLocus_of_finiteFiber (f : X ⟶ Y)
    [IsIntegral X] [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsProper f] [IsDominant f] [IsIso (f.stalkMap (genericPoint X))]
    (hreg : ∀ y : Y, IsRegularLocalRing (Y.presheaf.stalk y))
    (y : Y) (hf : Finite (f.fiber y)) : y ∈ isomorphismLocus f := by
  obtain ⟨V, hyV, hV⟩ := exists_isFinite_morphismRestrict_of_finite_preimage_singleton f y
    (Set.finite_coe_iff.mp ((f.fiberHomeo y).toEquiv.finite_iff.mp hf))
  let z : V := ⟨y, hyV⟩
  obtain ⟨W, hW, hzW, _⟩ := exists_isAffineOpen_mem_and_subset (X := V.toScheme) (Opens.mem_top z)
  let U := V.ι ''ᵁ W
  have hyU : y ∈ U := ⟨z, hzW, rfl⟩
  have hU : IsAffineOpen U := (V.ι.isAffineOpen_iff_of_isOpenImmersion).mpr hW
  have : Nonempty U := ⟨⟨y, hyU⟩⟩
  have : IsFinite (f ∣_ U) := by
    rw [← MorphismProperty.arrow_mk_iso_iff (P := @IsFinite) (morphismRestrictRestrict f V W)]
    infer_instance
  have : IsIntegrallyClosed Γ(Y, U) := affine_integrallyClosed hreg hU
  have : IsAffine U := hU
  have hfin : ((f ∣_ U).appTop).hom.Finite := (f ∣_ U).finite_app _ (isAffineOpen_top U)
  have e : Arrow.mk ((f ∣_ U).appTop) ≅ Arrow.mk (f.app U) := by
    simpa only [Scheme.Hom.resLE_eq_morphismRestrict, Scheme.Hom.appLE_eq_app] using
      arrowResLEAppIso f U (f ⁻¹ᵁ U) le_rfl
  have happ : (f.app U).hom.Finite := (RingHom.finite_respectsIso.arrow_mk_iso_iff e).mp hfin
  have hpre : IsAffine (f ⁻¹ᵁ U) := isAffine_of_isAffineHom (f ∣_ U)
  have hiso := isIso_app_of_finite_birational f hU happ
  refine ⟨U, hyU, ?_⟩
  have hh : IsIso ((f ∣_ U).appTop) :=
    (MorphismProperty.arrow_mk_iso_iff (MorphismProperty.isomorphisms _) e).mpr hiso
  exact (HasAffineProperty.iff_of_isAffine (P := .isomorphisms Scheme) (f := f ∣_ U)).mpr
    ⟨hpre, hh⟩

theorem finiteFiber_iff_mem_isomorphismLocus : finiteFiberIffMemIsomorphismLocus.{u} := by
  intro X Y _ _ _ _ f _ _ _ _ hY y
  exact ⟨mem_isomorphismLocus_of_finiteFiber f hY.2 y, finiteFiber_of_mem_isomorphismLocus f y⟩

private theorem isOpen_isomorphismLocus (f : X ⟶ Y) : IsOpen (isomorphismLocus f) := by
  rw [isOpen_iff_mem_nhds]
  rintro y ⟨U, hy, hU⟩
  exact Filter.mem_of_superset (U.isOpen.mem_nhds hy) fun z hz => ⟨U, hz, hU⟩

/-- The valuative lift gives a closed section after localization. Its image
contains a point specializing to every point of the localized source. -/
private theorem finiteFiber_of_valuationRing (f : X ⟶ Y)
    [IsIntegral X] [IsIntegral Y] [IsProper f] [IsDominant f]
    [IsIso (f.stalkMap (genericPoint X))] (y : Y) [ValuationRing (Y.presheaf.stalk y)] :
    Finite (f.fiber y) := by
  let A := Y.presheaf.stalk y
  let K := X.functionField
  let e := functionFieldIso f
  let j := Y.presheaf.stalkSpecializes (genericPoint_specializes y)
  let : Algebra A K := (j ≫ e.hom).hom.toAlgebra
  let eA : Y.functionField ≃ₐ[A] K :=
    { e.commRingCatIsoToRingEquiv with commutes' := fun _ => rfl }
  have : IsFractionRing A K := IsFractionRing.of_algEquiv eA
  let i : Spec A ⟶ Y := Y.fromSpecStalk y
  let t : Spec K ⟶ X := X.fromSpecStalk (genericPoint X)
  let a : Spec K ⟶ Spec A := Spec.map (CommRingCat.ofHom (algebraMap A K))
  have hcomm : t ≫ f = a ≫ i := by
    change t ≫ f = Spec.map (j ≫ e.hom) ≫ Y.fromSpecStalk y
    rw [Spec.map_comp, Category.assoc, Scheme.SpecMap_stalkSpecializes_fromSpecStalk]
    simp only [e, functionFieldIso, Iso.trans_hom, TopCat.Presheaf.stalkCongr_hom, asIso_hom]
    rw [Spec.map_comp, Category.assoc, Scheme.SpecMap_stalkSpecializes_fromSpecStalk]
    exact (Scheme.SpecMap_stalkMap_fromSpecStalk f).symm
  let sq : ValuativeCommSq f :=
    { R := A, K := K, i₁ := t, i₂ := i, commSq := ⟨hcomm⟩ }
  have := ((isProper_iff_valuativeCriterion f).mp inferInstance).existence sq
  let s : Spec A ⟶ X := sq.commSq.lift
  have hs : s ≫ f = i := sq.commSq.fac_right
  have hst : a ≫ s = t := sq.commSq.fac_left
  let b : Spec A ⟶ pullback f i := pullback.lift s (𝟙 _) (by simpa using hs)
  have hb₁ : b ≫ pullback.fst f i = s := by simp [b]
  have hb₂ : b ≫ pullback.snd f i = 𝟙 _ := by simp [b]
  have : IsClosedImmersion (b ≫ pullback.snd f i) := hb₂ ▸ inferInstance
  have : IsClosedImmersion b := IsClosedImmersion.of_comp b (pullback.snd f i)
  let w := a (IsLocalRing.closedPoint K)
  have hw : pullback.fst f i (b w) = genericPoint X := by
    rw [← Scheme.Hom.comp_apply, hb₁]
    change s (a (IsLocalRing.closedPoint K)) = _
    rw [← Scheme.Hom.comp_apply, hst]
    exact Scheme.fromSpecStalk_closedPoint
  have hsurj : Function.Surjective b := by
    intro z
    have hspec : b w ⤳ z := (pullback.fst f i).isEmbedding.isInducing.specializes_iff.mp
      (hw.symm ▸ genericPoint_specializes (pullback.fst f i z))
    exact hspec.mem_closed b.isClosedEmbedding.isClosed_range ⟨w, rfl⟩
  apply (f.fiberHomeo y).toEquiv.finite_iff.mpr
  apply Set.finite_coe_iff.mpr
  refine (Set.finite_singleton (s (IsLocalRing.closedPoint A))).subset ?_
  intro x hx
  have hi : i (IsLocalRing.closedPoint A) = y := Scheme.fromSpecStalk_closedPoint
  obtain ⟨z, hz₁, hz₂⟩ := Scheme.Pullback.exists_preimage_pullback
    (f := f) (g := i) x (IsLocalRing.closedPoint A) ((Set.mem_singleton_iff.mp hx).trans hi.symm)
  obtain ⟨v, rfl⟩ := hsurj z
  have hv : v = IsLocalRing.closedPoint A := by
    rw [← Scheme.Hom.comp_apply, hb₂] at hz₂
    exact hz₂
  rw [← Scheme.Hom.comp_apply, hb₁, hv] at hz₁
  exact Set.mem_singleton_iff.mpr hz₁.symm

private theorem valuationRing_of_regular_coheight_one [IsIntegral Y] (y : Y)
    (hreg : IsRegularLocalRing (Y.presheaf.stalk y)) (hy : Order.coheight y = 1) :
    ValuationRing (Y.presheaf.stalk y) := by
  have h := (IsRegularLocalRing.iff_finrank_cotangentSpace (Y.presheaf.stalk y)).mp hreg
  rw [ringKrullDim_stalk_eq_coheight, hy] at h
  apply ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain
    (Y.presheaf.stalk y)).out 6 2).mp
  exact_mod_cast h.le

theorem codimensionOne_mem_isomorphismLocus : codimensionOneMemIsomorphismLocus.{u} := by
  intro X Y _ _ _ _ f _ _ _ _ hY y hy
  have := valuationRing_of_regular_coheight_one y (hY.2 y) hy
  exact mem_isomorphismLocus_of_finiteFiber f hY.2 y (finiteFiber_of_valuationRing f y)

private theorem isClosed_singleton_of_coheight_two (y : Y)
    (hdim : topologicalKrullDim Y = 2) (hy : Order.coheight y = 2) :
    IsClosed ({y} : Set Y) := by
  have hdim' : Order.krullDim Y = 2 :=
    (Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := Y))).symm.trans hdim
  rw [← closure_subset_iff_isClosed]
  intro z hz
  by_contra hzy
  have hle : z ≤ y := specializes_iff_mem_closure.mpr hz
  have hlt : z < y := lt_of_le_not_ge hle fun h =>
    hzy (Set.mem_singleton_iff.mpr ((Scheme.le_iff_specializes.mp h).antisymm
      (Scheme.le_iff_specializes.mp hle)).eq)
  have h := Order.coheight_add_one_le hlt
  have hz' := Order.coheight_le_krullDim z
  rw [hy] at h
  rw [hdim'] at hz'
  have htop : Order.coheight z ≤ 2 := WithBot.coe_le_coe.mp hz'
  norm_num at h htop
  exact (not_le_of_gt (by norm_num : (2 : ℕ∞) < 3)) (h.trans htop)

theorem exceptionalSet_finite : exceptionalSetFinite.{u} := by
  intro X Y _ _ _ _ f _ _ _ _ hY
  have hgen : genericPoint Y ∈ isomorphismLocus f := by
    have : ValuationRing (Y.presheaf.stalk (genericPoint Y)) :=
      inferInstanceAs (ValuationRing Y.functionField)
    exact mem_isomorphismLocus_of_finiteFiber f hY.2 _ (finiteFiber_of_valuationRing f _)
  have hdim : Order.krullDim Y = 2 :=
    (Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := Y))).symm.trans hY.1
  have hcodim (y : Y) (hy : y ∉ isomorphismLocus f) : Order.coheight y = 2 := by
    have hne0 : Order.coheight y ≠ 0 := by
      intro h
      have hle : (⊤ : Y) ≤ y := (Order.coheight_eq_zero.mp h) le_top
      have he := ((Scheme.le_iff_specializes.mp hle).antisymm (genericPoint_specializes y)).eq
      exact hy (he.symm ▸ hgen)
    have hne1 : Order.coheight y ≠ 1 := fun h =>
      hy (mem_isomorphismLocus_of_finiteFiber f hY.2 y (by
        have := valuationRing_of_regular_coheight_one y (hY.2 y) h
        exact finiteFiber_of_valuationRing f y))
    have hle := Order.coheight_le_krullDim y
    rw [hdim] at hle
    obtain ⟨n, hn, hle⟩ := ENat.le_natCast_iff.mp
      (WithBot.coe_le_coe.mp hle : Order.coheight y ≤ (2 : ℕ))
    obtain rfl | rfl | rfl : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    · exact (hne0 hn).elim
    · exact (hne1 hn).elim
    · exact hn
  have hclosed (y : Y) (hy : y ∉ isomorphismLocus f) : IsClosed ({y} : Set Y) :=
    isClosed_singleton_of_coheight_two y hY.1 (hcodim y hy)
  refine ⟨?_, fun y hy => ⟨hclosed y hy, hcodim y hy⟩⟩
  obtain ⟨C, hC, hc, hi, hUnion⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible
    (isOpen_isomorphismLocus f).isClosed_compl
  change ((isomorphismLocus f)ᶜ).Finite
  rw [hUnion]
  refine hC.sUnion fun Z hZ => ?_
  obtain ⟨z, hz⟩ := QuasiSober.sober (hi Z hZ) (hc Z hZ)
  have hz' : z ∉ isomorphismLocus f := by
    change z ∈ (isomorphismLocus f)ᶜ
    rw [hUnion]
    exact Set.mem_sUnion_of_mem hz.mem hZ
  change closure ({z} : Set Y) = Z at hz
  rw [← hz, (hclosed z hz').closure_eq]
  exact Set.finite_singleton _

end SchemeFoundations.RegularSurfaceBirationalIsomorphismLocus
