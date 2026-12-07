import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.CartierCycleLocality
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ChowCycleGroups
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Topology
open scoped AlgebraicGeometry

universe u

namespace SchemeFoundations.CartierCycleLocality

open ChowCycleSpecs CartierCycleLocalitySpecs

noncomputable section

variable {U X Z W : Scheme.{u}}

abbrev openRestrictCycle := @CartierCycleLocalitySpecs.openRestrictCycle

attribute [local instance] specializationOrder in
private lemma pointDim_eq_height (x : X) : pointDim x = ↑(Order.height x) := by
  let : QuasiSober (closure ({x} : Set X)) :=
    isClosed_closure.isClosedEmbedding_subtypeVal.quasiSober
  let E : IrreducibleCloseds (closure ({x} : Set X)) ≃ Set.Iic x :=
    irreducibleSetEquivPoints.toEquiv.trans (Set.equivOfEq (closure_singleton_eq_Iic x))
  let e : IrreducibleCloseds (closure ({x} : Set X)) ≃o Set.Iic x :=
    { E with
      map_rel_iff' := by
        intro a b
        let a' := irreducibleSetEquivPoints (α := closure ({x} : Set X)) a
        let b' := irreducibleSetEquivPoints (α := closure ({x} : Set X)) b
        change (b'.1 ⤳ a'.1) ↔ a ≤ b
        rw [IsInducing.subtypeVal.specializes_iff]
        exact irreducibleSetEquivPoints.map_rel_iff }
  exact (Order.krullDim_eq_of_orderIso e).trans (Order.height_eq_krullDim_Iic x).symm

attribute [local instance] specializationOrder in
theorem pointDim_step : PointDimStep.{u} := by
  intro X x y h hne
  rw [pointDim_eq_height, pointDim_eq_height]
  exact_mod_cast Order.height_add_one_le (lt_of_le_of_ne (show x ≤ y from h) hne)

open private pointDim_residue_trdeg residueFieldAlgebraIso from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ChowCycleGroups

theorem openImmersionPointDim : OpenImmersionPointDim.{u} := by
  intro k _ U X p _ _ f _ x
  let : IsNoetherian X := ChowCycleGroups.finiteTypeNoetherian p
  let : NoetherianSpace U := f.isOpenEmbedding.isInducing.noetherianSpace
  obtain ⟨d, hd, ht⟩ := pointDim_residue_trdeg p (f x)
  obtain ⟨e, he, hu⟩ := pointDim_residue_trdeg (f ≫ p) x
  let := SchemeFoundations.Specs.IntegralSchemeDimension.residueFieldAlgebra p (f x)
  let := SchemeFoundations.Specs.IntegralSchemeDimension.residueFieldAlgebra (f ≫ p) x
  have hde : (d : Cardinal) = (e : Cardinal) :=
    ht.symm.trans ((residueFieldAlgebraIso p f x).trdeg_eq.trans hu)
  have h : d = e := by exact_mod_cast hde
  exact hd.trans ((congrArg (fun n : ℕ ↦ (n : WithBot ℕ∞)) h).trans he.symm)

theorem openRestrictCycle_apply : OpenRestrictCycleApply.{u} := by
  intro U X f _ r c x hx
  exact Finsupp.embDomain_apply_self ⟨Subtype.val, Subtype.val_injective⟩ c ⟨f x.1, hx⟩

open private eq_of_generic_specializes restrictStalkLinearMap from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ChowCycleGroups

private lemma generic_iff_no_strict_generalization {T : Type u}
    [TopologicalSpace T] [T0Space T] [QuasiSober T] (x : T) :
    x ∈ genericPoints T ↔ ∀ y : T, y ⤳ x → y = x := by
  refine ⟨fun h _ hy ↦ eq_of_generic_specializes h hy, fun h ↦ ?_⟩
  let V : irreducibleComponents T :=
    ⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x⟩
  let z := genericPoints.ofComponent V
  exact h z.1 ((genericPoints.isGenericPoint_ofComponent V).specializes
    mem_irreducibleComponent) ▸ z.property

private lemma genericPointsIn_iff {s : Set X} (hs : IsClosed s) (x : X) :
    x ∈ genericPointsIn s ↔ x ∈ s ∧ ∀ y ∈ s, y ⤳ x → y = x := by
  let : QuasiSober s := hs.isClosedEmbedding_subtypeVal.quasiSober
  constructor
  · rintro ⟨⟨z, hz⟩, h, rfl⟩
    refine ⟨hz, fun y hy hsp ↦ ?_⟩
    have hsp' : (⟨y, hy⟩ : s) ⤳ ⟨z, hz⟩ := by
      rw [← IsInducing.subtypeVal.specializes_iff]
      exact hsp
    exact congrArg Subtype.val ((generic_iff_no_strict_generalization _).mp h _ hsp')
  · rintro ⟨hx, h⟩
    refine ⟨⟨x, hx⟩, (generic_iff_no_strict_generalization _).mpr ?_, rfl⟩
    intro y hsp
    have hsp' : y.1 ⤳ x := by
      change Subtype.val y ⤳ Subtype.val (⟨x, hx⟩ : s)
      rw [IsInducing.subtypeVal.specializes_iff]
      exact hsp
    exact Subtype.ext (h y.1 y.2 hsp')

private lemma pointDim_le_of_mem_closed {s : Set X} (hs : IsClosed s) {x : X} (hx : x ∈ s) :
    pointDim x ≤ topologicalKrullDim s :=
  (IsEmbedding.inclusion (closure_minimal (Set.singleton_subset_iff.mpr hx) hs)).isInducing
    |>.topologicalKrullDim_le

theorem topSupportGeneric : TopSupportGeneric.{u} := by
  intro X s hs x hx r hd hr
  rw [dimBound, ite_eq_left hr.1] at hd
  refine (genericPointsIn_iff hs x).mpr ⟨hx, fun y hy hsp ↦ ?_⟩
  by_contra hne
  have h := (pointDim_step hsp (Ne.symm hne)).trans
    ((pointDim_le_of_mem_closed hs hy).trans hd)
  rw [hr.2] at h
  norm_cast at h
  omega

theorem topSupportGeneralizations : TopSupportGeneralizations.{u} := by
  intro X _ s hs x r hd hx
  let t := {y ∈ s | y ⤳ x ∧ y ≠ x}
  have hnonneg : 0 ≤ r := by have := hx.1; omega
  have hdim (y : X) (hy : y ∈ t) : HasDimension (pointDim y) r := by
    refine ⟨hnonneg, le_antisymm ((pointDim_le_of_mem_closed hs hy.1).trans ?_) ?_⟩
    · simpa only [dimBound, ite_eq_left hnonneg] using hd
    · have h := pointDim_step hy.2.1 (Ne.symm hy.2.2)
      rw [hx.2] at h
      have he : r.toNat = (r - 1).toNat + 1 := by have := hx.1; omega
      exact (show (r.toNat : WithBot ℕ∞) ≤ ((r - 1).toNat : WithBot ℕ∞) + 1 by
        rw [he]
        norm_cast).trans h
  have hgen (y : X) (hy : y ∈ t) := topSupportGeneric hs hy.1 hd (hdim y hy)
  refine ⟨(finite_genericPointsIn s).subset hgen, fun y hy ↦ ⟨hgen y hy, hdim y hy⟩, ?_⟩
  intro y hy z hz hne hsp
  exact hne ((genericPointsIn_iff hs z).mp (hgen z hz) |>.2 y hy.1 hsp)

private lemma preimage_genericPointsIn (f : U ⟶ X) [IsOpenImmersion f]
    {s : Set X} (hs : IsClosed s) (x : U) :
    x ∈ genericPointsIn (f ⁻¹' s) ↔ f x ∈ genericPointsIn s := by
  rw [genericPointsIn_iff (hs.preimage f.continuous), genericPointsIn_iff hs]
  refine and_congr_right fun _ ↦ ⟨fun h y hy hsp ↦ ?_, fun h y hy hsp ↦ ?_⟩
  · obtain ⟨z, hz, rfl⟩ := f.isOpenEmbedding.generalizingMap hsp
    exact congrArg (fun z ↦ f z) (h z hy hz)
  · exact f.isOpenEmbedding.injective (h (f y) hy (hsp.map f.continuous))

theorem openImmersionStalkLength : OpenImmersionStalkLength.{u} := by
  intro U X f _ F x
  let m := restrictStalkLinearMap f F x
  have hm : Function.Bijective m := ConcreteCategory.bijective_of_isIso
    ((Scheme.Modules.restrictStalkNatIso f x).inv.app F)
  let : RingHomSurjective (f.stalkMap x).hom :=
    ⟨(ConcreteCategory.bijective_of_isIso (f.stalkMap x)).2⟩
  apply WithBot.coe_injective
  rw [Module.coe_length, Module.coe_length,
    Order.krullDim_eq_of_orderIso (Submodule.orderIsoMapComapOfBijective m hm)]

private lemma moduleSupport_restrict (f : U ⟶ X) [IsOpenImmersion f] (F : X.Modules) :
    moduleSupport (F.restrict f) = f ⁻¹' moduleSupport F := by
  ext x
  let e : ModuleStalk (F.restrict f) x ≃ ModuleStalk F (f x) :=
    ((forget Ab).mapIso ((Scheme.Modules.restrictStalkNatIso f x).app F)).toEquiv
  exact ⟨fun h ↦ @Equiv.nontrivial _ _ e.symm h, fun h ↦ @Equiv.nontrivial _ _ e h⟩

theorem openRestrictModuleCycle : OpenRestrictModuleCycle.{u} := by
  classical
  intro k _ U X _ _ p _ _ f _ r F _
  apply Finsupp.ext
  intro x
  have hx : HasDimension (pointDim (f x.1)) r := by
    rw [openImmersionPointDim p f]
    exact x.2
  rw [openRestrictCycle_apply f _ x hx]
  change (if f x.1 ∈ genericPointsIn (closure (moduleSupport F)) then _ else _) =
    (if x.1 ∈ genericPointsIn (closure (moduleSupport (F.restrict f))) then _ else _)
  rw [moduleSupport_restrict,
    ← f.isOpenEmbedding.isOpenMap.preimage_closure_eq_closure_preimage f.continuous,
    preimage_genericPointsIn f isClosed_closure, openImmersionStalkLength]

private lemma comap_vanishingIdeal (f : U ⟶ X) [IsOpenImmersion f] (s : Closeds X) :
    (Scheme.IdealSheafData.vanishingIdeal s).comap f =
      Scheme.IdealSheafData.vanishingIdeal (s.preimage f.continuous) := by
  let I := Scheme.IdealSheafData.vanishingIdeal s
  have hs : (I.comap f).support = s.preimage f.continuous := by
    rw [Scheme.IdealSheafData.support_comap]
    rw [show I.support = s from
      SetLike.coe_injective (Scheme.IdealSheafData.coe_support_vanishingIdeal s)]
  change I.comap f = _
  rw [← hs, Scheme.IdealSheafData.vanishingIdeal_support]
  ext V : 2
  rw [Scheme.IdealSheafData.radical_ideal, Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion]
  symm
  apply Ideal.IsRadical.radical
  apply Ideal.IsRadical.comap
  exact PrimeSpectrum.isRadical_vanishingIdeal _

theorem openRestrictReducedClosure : OpenRestrictReducedClosure.{u} := by
  intro U X f _ x
  have h : f ⁻¹' closure ({f x} : Set X) = closure ({x} : Set U) := by
    rw [f.isOpenEmbedding.isOpenMap.preimage_closure_eq_closure_preimage f.continuous,
      ← Set.image_singleton, Set.preimage_image_eq _ f.isOpenEmbedding.injective]
  refine ⟨h, ?_⟩
  rw [reducedClosureIdeal, comap_vanishingIdeal, reducedClosureIdeal]
  congr 1
  exact SetLike.coe_injective h

theorem openRestrictReducedClosureOutside : OpenRestrictReducedClosureOutside.{u} := by
  intro U X f _ y hy
  have h : f ⁻¹' closure ({y} : Set X) = ∅ := by
    rw [f.isOpenEmbedding.isOpenMap.preimage_closure_eq_closure_preimage f.continuous,
      Set.preimage_singleton_eq_empty.mpr hy, closure_empty]
  refine ⟨h, ?_⟩
  rw [reducedClosureIdeal, comap_vanishingIdeal,
    show (Closeds.closure ({y} : Set X)).preimage f.continuous = ⊥ from SetLike.coe_injective h,
    Scheme.IdealSheafData.vanishingIdeal_bot]

open private SchemeFoundations.LineBundles.stalkMap from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles

private lemma moduleCycle_iso [IsNoetherian X] {F G : X.Modules} (e : F ≅ G) (r : ℤ) :
    moduleCycle r F = moduleCycle r G := by
  classical
  let m (x : X) := SchemeFoundations.LineBundles.stalkMap e.hom x
  have hbij (x : X) : Function.Bijective (m x) :=
    ConcreteCategory.bijective_of_isIso
      ((Scheme.Modules.toPresheaf X ⋙ TopCat.Presheaf.stalkFunctor Ab.{u} x).map e.hom)
  let E (x : X) := LinearEquiv.ofBijective (m x) (hbij x)
  have hs : moduleSupport F = moduleSupport G := by
    ext x
    exact ⟨fun h ↦ @Equiv.nontrivial _ _ (E x).symm.toEquiv h,
      fun h ↦ @Equiv.nontrivial _ _ (E x).toEquiv h⟩
  apply Finsupp.ext
  intro x
  change (if x.1 ∈ genericPointsIn (closure (moduleSupport F)) then _ else _) =
    (if x.1 ∈ genericPointsIn (closure (moduleSupport G)) then _ else _)
  rw [hs, (E x.1).length_eq]

open Opposite in
set_option backward.isDefEq.respectTransparency false in
private def restrictPushforwardIso (f : U ⟶ X) [IsOpenImmersion f]
    (i : Z ⟶ X) (j : W ⟶ U) (g : W ⟶ Z) [IsOpenImmersion g]
    (h : IsPullback j g f i) :
    Scheme.Modules.pushforward i ⋙ Scheme.Modules.restrictFunctor f ≅
      Scheme.Modules.restrictFunctor g ⋙ Scheme.Modules.pushforward j := by
  refine SheafOfModules.pushforwardComp _ _ ≪≫ ?_ ≪≫
    (SheafOfModules.pushforwardComp _ _).symm
  let eq (V : U.Opens) : g ''ᵁ j ⁻¹ᵁ V = i ⁻¹ᵁ f ''ᵁ V :=
    IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback h V
  refine SheafOfModules.pushforwardCongr₂ _ (NatIso.ofComponents
    (fun V ↦ eqToIso (eq V))) ?_
  ext V a
  let e : Γ(Z, i ⁻¹ᵁ f ''ᵁ V.unop) ≅ Γ(W, j ⁻¹ᵁ V.unop) :=
    Z.presheaf.mapIso (eqToIso (eq V.unop)).op ≪≫ g.appIso _
  have he : (f.appIso V.unop).inv ≫ i.app _ = j.app V.unop ≫ e.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    simp only [Scheme.Hom.app_eq_appLE, Iso.trans_hom, Functor.mapIso_hom, Iso.op_hom,
      eqToIso.hom, eqToHom_op, Scheme.Hom.appIso_hom', Scheme.Hom.map_appLE, e,
      Scheme.Hom.appLE_comp_appLE, h.w]
  have hc := he =≫ e.hom
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at hc
  have hring : ((f.appIso V.unop).inv ≫ i.app _) ≫
      Z.presheaf.map (eqToHom (eq V.unop)).op = j.app V.unop ≫ (g.appIso _).inv := by
    rw [← cancel_mono (g.appIso _).hom]
    simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id, e, Iso.trans_hom,
      Functor.mapIso_hom, Iso.op_hom, eqToIso.hom, eqToHom_op] using hc
  exact ConcreteCategory.congr_hom hring a

theorem openRestrictClosedCycle : OpenRestrictClosedCycle.{u} := by
  intro k _ U X Z W _ _ p _ _ f _ i _ j _ g h r
  let : IsOpenImmersion g := MorphismProperty.of_isPullback h inferInstance
  rw [closedCycle, openRestrictModuleCycle p f r _ (ChowCycleGroups.closedModuleCoherent i)]
  apply moduleCycle_iso _ r
  exact (restrictPushforwardIso f i j g h).app (SheafOfModules.unit Z.ringCatSheaf) ≪≫
    (Scheme.Modules.pushforward j).mapIso (Scheme.Modules.restrictUnitIso g)

theorem openRestrictClosedCycle_comap : OpenRestrictClosedCycleComap.{u} := by
  intro k _ U X _ _ p _ _ f _ I r
  let g := (I.comapIso f).hom ≫ pullback.snd f I.subschemeι
  have h : IsPullback (I.comap f).subschemeι g f I.subschemeι := by
    refine isPullback_of_isClosedImmersion _ _ _ _ ?_ ?_
    · simp [g]
    · simp
  exact openRestrictClosedCycle p f I.subschemeι (I.comap f).subschemeι g h r

private lemma closedCycle_top [IsNoetherian U] (r : ℤ) :
    closedCycle r (⊤ : U.IdealSheafData).subschemeι = 0 := by
  let i := (⊤ : U.IdealSheafData).subschemeι
  refine ChowCycleGroups.moduleCycleZero r _ (ChowCycleGroups.closedModuleCoherent i) ?_
  intro x hx
  obtain ⟨p, _, hp⟩ := hx
  have he : moduleSupport (closedModule i) = ∅ := by
    rw [ChowCycleGroups.closedModuleSupport, Scheme.IdealSheafData.range_subschemeι,
      Scheme.IdealSheafData.support_top]
    rfl
  exact Set.notMem_empty p.1 (he ▸ p.2)

private lemma openRestrictCycle_single {k : Type u} [Field k] (p : X ⟶ Spec (.of k))
    [LocallyOfFiniteType p] [QuasiCompact p] (f : U ⟶ X) [IsOpenImmersion f] {r : ℤ}
    (x : CyclePoint U r) (hx : HasDimension (pointDim (f x.1)) r) (n : ℤ) :
    openRestrictCycle f r (Finsupp.single ⟨f x.1, hx⟩ n) = Finsupp.single x n := by
  classical
  apply Finsupp.ext
  intro z
  have hz : HasDimension (pointDim (f z.1)) r := by simpa only [openImmersionPointDim p f] using z.2
  rw [openRestrictCycle_apply f _ z hz, Finsupp.single_apply, Finsupp.single_apply]
  have heq : (⟨f x.1, hx⟩ : CyclePoint X r) = ⟨f z.1, hz⟩ ↔ x = z := by
    constructor
    · intro h
      exact Subtype.ext (f.isOpenEmbedding.injective (congrArg Subtype.val h))
    · rintro rfl
      rfl
  simp only [heq]

private lemma openRestrictCycle_single_outside {k : Type u} [Field k] (p : X ⟶ Spec (.of k))
    [LocallyOfFiniteType p] [QuasiCompact p] (f : U ⟶ X) [IsOpenImmersion f] {r : ℤ}
    (y : CyclePoint X r) (hy : y.1 ∉ Set.range f) (n : ℤ) :
    openRestrictCycle f r (Finsupp.single y n) = 0 := by
  classical
  apply Finsupp.ext
  intro z
  have hz : HasDimension (pointDim (f z.1)) r := by simpa only [openImmersionPointDim p f] using z.2
  have hne : y ≠ ⟨f z.1, hz⟩ := fun h ↦ hy ⟨z.1, (congrArg Subtype.val h).symm⟩
  simp only [openRestrictCycle_apply f _ z hz, Finsupp.single_apply, hne, ite_false,
    Finsupp.zero_apply]

theorem openRestrictCartierCut : OpenRestrictCartierCut.{u} := by
  intro k _ U X _ _ p _ _ f _ I r
  apply Finsupp.addHom_ext
  intro y n
  simp only [AddMonoidHom.comp_apply, ambientCut, Finsupp.liftAddHom_apply_single,
    zmultiplesHom_apply, map_zsmul]
  rw [openRestrictClosedCycle_comap p f]
  let cut (J : U.IdealSheafData) := closedCycle (r - 1) J.subschemeι
  change n • cut ((I ⊔ reducedClosureIdeal y.1).comap f) = _
  rw [Scheme.IdealSheafData.comap_sup]
  by_cases hy : y.1 ∈ Set.range f
  · obtain ⟨x, hx⟩ := hy
    have hdim : HasDimension (pointDim x) r := by
      rw [← openImmersionPointDim p f, hx]
      exact y.2
    let z : CyclePoint U r := ⟨x, hdim⟩
    have hI : (reducedClosureIdeal y.1).comap f = reducedClosureIdeal z.1 := by
      rw [← hx]
      exact (openRestrictReducedClosure f x).2
    have hyz : y = ⟨f z.1, hx.symm ▸ y.2⟩ := Subtype.ext hx.symm
    have hsingle : openRestrictCycle f r (Finsupp.single y n) = Finsupp.single z n := by
      rw [hyz, openRestrictCycle_single p f]
    rw [hI, hsingle, Finsupp.liftAddHom_apply_single, zmultiplesHom_apply]
  · rw [(openRestrictReducedClosureOutside f y.1 hy).2, sup_top_eq,
      openRestrictCycle_single_outside p f y hy, map_zero]
    simp only [cut, closedCycle_top, smul_zero]

end

end SchemeFoundations.CartierCycleLocality
