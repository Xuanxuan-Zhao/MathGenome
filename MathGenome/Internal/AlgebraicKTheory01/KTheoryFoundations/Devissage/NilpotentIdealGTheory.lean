import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Devissage.NilpotentIdealGTheory
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Devissage.QuillenDevissage
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.SmallModuleModels
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
import Mathlib.Algebra.Module.Hom
import Mathlib.RingTheory.Ideal.Maps
import Batteries.Tactic.OpenPrivate

open CategoryTheory CategoryTheory.Limits

universe u v

noncomputable section

namespace KTheoryFoundations.Devissage.NilpotentIdeal

open Specs.NilpotentIdeal

variable {R : Type u} [Ring R] (I : Ideal R) [I.IsTwoSided]

private abbrev rightIdeal : Ideal Rᵐᵒᵖ := RingHom.ker (quotientMap I)

private theorem mem_rightIdeal (r : Rᵐᵒᵖ) :
    r ∈ rightIdeal I ↔ r.unop ∈ I := by
  change MulOpposite.op (Ideal.Quotient.mk I r.unop) = 0 ↔ _
  rw [← MulOpposite.op_zero, MulOpposite.op_inj, Ideal.Quotient.eq_zero_iff_mem]

private theorem quotient_noetherian [IsNoetherianRing Rᵐᵒᵖ] :
    IsNoetherianRing (R ⧸ I)ᵐᵒᵖ :=
  isNoetherianRing_of_surjective _ _ (quotientMap I) (quotientMap_surjective I)

private instance full_restrictScalars :
    (ModuleCat.restrictScalars.{v} (quotientMap I)).Full where
  map_surjective {M N} f := by
    let g : M →ₗ[(R ⧸ I)ᵐᵒᵖ] N :=
      { f.hom.toAddMonoidHom with
        map_smul' := by
          intro a x
          obtain ⟨r, rfl⟩ := quotientMap_surjective I a
          exact f.hom.map_smul r x }
    exact ⟨ModuleCat.ofHom g, ModuleCat.hom_ext rfl⟩

private instance full_finiteRestriction : (finiteRestriction.{u,v} I).Full :=
  inferInstanceAs ((Specs.C02Modules.finiteRightModulePropertyValue R).lift
    (Specs.C02Modules.inclusionValue (R ⧸ I) ⋙ ModuleCat.restrictScalars (quotientMap I)) _).Full

private instance faithful_finiteRestriction : (finiteRestriction.{u,v} I).Faithful :=
  inferInstanceAs ((Specs.C02Modules.finiteRightModulePropertyValue R).lift
    (Specs.C02Modules.inclusionValue (R ⧸ I) ⋙ ModuleCat.restrictScalars (quotientMap I)) _).Faithful

omit [I.IsTwoSided] in
private theorem killed_of_injective {X Y : ModuleCat.{v} Rᵐᵒᵖ} (f : X ⟶ Y)
    (hf : Function.Injective f) (hY : Killed I Y) : Killed I X := by
  intro r hr x
  apply hf
  change f.hom (r • x) = f.hom 0
  rw [map_smul, map_zero, hY r hr]

omit [I.IsTwoSided] in
private theorem killed_of_surjective {X Y : ModuleCat.{v} Rᵐᵒᵖ} (f : X ⟶ Y)
    (hf : Function.Surjective f) (hX : Killed I X) : Killed I Y := by
  intro r hr y
  obtain ⟨x, rfl⟩ := hf y
  change r • f.hom x = 0
  rw [← map_smul, hX r hr, map_zero]

private theorem killed_restriction (M : ModuleCat.{v} (R ⧸ I)ᵐᵒᵖ) :
    Killed I ((ModuleCat.restrictScalars (quotientMap I)).obj M) := by
  intro r hr x
  have hq : quotientMap I r = 0 := (mem_rightIdeal I r).mpr hr
  change quotientMap I r • (show M from x) = 0
  rw [hq, zero_smul]

private def quotientAction (M : ModuleCat.{v} Rᵐᵒᵖ) (h : Killed I M) :
    (R ⧸ I)ᵐᵒᵖ →+* AddMonoid.End M :=
  (quotientMap I).liftOfSurjective (quotientMap_surjective I)
    ⟨Module.toAddMonoidEnd Rᵐᵒᵖ M, fun r hr =>
      AddMonoidHom.ext (h r ((mem_rightIdeal I r).mp hr))⟩

private theorem quotientAction_apply (M : ModuleCat.{v} Rᵐᵒᵖ) (h : Killed I M)
    (r : Rᵐᵒᵖ) (x : M) :
    quotientAction I M h (quotientMap I r) x = r • x := by
  exact DFunLike.congr_fun
    ((quotientMap I).liftOfSurjective_comp_apply (quotientMap_surjective I) _ r) x

private theorem finiteRestriction_image (M : FiniteModuleCategory.{u,v} R) :
    (∃ N, Nonempty ((finiteRestriction I).obj N ≅ M)) ↔ Killed I M.obj := by
  constructor
  · rintro ⟨N, ⟨e⟩⟩
    let i := (FiniteModuleCategory.inclusion R).mapIso e
    exact killed_of_surjective I i.hom
      ((ModuleCat.epi_iff_surjective _).mp inferInstance) (killed_restriction I N.obj)
  · intro h
    let : Module (R ⧸ I)ᵐᵒᵖ M.obj := Module.compHom M.obj (quotientAction I M.obj h)
    let N := ModuleCat.of (R ⧸ I)ᵐᵒᵖ M.obj
    let f : M.obj →ₛₗ[quotientMap I] N :=
      { AddMonoidHom.id M.obj with map_smul' := fun r x => (quotientAction_apply I M.obj h r x).symm }
    let : Module.Finite Rᵐᵒᵖ M.obj := M.property
    let Nfin : FiniteModuleCategory.{u,v} (R ⧸ I) :=
      ⟨N, Module.Finite.of_surjective f Function.surjective_id⟩
    let g : ((finiteRestriction I).obj Nfin).obj →ₗ[Rᵐᵒᵖ] M.obj :=
      { AddMonoidHom.id M.obj with map_smul' := quotientAction_apply I M.obj h }
    exact ⟨Nfin, ⟨ObjectProperty.isoMk _ (LinearEquiv.ofBijective g
      Function.bijective_id).toModuleIso⟩⟩

theorem quotientModuleIdentification : QuotientModuleIdentification.{u,v} := by
  intro R _ I _
  exact ⟨inferInstance, inferInstance, finiteRestriction_image I⟩

private abbrev comparison (R : Type u) [Ring R] :=
  SmallFiniteModule.comparison.{u,0} R

private abbrev realize (R : Type u) [Ring R] : SmallFiniteModule R ⥤ ModuleCat.{u} Rᵐᵒᵖ :=
  comparison R ⋙ FiniteModuleCategory.inclusion R

private def smallRestriction : SmallFiniteModule (R ⧸ I) ⥤ SmallFiniteModule R :=
  (comparison (R ⧸ I) ⋙ finiteRestriction I) ⋙ (comparison R).inv

private def restrictionComparison :
    smallRestriction I ⋙ comparison R ≅ comparison (R ⧸ I) ⋙ finiteRestriction I :=
  (Functor.associator _ _ _) ≪≫
    Functor.isoWhiskerLeft _ (comparison R).asEquivalence.counitIso ≪≫ Functor.rightUnitor _

private instance full_smallRestriction : (smallRestriction I).Full := by
  unfold smallRestriction
  infer_instance

private instance faithful_smallRestriction : (smallRestriction I).Faithful := by
  unfold smallRestriction
  infer_instance

private instance additive_finiteRestriction : (finiteRestriction.{u,v} I).Additive where
  map_add := by intros; rfl

private instance additive_smallRestriction : (smallRestriction I).Additive := by
  let e := (comparison R).asEquivalence
  have : e.functor.Additive := (inferInstance : (comparison R).Additive)
  have : (comparison R).inv.Additive := e.inverse_additive
  unfold smallRestriction
  infer_instance

private theorem smallRestriction_image (M : SmallFiniteModule R) :
    InImage (smallRestriction I) M ↔ Killed I ((realize R).obj M) := by
  constructor
  · rintro ⟨N, ⟨e⟩⟩
    refine (finiteRestriction_image I _).mp ⟨(comparison (R ⧸ I)).obj N, ⟨?_⟩⟩
    exact ((restrictionComparison I).app N).symm ≪≫ (comparison R).mapIso e
  · intro h
    obtain ⟨N, ⟨e⟩⟩ := (finiteRestriction_image I ((comparison R).obj M)).mpr h
    let i := (comparison (R ⧸ I)).objObjPreimageIso N
    exact ⟨_, ⟨(comparison R).preimageIso
      ((restrictionComparison I).app _ ≪≫ (finiteRestriction I).mapIso i ≪≫ e)⟩⟩

section Noetherian

variable [IsNoetherianRing Rᵐᵒᵖ]

private instance realize_preservesMonomorphisms : (realize R).PreservesMonomorphisms := by
  let : (FiniteModuleCategory.inclusion.{u,u} R).PreservesMonomorphisms :=
    (finiteRightModuleProperty.{u,u} R).preservesMonomorphisms_ι_of_isNormalEpiCategory
  unfold realize
  infer_instance

private instance realize_preservesEpimorphisms : (realize R).PreservesEpimorphisms := by
  let : (FiniteModuleCategory.inclusion.{u,u} R).PreservesEpimorphisms :=
    (finiteRightModuleProperty.{u,u} R).preservesEpimorphisms_ι_of_isNormalMonoCategory
  unfold realize
  infer_instance

private theorem smallRestriction_closed [IsNoetherianRing (R ⧸ I)ᵐᵒᵖ] :
    ClosedUnderSubquotients (smallRestriction I) := by
  constructor
  · intro X Y i hi hY
    apply (smallRestriction_image I X).mpr
    exact killed_of_injective I ((realize R).map i)
      ((ModuleCat.mono_iff_injective _).mp inferInstance) ((smallRestriction_image I Y).mp hY)
  · intro X Y p hp hX
    apply (smallRestriction_image I Y).mpr
    exact killed_of_surjective I ((realize R).map p)
      ((ModuleCat.epi_iff_surjective _).mp inferInstance) ((smallRestriction_image I X).mp hX)

private theorem finiteRestriction_shortExact [IsNoetherianRing (R ⧸ I)ᵐᵒᵖ]
    {S : ShortComplex (FiniteModuleCategory.{u,v} (R ⧸ I))} (h : S.ShortExact) :
    (S.map (finiteRestriction I)).ShortExact := by
  apply (FiniteModuleCategory.shortExact_iff_map R _).mpr
  have hs := (FiniteModuleCategory.shortExact_iff_map (R ⧸ I) S).mp h
  exact hs.map_of_exact (ModuleCat.restrictScalars (quotientMap I))

open private shortExact_iff_map from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.SmallModuleModels in
private theorem smallRestriction_shortExact [IsNoetherianRing (R ⧸ I)ᵐᵒᵖ]
    {S : ShortComplex (SmallFiniteModule (R ⧸ I))} (h : S.ShortExact) :
    (S.map (smallRestriction I)).ShortExact := by
  apply (shortExact_iff_map (comparison R) _).mpr
  exact ShortComplex.shortExact_of_iso (S.mapNatIso (restrictionComparison I)).symm
    (finiteRestriction_shortExact I (h.map_of_exact (comparison (R ⧸ I))))

end Noetherian

private theorem unop_mem_pow {n : ℕ} {r : Rᵐᵒᵖ} (hr : r ∈ (rightIdeal I)^n) :
    r.unop ∈ I^n := by
  induction n generalizing r with
  | zero => rw [Submodule.pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
  | succ n ih =>
    rw [Submodule.pow_succ] at hr
    rw [Ideal.IsTwoSided.pow_succ]
    exact Submodule.mul_induction_on hr
      (fun a ha b hb => Submodule.mul_mem_mul ((mem_rightIdeal I b).mp hb) (ih ha))
      (fun _ _ hx hy => Submodule.add_mem _ hx hy)

private theorem rightIdeal_pow_eq_bot {n : ℕ} (h : I^n = ⊥) :
    (rightIdeal I)^n = ⊥ := by
  apply le_antisymm _ bot_le
  intro r hr
  have hr' := unop_mem_pow I hr
  rw [h, Submodule.mem_bot] at hr'
  exact (Submodule.mem_bot Rᵐᵒᵖ).mpr (MulOpposite.unop_injective hr')

section Submodules

variable [IsNoetherianRing Rᵐᵒᵖ] {M : SmallFiniteModule R}

private abbrev finiteSubmodule (W : Submodule Rᵐᵒᵖ ((realize R).obj M)) :
    FiniteModuleCategory.{u,u} R :=
  ⟨ModuleCat.of Rᵐᵒᵖ W, by
    let : Module.Finite Rᵐᵒᵖ ((realize R).obj M) := ((comparison R).obj M).property
    infer_instance⟩

private abbrev submoduleModel (W : Submodule Rᵐᵒᵖ ((realize R).obj M)) :
    SmallFiniteModule R :=
  (comparison R).objPreimage (finiteSubmodule W)

private def submoduleModelIso (W : Submodule Rᵐᵒᵖ ((realize R).obj M)) :
    (realize R).obj (submoduleModel W) ≅ ModuleCat.of Rᵐᵒᵖ W :=
  (FiniteModuleCategory.inclusion R).mapIso ((comparison R).objObjPreimageIso (finiteSubmodule W))

private def submoduleArrow (W : Submodule Rᵐᵒᵖ ((realize R).obj M)) :
    submoduleModel W ⟶ M :=
  (realize R).preimage ((submoduleModelIso W).hom ≫ ModuleCat.ofHom W.subtype)

private theorem map_submoduleArrow (W : Submodule Rᵐᵒᵖ ((realize R).obj M)) :
    (realize R).map (submoduleArrow W) = (submoduleModelIso W).hom ≫ ModuleCat.ofHom W.subtype :=
  (realize R).map_preimage _

private instance mono_submoduleArrow (W : Submodule Rᵐᵒᵖ ((realize R).obj M)) :
    Mono (submoduleArrow W) := by
  apply (realize R).mono_of_mono_map
  rw [map_submoduleArrow]
  have : Mono (ModuleCat.ofHom W.subtype) :=
    (ModuleCat.mono_iff_injective _).mpr Subtype.val_injective
  infer_instance

private def submoduleSubobject (W : Submodule Rᵐᵒᵖ ((realize R).obj M)) : Subobject M :=
  Subobject.mk (submoduleArrow W)

private def subobjectRange (V : Subobject M) : Submodule Rᵐᵒᵖ ((realize R).obj M) :=
  ((realize R).map V.arrow).hom.range

omit [IsNoetherianRing Rᵐᵒᵖ] in
private theorem subobjectRange_mk {P : SmallFiniteModule R} (f : P ⟶ M) [Mono f] :
    subobjectRange (Subobject.mk f) = ((realize R).map f).hom.range := by
  have h : (Subobject.mk f).arrow = (Subobject.underlyingIso f).hom ≫ f :=
    (Subobject.underlyingIso_hom_comp_eq_mk f).symm
  simp only [subobjectRange, h, Functor.map_comp, ModuleCat.hom_comp]
  exact LinearMap.range_comp_of_range_eq_top _
    (LinearMap.range_eq_top.mpr ((realize R).mapIso (Subobject.underlyingIso f)).toLinearEquiv.surjective)

private theorem subobjectRange_submodule (W : Submodule Rᵐᵒᵖ ((realize R).obj M)) :
    subobjectRange (submoduleSubobject W) = W := by
  rw [submoduleSubobject, subobjectRange_mk, map_submoduleArrow, ModuleCat.hom_comp]
  exact (LinearMap.range_comp_of_range_eq_top _
    (LinearMap.range_eq_top.mpr (submoduleModelIso W).toLinearEquiv.surjective)).trans
      (Submodule.range_subtype W)

private theorem subobject_le_of_range_le {W V : Subobject M}
    (h : subobjectRange W ≤ subobjectRange V) : W ≤ V := by
  let f := (realize R).map W.arrow
  let g := (realize R).map V.arrow
  let e := LinearEquiv.ofInjective g.hom ((ModuleCat.mono_iff_injective g).mp inferInstance)
  let l := e.symm.toLinearMap.comp (f.hom.codRestrict g.hom.range
    (fun x => h (LinearMap.mem_range_self _ x)))
  apply Subobject.le_of_comm ((realize R).preimage (ModuleCat.ofHom l))
  apply (realize R).map_injective
  rw [Functor.map_comp]
  have hl := (realize R).map_preimage (ModuleCat.ofHom l)
  rw [hl]
  apply ModuleCat.hom_ext
  ext x
  exact congrArg Subtype.val (e.apply_symm_apply ⟨f.hom x, h (LinearMap.mem_range_self _ x)⟩)

private theorem submoduleSubobject_mono {W V : Submodule Rᵐᵒᵖ ((realize R).obj M)}
    (h : W ≤ V) : submoduleSubobject W ≤ submoduleSubobject V :=
  subobject_le_of_range_le (by simpa only [subobjectRange_submodule] using h)

private theorem submoduleSubobject_bot :
    submoduleSubobject (⊥ : Submodule Rᵐᵒᵖ ((realize R).obj M)) = ⊥ := by
  rw [submoduleSubobject, Subobject.mk_eq_bot_iff_zero]
  apply (realize R).map_injective
  rw [Functor.map_zero]
  apply ModuleCat.hom_ext
  ext x
  let W : Submodule Rᵐᵒᵖ ((realize R).obj M) := ⊥
  have hr := LinearMap.mem_range_self ((realize R).map (submoduleArrow W)).hom x
  have hR := (subobjectRange_mk (submoduleArrow W)).symm.trans (subobjectRange_submodule W)
  rw [hR] at hr
  exact (Submodule.mem_bot Rᵐᵒᵖ).mp hr

private theorem submoduleSubobject_top :
    submoduleSubobject (⊤ : Submodule Rᵐᵒᵖ ((realize R).obj M)) = ⊤ :=
  le_antisymm le_top (subobject_le_of_range_le
    (by rw [subobjectRange_submodule]; exact le_top))

private theorem killed_layerQuotient {W V : Subobject M} (h : W ≤ V)
    (hI : rightIdeal I • subobjectRange V ≤ subobjectRange W) :
    Killed I ((realize R).obj (layerQuotient h)) := by
  let a := (realize R).map (Subobject.ofLE W V h)
  let b := (realize R).map (cokernel.π (Subobject.ofLE W V h))
  let i := (realize R).map V.arrow
  let j := (realize R).map W.arrow
  have ha : a ≫ i = j :=
    ((realize R).map_comp _ _).symm.trans
      (congrArg (fun f => (realize R).map f) (Subobject.ofLE_arrow h))
  have hab : a ≫ b = 0 :=
    ((realize R).map_comp _ _).symm.trans
      ((congrArg (fun f => (realize R).map f) (cokernel.condition (Subobject.ofLE W V h))).trans
        ((realize R).map_zero _ _))
  intro r hr y
  obtain ⟨x, rfl⟩ := (ModuleCat.epi_iff_surjective b).mp inferInstance y
  have hx : i.hom (r • x) ∈ j.hom.range := by
    rw [map_smul]
    exact hI (Submodule.smul_mem_smul ((mem_rightIdeal I r).mpr hr)
      (LinearMap.mem_range_self _ x))
  obtain ⟨z, hz⟩ := hx
  have hz' : a.hom z = r • x := (ModuleCat.mono_iff_injective i).mp inferInstance (by
    change (a ≫ i) z = i.hom (r • x)
    rw [ha]
    exact hz)
  change r • b.hom x = 0
  rw [← map_smul, ← hz']
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hab) z

end Submodules

section Filtration

variable [IsNoetherianRing Rᵐᵒᵖ]

/-- The submodules (MI^j), written using left actions of the opposite ring. -/
private def powerSubmodule (M : SmallFiniteModule R) (j : ℕ) :
    Submodule Rᵐᵒᵖ ((realize R).obj M) :=
  (rightIdeal I)^j • ⊤

omit [IsNoetherianRing Rᵐᵒᵖ] in
private theorem powerSubmodule_succ (M : SmallFiniteModule R) (j : ℕ) :
    powerSubmodule I M (j + 1) = rightIdeal I • powerSubmodule I M j := by
  unfold powerSubmodule
  rw [Ideal.IsTwoSided.pow_succ, Submodule.mul_smul]

private theorem powerSubmodule_filtered (hI : IsNilpotent I) (M : SmallFiniteModule R) :
    FilteredBy (smallRestriction I) M ⊤ := by
  let V := fun j => submoduleSubobject (powerSubmodule I M j)
  have hV (j : ℕ) : V (j + 1) ≤ V j :=
    submoduleSubobject_mono (by rw [powerSubmodule_succ]; exact Submodule.smul_le_right)
  have hQ (j : ℕ) : InImage (smallRestriction I) (layerQuotient (hV j)) := by
    apply (smallRestriction_image I _).mpr
    apply killed_layerQuotient I
    change rightIdeal I • subobjectRange (submoduleSubobject (powerSubmodule I M j)) ≤
      subobjectRange (submoduleSubobject (powerSubmodule I M (j + 1)))
    rw [subobjectRange_submodule, subobjectRange_submodule, powerSubmodule_succ]
  have descend (n : ℕ) (h : FilteredBy (smallRestriction I) M (V n)) :
      FilteredBy (smallRestriction I) M (V 0) := by
    induction n with
    | zero => exact h
    | succ j ih => exact ih (.step (hV j) h (hQ j))
  obtain ⟨n, hn⟩ := hI
  have hbot : V n = ⊥ := by
    change submoduleSubobject (powerSubmodule I M n) = ⊥
    rw [powerSubmodule, rightIdeal_pow_eq_bot I hn, Submodule.bot_smul, submoduleSubobject_bot]
  have htop : V 0 = ⊤ := by
    change submoduleSubobject (powerSubmodule I M 0) = ⊤
    rw [powerSubmodule, Submodule.pow_zero, Ideal.one_eq_top, Submodule.top_smul, submoduleSubobject_top]
  rw [← htop]
  exact descend n (hbot.symm ▸ .zero)

end Filtration

theorem nilpotentIdealGTheory : NilpotentIdealGTheory.{u} := by
  intro R _ _ I _ hI
  let : IsNoetherianRing (R ⧸ I)ᵐᵒᵖ := quotient_noetherian I
  let S := SmallFiniteModule.exactStructure (R ⧸ I)
  let T := SmallFiniteModule.exactStructure R
  have hS : IsAbelianExactStructure S := fun _ => Iff.rfl
  have hT : IsAbelianExactStructure T := fun _ => Iff.rfl
  have hF : Specs.C01.isExactFunctorValue S T (smallRestriction I) :=
    ⟨inferInstance, fun {_} h => smallRestriction_shortExact I h⟩
  refine ⟨inferInstance, inferInstance, inferInstance, S, T, hS, hT,
    smallRestriction I, ⟨restrictionComparison I⟩, inferInstance, inferInstance,
    smallRestriction_image I, smallRestriction_closed I, powerSubmodule_filtered I hI, hF,
    QuillenKSpace.exactMaps hF, ?_⟩
  exact spaceMap_homotopyInverse hS hT (smallRestriction_closed I) hF
    (powerSubmodule_filtered I hI)

end KTheoryFoundations.Devissage.NilpotentIdeal
