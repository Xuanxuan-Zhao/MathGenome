import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.TransferInstance
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.SheavesOnBasis
import Mathlib.CategoryTheory.Sites.DenseSubsite.InducedTopology
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

noncomputable section

namespace SchemeFoundations.BasisSheaves

universe u v r

variable {X : TopCat.{u}} {B : Set (Opens X)}

private instance : (inclusion B).Full where
  map_surjective f := ⟨homOfLE f.le, Subsingleton.elim _ _⟩

private instance : (inclusion B).Faithful where
  map_injective _ := Subsingleton.elim _ _

private lemma basisRange : Set.range (inclusion B).obj = B := by
  ext U
  exact ⟨fun ⟨V, h⟩ => h ▸ V.property, fun h => ⟨⟨U, h⟩, rfl⟩⟩

private lemma coverDense (hB : Opens.IsBasis B) :
    (inclusion B).IsCoverDense (Opens.grothendieckTopology X) :=
  (TopCat.Opens.coverDense_iff_isBasis _).2 (basisRange.symm ▸ hB)

private lemma coverBelow (hB : Opens.IsBasis B) (U : Opens X) :
    U ≤ ⨆ V : {V : B // V.1 ≤ U}, V.1.1 := by
  intro x hx
  obtain ⟨V, hV, hxV, hVU⟩ := (Opens.isBasis_iff_nbhd.mp hB) hx
  exact Opens.mem_iSup.mpr ⟨⟨⟨V, hV⟩, hVU⟩, hxV⟩

/-- Convert a covering sieve to the cover indexed by its arrows. -/
private lemma basisToSite (hB : Opens.IsBasis B) {F : Bᵒᵖ ⥤ Type v}
    (hF : BasisGluing B F) :
    Presheaf.IsSheaf ((inclusion B).restrictedTopology (Opens.grothendieckTopology X)) F := by
  let := coverDense hB
  rw [isSheaf_iff_isSheaf_of_type]
  intro U S hS s hs
  let ι := Σ V : B, {f : V ⟶ U // S f}
  have hc : U.1 ≤ ⨆ i : ι, i.1.1 := by
    intro x hx
    obtain ⟨V, f, ⟨W, g, j, hg, _⟩, hxV⟩ :=
      (Functor.mem_restrictedTopology_iff.mp hS) x hx
    exact Opens.mem_iSup.mpr ⟨⟨W, g, hg⟩, j.le hxV⟩
  obtain ⟨t, ht, hu⟩ := hF U (ι := ι) (fun i => i.1) (fun i => i.2.1.le) hc
      (fun i => s i.2.1 i.2.2)
      (fun i j W hi hj => hs (homOfLE hi) (homOfLE hj) i.2.2 j.2.2
        (Subsingleton.elim _ _))
  exact ⟨t, fun V f hf => ht ⟨V, f, hf⟩, fun t' ht' => hu t' (fun i => ht' i.2.1 i.2.2)⟩

section Concrete

variable {C : Type*} [Category* C] {FC : C → C → Type*} {CC : C → Type v}
  [∀ A D, FunLike (FC A D) (CC A) (CC D)] [ConcreteCategory C FC]

private lemma restrictRestrict (G : X.Presheaf C) {U V W : Opens X} (hW : W ≤ V)
    (hV : V ≤ U) (s : ToType (G.obj (op U))) :
    G.map (homOfLE hW).op (G.map (homOfLE hV).op s) =
      G.map (homOfLE (hW.trans hV)).op s := by
  rw [← ConcreteCategory.comp_apply, ← G.map_comp]
  rfl

private lemma restrictSelf (G : X.Presheaf C) (U : Opens X)
    (s : ToType (G.obj (op U))) :
    G.map (homOfLE (le_rfl : U ≤ U)).op s = s := by
  have h : (homOfLE (le_rfl : U ≤ U)).op = 𝟙 (op U) := Subsingleton.elim _ _
  exact (ConcreteCategory.congr_hom
    ((congrArg (fun j => G.map j) h).trans (G.map_id _)) s).trans
      (ConcreteCategory.id_apply s)

variable [HasLimitsOfSize.{u, u} C] [(forget C).ReflectsIsomorphisms]
  [PreservesLimitsOfSize.{u, u} (forget C)]

private lemma separateOnBasis (hB : Opens.IsBasis B) (G : X.Sheaf C) (U : Opens X)
    (s t : ToType (G.obj.obj (op U)))
    (h : ∀ (V : B) (hV : V.1 ≤ U),
      G.obj.map (homOfLE hV).op s = G.obj.map (homOfLE hV).op t) : s = t :=
  G.eq_of_locally_eq' (fun V : {V : B // V.1 ≤ U} => V.1.1) U
    (fun V => homOfLE V.2) (coverBelow hB U) s t (fun V => h V.1 V.2)

set_option backward.isDefEq.respectTransparency false in
private lemma basisGluingOfSheaf (hB : Opens.IsBasis B) (G : X.Sheaf C) :
    BasisGluing B (((inclusion B).op ⋙ G.obj) ⋙ forget C) := by
  intro U ι V hV hc s hs
  apply G.existsUnique_gluing' (fun i => (V i).1) U.1 (fun i => homOfLE (hV i)) hc s
  intro i j
  apply separateOnBasis hB G
  intro W hW
  exact (restrictRestrict G.obj hW inf_le_left (s i)).trans
    ((hs i j W (hW.trans inf_le_left) (hW.trans inf_le_right)).trans
      (restrictRestrict G.obj hW inf_le_right (s j)).symm)

set_option backward.isDefEq.respectTransparency false in
private lemma readFamilyBijectiveOfSheaf (hB : Opens.IsBasis B) (G : X.Sheaf C)
    (U : Opens X) : Function.Bijective (readFamily (𝟙 ((inclusion B).op ⋙ G.obj)) U) := by
  constructor
  · intro s t h
    apply separateOnBasis hB G U s t
    intro V hV
    have hh := congrArg (fun f => f.val V hV) h
    change (𝟙 (G.obj.obj (op V.1))) (G.obj.map (homOfLE hV).op s) =
      (𝟙 (G.obj.obj (op V.1))) (G.obj.map (homOfLE hV).op t) at hh
    simpa only [ConcreteCategory.id_apply] using hh
  · intro s
    let V : {V : B // V.1 ≤ U} → Opens X := fun V => V.1.1
    have hc : TopCat.Presheaf.IsCompatible G.obj V (fun i => s.val i.1 i.2) := by
      intro i j
      apply separateOnBasis hB G
      intro W hW
      exact (restrictRestrict G.obj hW inf_le_left (s.val i.1 i.2)).trans
        ((s.property i.1 W i.2 (hW.trans inf_le_left)).trans
          ((s.property j.1 W j.2 (hW.trans inf_le_right)).symm.trans
            (restrictRestrict G.obj hW inf_le_right (s.val j.1 j.2)).symm))
    obtain ⟨t, ht, _⟩ := G.existsUnique_gluing' V U (fun i => homOfLE i.2)
      (coverBelow hB U) (fun i => s.val i.1 i.2) hc
    exact ⟨t, Subtype.ext (funext fun V => funext fun hV => by
      change (𝟙 (G.obj.obj (op V.1))) (G.obj.map (homOfLE hV).op t) = s.val V hV
      simpa only [ConcreteCategory.id_apply] using ht ⟨V, hV⟩)⟩

end Concrete

private lemma uniqueLiftHom {A D : Type*} [Category* A] [Category* D]
    {K : A ⥤ D} (hK : K.FullyFaithful) {G H : A} (f : K.obj G ⟶ K.obj H) :
    ∃! g : G ⟶ H, K.map g = f :=
  ⟨hK.preimage f, hK.map_preimage f, fun _ h => hK.map_injective (h.trans (hK.map_preimage f).symm)⟩

private lemma uniqueLiftIso {A D : Type*} [Category* A] [Category* D]
    {K : A ⥤ D} (hK : K.FullyFaithful) {G H : A} {F : D}
    (e : K.obj G ≅ F) (d : K.obj H ≅ F) :
    ∃! g : G ≅ H, K.map g.hom ≫ d.hom = e.hom := by
  refine ⟨hK.preimageIso (e ≪≫ d.symm), ?_, ?_⟩
  · change K.map (hK.preimage (e.hom ≫ d.inv)) ≫ d.hom = e.hom
    simp
  · intro g hg
    apply Iso.ext
    apply hK.map_injective
    change K.map g.hom = K.map (hK.preimage (e.hom ≫ d.inv))
    rw [hK.map_preimage]
    rw [← hg, Category.assoc, d.hom_inv_id, Category.comp_id]

section Concrete

variable {C : Type*} [Category* C] {FC : C → C → Type*} {CC : C → Type v}
  [∀ A D, FunLike (FC A D) (CC A) (CC D)] [ConcreteCategory C FC]
  [HasLimitsOfSize.{u, u} C] [(forget C).ReflectsIsomorphisms]
  [PreservesLimitsOfSize.{u, u} (forget C)]

private abbrev restrictSheaves :=
  sheafToPresheaf (Opens.grothendieckTopology X) C ⋙
    (Functor.whiskeringLeft _ _ C).obj (inclusion B).op

private def restrictionFullyFaithful (hB : Opens.IsBasis B) :
    (restrictSheaves (B := B) (C := C)).FullyFaithful := by
  letI := coverDense hB
  refine ⟨fun {G H} f => ⟨Functor.IsCoverDense.restrictHomEquivHom
    (G := inclusion B) (ℱ := G.obj) (ℱ' := H) f⟩, ?_, ?_⟩
  · intro G H f
    exact (Functor.IsCoverDense.restrictHomEquivHom
      (G := inclusion B) (ℱ := G.obj) (ℱ' := H)).symm_apply_apply f
  · intro G H f
    apply ObjectProperty.hom_ext
    exact (Functor.IsCoverDense.restrictHomEquivHom
      (G := inclusion B) (ℱ := G.obj) (ℱ' := H)).apply_symm_apply f.hom

set_option backward.isDefEq.respectTransparency false in
private def mapFamilies {F H : Bᵒᵖ ⥤ C} (e : F ≅ H) (U : Opens X) :
    Families (F ⋙ forget C) U ≃ Families (H ⋙ forget C) U := by
  let map {F H : Bᵒᵖ ⥤ C} (f : F ⟶ H) (s : Families (F ⋙ forget C) U) :
      Families (H ⋙ forget C) U :=
    ⟨fun V hV => f.app (op V) (s.val V hV), by
      intro V W hV hW
      change H.map (homOfLE hW : W ⟶ V).op (f.app (op V) (s.val V hV)) =
        f.app (op W) (s.val W (hW.trans hV))
      rw [← ConcreteCategory.comp_apply, ← f.naturality, ConcreteCategory.comp_apply]
      exact congrArg (fun x => f.app (op W) x) (s.property V W hV hW)⟩
  refine ⟨map e.hom, map e.inv, ?_, ?_⟩
  · intro s
    apply Subtype.ext
    funext V hV
    exact (ConcreteCategory.comp_apply (e.hom.app (op V)) (e.inv.app (op V))
      (s.val V hV)).symm.trans (by simp)
  · intro s
    apply Subtype.ext
    funext V hV
    exact (ConcreteCategory.comp_apply (e.inv.app (op V)) (e.hom.app (op V))
      (s.val V hV)).symm.trans (by simp)

set_option backward.isDefEq.respectTransparency false in
private lemma readFamilyBijective (hB : Opens.IsBasis B) (G : X.Sheaf C) {F : Bᵒᵖ ⥤ C}
    (e : (inclusion B).op ⋙ G.obj ≅ F) (U : Opens X) :
    Function.Bijective (readFamily e.hom U) := by
  have hh : readFamily e.hom U = (mapFamilies e U) ∘
      readFamily (𝟙 ((inclusion B).op ⋙ G.obj)) U := by
    funext s
    apply Subtype.ext
    funext V hV
    change e.hom.app (op V) (G.obj.map (homOfLE hV).op s) =
      e.hom.app (op V) ((𝟙 (G.obj.obj (op V.1))) (G.obj.map (homOfLE hV).op s))
    rw [ConcreteCategory.id_apply]
  rw [hh]
  exact (mapFamilies e U).bijective.comp (readFamilyBijectiveOfSheaf hB G U)

/-- The pointwise right Kan extension is a sheaf by cocontinuity of the basis inclusion. -/
private lemma algebraicExtension : AlgebraicExtension.{u} C := by
  intro X B hB
  let I := inclusion B
  let K := Opens.grothendieckTopology X
  let J := I.restrictedTopology K
  let := coverDense hB
  have hRes := restrictionFullyFaithful (C := C) hB
  refine ⟨fun G => ⟨basisGluingOfSheaf hB G, readFamilyBijectiveOfSheaf hB G⟩,
    fun G H f => uniqueLiftHom hRes f, ?_⟩
  intro F hF
  let F₀ : Sheaf J C := ⟨F, (Presheaf.isSheaf_iff_isSheaf_comp J F (forget C)).2
    (basisToSite hB hF)⟩
  let G : X.Sheaf C := (I.sheafPushforwardCocontinuous C J K).obj F₀
  let counit := (inclusion B).op.ranCounit.app F
  let hcounit : IsIso counit := by apply NatIso.isIso_of_isIso_app
  let e : I.op ⋙ G.obj ≅ F := @asIso _ _ _ _ counit hcounit
  exact ⟨G, e, readFamilyBijective hB G e, fun H d => uniqueLiftIso hRes (G := G) (H := H) e d⟩

private lemma emptySubsingleton (G : X.Sheaf C) :
    Subsingleton (ToType (G.obj.obj (op ⊥))) := by
  refine ⟨fun s t => G.eq_of_locally_eq' (fun i : PEmpty.{u + 1} => i.elim) ⊥
    (fun i => i.elim) bot_le s t (fun i => i.elim)⟩

end Concrete

theorem commRingExtension : commRingExtensionType.{u, v} := algebraicExtension

theorem fixedModuleExtension : fixedModuleExtensionType.{u, v, r} := by
  intro A _
  let : HasLimitsOfSize.{u, u} (ModuleCat.{max u v} A) := ModuleCat.hasLimitsOfSize.{u, u, max u v, r}
  intro X B hB
  exact algebraicExtension (C := ModuleCat.{max u v} A) (X := X) B hB

theorem emptyRing : emptyRingType.{u, v} := fun G => emptySubsingleton G

theorem emptyFixedModule : emptyFixedModuleType.{u, v, r} :=
  fun A _ G => by
    let : HasLimitsOfSize.{u, u} (ModuleCat.{max u v} A) := ModuleCat.hasLimitsOfSize.{u, u, max u v, r}
    exact emptySubsingleton G

theorem emptyVaryingModule : emptyVaryingModuleType.{u, v, r} :=
  fun R G => emptySubsingleton ((SheafOfModules.toSheaf (baseRing R)).obj G)

section Modules

variable {R : X.Presheaf RingCat.{r}}
variable (M : PresheafOfModules.{max u v} ((inclusion B).op ⋙ R))

private abbrev familyComponent (U : Opens X) (V : B) (hV : V.1 ≤ U) :=
  (ModuleCat.restrictScalars (R.map (homOfLE hV).op).hom).obj (M.obj (op V))

set_option backward.isDefEq.respectTransparency false in
/-- Compatibility cuts out a submodule for the scalar action by restriction from U. -/
private def familySubmodule (U : Opens X) :
    Submodule (R.obj (op U)) (∀ V : {V : B // V.1 ≤ U}, familyComponent M U V.1 V.2) where
  carrier := {s | ∀ (V W : B) (hV : V.1 ≤ U) (hW : W.1 ≤ V.1),
    M.map (homOfLE hW : W ⟶ V).op (s ⟨V, hV⟩) = s ⟨W, hW.trans hV⟩}
  zero_mem' := by
    intro V W hV hW
    exact map_zero (M.map (homOfLE hW : W ⟶ V).op).hom
  add_mem' := by
    intro s t hs ht V W hV hW
    change M.map (homOfLE hW : W ⟶ V).op (s ⟨V, hV⟩ + t ⟨V, hV⟩) =
      s ⟨W, hW.trans hV⟩ + t ⟨W, hW.trans hV⟩
    exact (map_add (M.map (homOfLE hW : W ⟶ V).op).hom _ _).trans
      (congrArg₂ (· + ·) (hs V W hV hW) (ht V W hV hW))
  smul_mem' := by
    intro a s hs V W hV hW
    change M.map (homOfLE hW : W ⟶ V).op (R.map (homOfLE hV).op a • s ⟨V, hV⟩) =
      R.map (homOfLE (hW.trans hV)).op a • s ⟨W, hW.trans hV⟩
    exact (M.map_smul (homOfLE hW : W ⟶ V).op _ _).trans
      (congrArg₂ (· • ·) (restrictRestrict R hW hV a) (hs V W hV hW))

private def asSubmodule (U : Opens X) :
    Families (M.presheaf ⋙ forget _) U ≃ familySubmodule M U where
  toFun s := ⟨fun V => s.val V.1 V.2, s.property⟩
  invFun s := ⟨fun V h => s.val ⟨V, h⟩, s.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable (G : X.Sheaf Ab.{max u v}) (e : (inclusion B).op ⋙ G.obj ≅ M.presheaf)

private abbrev evalBasis (U : Opens X) (s : G.obj.obj (op U)) (V : B) (hV : V.1 ≤ U) :
    M.obj (op V) :=
  (readFamily e.hom U s).val V hV

private lemma evalBasis_restrict {U W : Opens X} (hW : W ≤ U)
    (s : G.obj.obj (op U)) (V : B) (hV : V.1 ≤ W) :
    evalBasis M G e W (G.obj.map (homOfLE hW).op s) V hV =
      evalBasis M G e U s V (hV.trans hW) :=
  congrArg (e.hom.app (op V)) (restrictRestrict G.obj hV hW s)

private def familyAddEquiv (hB : Opens.IsBasis B) (U : Opens X) :
    G.obj.obj (op U) ≃+ familySubmodule M U where
  toEquiv := (Equiv.ofBijective (readFamily e.hom U)
    (readFamilyBijective hB G e U)).trans (asSubmodule M U)
  map_add' s t := by
    apply Subtype.ext
    funext V
    rcases V with ⟨V, hV⟩
    change e.hom.app (op V) (G.obj.map (homOfLE hV).op (s + t)) =
      e.hom.app (op V) (G.obj.map (homOfLE hV).op s) +
      e.hom.app (op V) (G.obj.map (homOfLE hV).op t)
    rw [map_add, map_add]

private abbrev familyAction (hB : Opens.IsBasis B) (U : (Opens X)ᵒᵖ) :
    Module (R.obj U) (G.obj.obj U) :=
  (familyAddEquiv M G e hB U.unop).module (R.obj U)

private lemma evalBasis_smul (hB : Opens.IsBasis B) (U : Opens X) (a : R.obj (op U))
    (s : G.obj.obj (op U)) (V : B) (hV : V.1 ≤ U) :
    letI := familyAction M G e hB (op U)
    evalBasis M G e U (a • s) V hV = R.map (homOfLE hV).op a • evalBasis M G e U s V hV := by
  let := familyAction M G e hB (op U)
  exact congrArg (fun x : familySubmodule M U => x.val ⟨V, hV⟩)
    (((familyAddEquiv M G e hB U).linearEquiv (R.obj (op U))).map_smul a s)

set_option backward.isDefEq.respectTransparency false in
private def extendModulePresheaf (hB : Opens.IsBasis B) : PresheafOfModules.{max u v} R := by
  letI := familyAction M G e hB
  refine PresheafOfModules.ofPresheaf G.obj ?_
  intro U W f a s
  apply (readFamilyBijective hB G e W.unop).injective
  apply Subtype.ext
  funext V hV
  have hf : W.unop ≤ U.unop := f.unop.le
  change evalBasis M G e W.unop (G.obj.map (homOfLE hf).op (a • s)) V hV =
    evalBasis M G e W.unop (R.map (homOfLE hf).op a • G.obj.map (homOfLE hf).op s) V hV
  rw [evalBasis_restrict, evalBasis_smul M G e hB U.unop,
    evalBasis_smul M G e hB W.unop, evalBasis_restrict, restrictRestrict]

end Modules

section ModuleMorphisms

variable {R : X.Sheaf CommRingCat.{max u r}}
variable {G H : SheafOfModules.{max u v} (baseRing R)}

private lemma abNaturality {D : Type*} [Category* D] {F G : D ⥤ Ab.{v}}
    (a : F ⟶ G) {U W : D} (i : U ⟶ W) (s : F.obj U) :
    G.map i (a.app U s) = a.app W (F.map i s) :=
  (ConcreteCategory.comp_apply _ _ _).symm.trans
    ((ConcreteCategory.congr_hom (a.naturality i).symm s).trans
      (ConcreteCategory.comp_apply _ _ _))

private abbrev moduleBasisAbMap
    (f : (restrictModules (B := B) R).obj G ⟶ (restrictModules (B := B) R).obj H) :
    (inclusion B).op ⋙ G.val.presheaf ⟶ (inclusion B).op ⋙ H.val.presheaf :=
  (PresheafOfModules.toPresheaf _).map f

set_option backward.isDefEq.respectTransparency false in
/-- The extension of an additive map is linear because its basis restrictions are linear. -/
private lemma moduleHomLinearity (hB : Opens.IsBasis B)
    (f : (restrictModules (B := B) R).obj G ⟶ (restrictModules (B := B) R).obj H)
    (a : G.val.presheaf ⟶ H.val.presheaf)
    (ha : (inclusion B).op.whiskerLeft a = moduleBasisAbMap f)
    (U : (Opens X)ᵒᵖ) (r : (baseRing R).obj.obj U) (s : G.val.obj U) :
    a.app U (r • s) = r • a.app U s := by
  apply separateOnBasis hB ((SheafOfModules.toSheaf (baseRing R)).obj H) U.unop
  intro V hV
  let i : U ⟶ op V.1 := (homOfLE hV).op
  change H.val.map i (a.app U (r • s)) = H.val.map i (r • a.app U s)
  have h := congrArg (fun b => b.app (op V)) ha
  have hloc (m : G.val.obj (op V.1)) : a.app (op V.1) m = f.app (op V) m :=
    ConcreteCategory.congr_hom h m
  calc
    H.val.map i (a.app U (r • s)) = a.app (op V.1) (G.val.map i (r • s)) :=
      abNaturality a i (r • s)
    _ = f.app (op V) (((baseRing R).obj.map i r) • G.val.map i s) := by
      rw [hloc, G.val.map_smul]
    _ = ((baseRing R).obj.map i r) • a.app (op V.1) (G.val.map i s) :=
      ((f.app (op V)).hom.map_smul _ _).trans (congrArg (_ • ·) (hloc _).symm)
    _ = H.val.map i (r • a.app U s) :=
      (congrArg (_ • ·) (abNaturality a i s).symm).trans (H.val.map_smul i r _).symm

set_option backward.isDefEq.respectTransparency false in
private def liftModuleHom (hB : Opens.IsBasis B)
    (f : (restrictModules (B := B) R).obj G ⟶ (restrictModules (B := B) R).obj H) :
    G ⟶ H := by
  let L := restrictionFullyFaithful (C := Ab.{max u v}) hB
  let a := L.preimage (X := (SheafOfModules.toSheaf _).obj G)
    (Y := (SheafOfModules.toSheaf _).obj H) (moduleBasisAbMap f)
  have ha : (inclusion B).op.whiskerLeft a.hom = moduleBasisAbMap f := L.map_preimage _
  exact ⟨PresheafOfModules.homMk a.hom (moduleHomLinearity hB f a.hom ha)⟩

set_option backward.isDefEq.respectTransparency false in
private lemma liftModuleHom_spec (hB : Opens.IsBasis B)
    (f : (restrictModules (B := B) R).obj G ⟶ (restrictModules (B := B) R).obj H) :
    (restrictModules (B := B) R).map (liftModuleHom hB f) = f := by
  let L := restrictionFullyFaithful (C := Ab.{max u v}) hB
  have ha := L.map_preimage (X := (SheafOfModules.toSheaf _).obj G)
    (Y := (SheafOfModules.toSheaf _).obj H) (moduleBasisAbMap f)
  apply PresheafOfModules.hom_ext
  intro V
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  have he := congrArg (fun b => b.app V) ha
  exact ConcreteCategory.congr_hom (C := Ab.{max u v}) he s

set_option backward.isDefEq.respectTransparency false in
private lemma restrictModuleHom_injective (hB : Opens.IsBasis B) {g h : G ⟶ H}
    (hh : (restrictModules (B := B) R).map g = (restrictModules (B := B) R).map h) :
    g = h := by
  let L := restrictionFullyFaithful (C := Ab.{max u v}) hB
  have ha : (SheafOfModules.toSheaf _).map g = (SheafOfModules.toSheaf _).map h :=
    L.map_injective (congrArg moduleBasisAbMap hh)
  exact (SheafOfModules.toSheaf _).map_injective ha

private def moduleRestrictionFullyFaithful (hB : Opens.IsBasis B)
    (R : X.Sheaf CommRingCat.{max u r}) : (restrictModules (B := B) R).FullyFaithful where
  preimage f := liftModuleHom hB f
  map_preimage f := liftModuleHom_spec hB f
  preimage_map _ := restrictModuleHom_injective hB (liftModuleHom_spec hB _)

end ModuleMorphisms

section VaryingExtension

variable (hB : Opens.IsBasis B) (R : X.Sheaf CommRingCat.{max u r})
variable (M : PresheafOfModules.{max u v} ((inclusion B).op ⋙ (baseRing R).obj))
variable (G : X.Sheaf Ab.{max u v}) (e : (inclusion B).op ⋙ G.obj ≅ M.presheaf)

private def moduleSheaf : SheafOfModules.{max u v} (baseRing R) :=
  ⟨extendModulePresheaf M G e hB, G.property⟩

set_option backward.isDefEq.respectTransparency false in
private def moduleComparisonHom :
    (restrictModules (B := B) R).obj (moduleSheaf hB R M G e) ⟶ M := by
  refine PresheafOfModules.homMk (by exact e.hom) ?_
  intro V a s
  let := familyAction M G e hB (op V.unop.1)
  change e.hom.app V (a • s) = a • e.hom.app V s
  have h := evalBasis_smul M G e hB V.unop.1 a s V.unop le_rfl
  change e.hom.app V (G.obj.map (homOfLE le_rfl).op (a • s)) =
    (show ((inclusion B).op ⋙ (baseRing R).obj).obj V from
      (baseRing R).obj.map (homOfLE le_rfl).op a) •
      (show M.obj V from e.hom.app V (G.obj.map (homOfLE le_rfl).op s)) at h
  exact (congrArg (e.hom.app V) (restrictSelf G.obj V.unop.1 (a • s))).symm.trans
    (h.trans (congrArg₂ (· • ·) (restrictSelf (baseRing R).obj V.unop.1 a)
      (congrArg (e.hom.app V) (restrictSelf G.obj V.unop.1 s))))

set_option backward.isDefEq.respectTransparency false in
private def moduleComparison :
    (restrictModules (B := B) R).obj (moduleSheaf hB R M G e) ≅ M := by
  let f := moduleComparisonHom hB R M G e
  have hi (V : Bᵒᵖ) : IsIso (f.app V) := by
    apply (ConcreteCategory.isIso_iff_bijective _).2
    exact (ConcreteCategory.isIso_iff_bijective (e.hom.app V)).1 inferInstance
  exact PresheafOfModules.isoMk (fun V => @asIso _ _ _ _ (f.app V) (hi V))
    (by intro U W j; exact f.naturality j)

set_option backward.isDefEq.respectTransparency false in
theorem varyingModuleExtension : varyingModuleExtensionType.{u, v, r} := by
  intro X B hB R
  change _ ∧ _ ∧ _
  refine ⟨fun G => ⟨basisGluingOfSheaf hB ((SheafOfModules.toSheaf _).obj G),
      readFamilyBijectiveOfSheaf hB ((SheafOfModules.toSheaf _).obj G)⟩,
    fun G H f => uniqueLiftHom (moduleRestrictionFullyFaithful hB R) f, ?_⟩
  intro M hM
  obtain ⟨G, e, _, _⟩ := (algebraicExtension (C := Ab.{max u v}) B hB).2.2 M.presheaf hM
  refine ⟨moduleSheaf hB R M G e, moduleComparison hB R M G e,
    fun U => ?_, fun H d => ?_⟩
  · convert readFamilyBijective hB G e U using 1 <;> rfl
  · exact uniqueLiftIso (moduleRestrictionFullyFaithful hB R) (moduleComparison hB R M G e) d

end VaryingExtension

end SchemeFoundations.BasisSheaves
