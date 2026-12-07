import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.LineBundles
import Mathlib.CategoryTheory.Sites.PreservesLocallyBijective
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule

open CategoryTheory Limits TopologicalSpace Opposite AlgebraicGeometry MonoidalCategory
open scoped AlgebraicGeometry TensorProduct

universe u

namespace SchemeFoundations.LineBundles

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true


abbrev unit := @LineBundleSpecs.unit
abbrev tensorPresheaf := @LineBundleSpecs.tensorPresheaf
abbrev tensor := @LineBundleSpecs.tensor
abbrev tensorToSheaf := @LineBundleSpecs.tensorToSheaf
abbrev tensorSection := @LineBundleSpecs.tensorSection
abbrev IsLineBundle := @LineBundleSpecs.IsLineBundle
abbrev IsFiniteLocallyFree := @LineBundleSpecs.IsFiniteLocallyFree
abbrev LineBundle := LineBundleSpecs.LineBundle
abbrev Pic := LineBundleSpecs.Pic
abbrev picClass := @LineBundleSpecs.picClass
abbrev Section := @LineBundleSpecs.Section
abbrev restrictSection := @LineBundleSpecs.restrictSection
abbrev sectionMap := @LineBundleSpecs.sectionMap
abbrev sectionEvaluation := @LineBundleSpecs.sectionEvaluation
abbrev Generates := @LineBundleSpecs.Generates
abbrev GloballyGenerated := @LineBundleSpecs.GloballyGenerated
abbrev nonvanishing := @LineBundleSpecs.nonvanishing
abbrev tensorPower := @LineBundleSpecs.tensorPower
abbrev HomOn := @LineBundleSpecs.HomOn
abbrev internalHom := @LineBundleSpecs.internalHom
abbrev dual := @LineBundleSpecs.dual
abbrev intPower := @LineBundleSpecs.intPower
abbrev IsAmple := @LineBundleSpecs.IsAmple

variable {X Y Z : Scheme.{u}}

set_option backward.isDefEq.respectTransparency false in
/-- Pullback of the structure module is the structure module. -/
def pullbackUnitIso (f : X ⟶ Y) :
    (Scheme.Modules.pullback f).obj (unit Y) ≅ unit X := by
  letI : (SheafOfModules.pushforward.{u} f.toRingCatSheafHom).IsRightAdjoint :=
    inferInstanceAs (Scheme.Modules.pushforward f).IsRightAdjoint
  letI : (Opens.map f.base).Final := inferInstance
  let a := SheafOfModules.pullbackObjUnitToUnit (F := Opens.map f.base) f.toRingCatSheafHom
  letI : IsIso a := inferInstanceAs (IsIso (SheafOfModules.pullbackObjUnitToUnit
    (F := Opens.map f.base) f.toRingCatSheafHom))
  exact asIso a

theorem pullbackUnit : LineBundleSpecs.PullbackUnit := fun f ↦ ⟨pullbackUnitIso f⟩

theorem unitIsLineBundle : LineBundleSpecs.UnitIsLineBundle := by
  intro X x
  exact ⟨⊤, trivial, ⟨Scheme.Modules.restrictUnitIso (⊤ : X.Opens).ι⟩⟩

/-- Restriction to the inverse image of an open commutes with pullback. -/
def restrictPullbackIso (f : X ⟶ Y) (U : Y.Opens) (M : Y.Modules) :
    ((Scheme.Modules.pullback f).obj M).restrict (f ⁻¹ᵁ U).ι ≅
      (Scheme.Modules.pullback (f ∣_ U)).obj (M.restrict U.ι) :=
  (Scheme.Modules.restrictFunctorIsoPullback (f ⁻¹ᵁ U).ι).app _ ≪≫
    (Scheme.Modules.pullbackComp (f ⁻¹ᵁ U).ι f).app M ≪≫
    (Scheme.Modules.pullbackCongr (morphismRestrict_ι f U).symm).app M ≪≫
    (Scheme.Modules.pullbackComp (f ∣_ U) U.ι).symm.app M ≪≫
    (Scheme.Modules.pullback (f ∣_ U)).mapIso
      ((Scheme.Modules.restrictFunctorIsoPullback U.ι).symm.app M)

theorem pullbackIsLineBundle : LineBundleSpecs.PullbackIsLineBundle := by
  intro X Y f M h x
  obtain ⟨U, hx, ⟨e⟩⟩ := h (f x)
  exact ⟨f ⁻¹ᵁ U, hx,
    ⟨restrictPullbackIso f U M ≪≫
      (Scheme.Modules.pullback (f ∣_ U)).mapIso e ≪≫ pullbackUnitIso (f ∣_ U)⟩⟩

/-- Further restriction of a trivialization along an inclusion of opens. -/
def restrictFrame {M : X.Modules} {V U : X.Opens} (i : V ≤ U)
    (frame : M.restrict U.ι ≅ unit U.toScheme) :
    M.restrict V.ι ≅ unit V.toScheme :=
  (Scheme.Modules.restrictFunctorCongr (X.homOfLE_ι i).symm).app M ≪≫
    (Scheme.Modules.restrictFunctorComp (X.homOfLE i) U.ι).app M ≪≫
    (Scheme.Modules.restrictFunctor (X.homOfLE i)).mapIso frame ≪≫
    Scheme.Modules.restrictUnitIso (X.homOfLE i)

/-- A pair of line bundles admits a common trivializing open at each point. -/
theorem commonFrame {M N : X.Modules} (hM : IsLineBundle M) (hN : IsLineBundle N) (x : X) :
    ∃ U : X.Opens, x ∈ U ∧
      Nonempty (M.restrict U.ι ≅ unit U.toScheme) ∧
      Nonempty (N.restrict U.ι ≅ unit U.toScheme) := by
  obtain ⟨U, hxU, ⟨eM⟩⟩ := hM x
  obtain ⟨V, hxV, ⟨eN⟩⟩ := hN x
  exact ⟨U ⊓ V, ⟨hxU, hxV⟩, ⟨restrictFrame inf_le_left eM⟩, ⟨restrictFrame inf_le_right eN⟩⟩

theorem nonvanishingLe : LineBundleSpecs.NonvanishingLe := by
  intro X M U s
  exact sSup_le fun _ ⟨h, _⟩ ↦ h

private def globalSectionEquiv (M : X.Modules) :
    (show SheafOfModules X.ringCatSheaf from M).sections ≃ Section M ⊤ where
  toFun s := s.val (op ⊤)
  invFun := LineBundleSpecs.globalSectionFamily M
  left_inv s := by
    apply Subtype.ext
    funext U
    exact s.property (homOfLE le_top : U.unop ⟶ ⊤).op
  right_inv s := by
    show M.presheaf.map (homOfLE (le_refl (⊤ : X.Opens))).op s = s
    change M.presheaf.map (𝟙 (op ⊤)) s = s
    simp

/-- A section on an open and a morphism from the structure module there are equivalent. -/
def sectionEquiv (M : X.Modules) (U : X.Opens) :
    Section M U ≃ (unit U.toScheme ⟶ M.restrict U.ι) := by
  let h : U.ι ''ᵁ (⊤ : U.toScheme.Opens) = U := by simp
  exact ((forget Ab).mapIso (M.presheaf.mapIso (eqToIso h).op ≪≫
    (M.restrictAppIso U.ι ⊤).symm)).toEquiv.trans
    ((globalSectionEquiv (M.restrict U.ι)).symm.trans
      (SheafOfModules.unitHomEquiv
        (show SheafOfModules U.toScheme.ringCatSheaf from M.restrict U.ι)).symm)

theorem sectionsAsMaps : LineBundleSpecs.SectionsAsMaps := by
  intro X M U
  have he : (sectionEquiv M U : Section M U → _) = LineBundleSpecs.sectionMap := by
    funext s
    rfl
  rw [← he]
  exact (sectionEquiv M U).bijective

private abbrev sheafify (X : Scheme.{u}) :=
  PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)

private abbrev sheafifyAdj (X : Scheme.{u}) :=
  PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)

private def sheafifyIso {P Q : X.PresheafOfModules} (e : P ≅ Q) :
    (show X.Modules from (sheafify X).obj P) ≅ (show X.Modules from (sheafify X).obj Q) :=
  (sheafify X).mapIso e

private def sheafifyCounitIso (M : X.Modules) :
    (show X.Modules from (sheafify X).obj M.val) ≅ M :=
  let M' : SheafOfModules X.ringCatSheaf := M
  let e := (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).counit.app M'
  letI : IsIso e := by dsimp [e]; infer_instance
  (show (sheafify X).obj M.val ≅ M' from @asIso _ _ _ _ e inferInstance)

private abbrev CommModules (X : Scheme.{u}) :=
  PresheafOfModulesOfCommRing.{u} X.presheaf

local instance : MonoidalCategory X.PresheafOfModules :=
  PresheafOfModulesOfCommRing.monoidalCategory (R := X.presheaf)

/-- Transport of the tensor product along two module isomorphisms. -/
def tensorIso {M M' N N' : X.Modules} (e : M ≅ M') (f : N ≅ N') :
    tensor M N ≅ tensor M' N' :=
  sheafifyIso (MonoidalCategory.tensorIso
    ((Scheme.Modules.toPresheafOfModules X).mapIso e)
    ((Scheme.Modules.toPresheafOfModules X).mapIso f))

/-- The structure module is a left unit for the sheaf tensor product. -/
def tensorUnitLeft (M : X.Modules) : tensor (unit X) M ≅ M :=
  letI : MonoidalCategory (CommModules X) := PresheafOfModulesOfCommRing.monoidalCategory (R := X.presheaf)
  sheafifyIso (λ_ (show CommModules X from M.val)) ≪≫
    sheafifyCounitIso M

/-- The structure module is a right unit for the sheaf tensor product. -/
def tensorUnitRight (M : X.Modules) : tensor M (unit X) ≅ M :=
  letI : MonoidalCategory (CommModules X) := PresheafOfModulesOfCommRing.monoidalCategory (R := X.presheaf)
  sheafifyIso (ρ_ (show CommModules X from M.val)) ≪≫
    sheafifyCounitIso M

/-- Symmetry of the sheaf tensor product. -/
def tensorSymmetry (M N : X.Modules) : tensor M N ≅ tensor N M :=
  sheafifyIso (BraidedCategory.braiding
    (show CommModules X from M.val)
    (show CommModules X from N.val))

private theorem homAddPresheaf_isSheaf (M N : X.Modules) :
    (LineBundleSpecs.homAddPresheaf M N).IsSheaf := by
  classical
  let F := LineBundleSpecs.homAddPresheaf M N
  let G := presheafHom M.presheaf N.presheaf
  have hG : TopCat.Presheaf.IsSheaf (X := (X : TopCat.{u})) G :=
    CategoryTheory.Presheaf.IsSheaf.hom _ _ N.isSheaf
  apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing F).2
  intro ι U s hs
  let a : ∀ i, G.obj (op (U i)) := fun i ↦ (s i : LineBundleSpecs.HomOn M N (U i)).val
  have ha : TopCat.Presheaf.IsCompatible G U a := fun i j ↦
    congrArg Subtype.val (hs i j)
  obtain ⟨b, hb, huniq⟩ := hG.isSheafUniqueGluing_types a ha
  have hlinear (V : Over (⨆ i, U i)) (r : Γ(X, V.left)) (m : Section M V.left) :
      LineBundleSpecs.AdditiveHomOn.apply b V (r • m) = r • LineBundleSpecs.AdditiveHomOn.apply b V m := by
    apply N.isSheaf.section_ext
    intro x hx
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (leOfHom V.hom hx)
    let W := V.left ⊓ U i
    let j : W ⟶ V.left := homOfLE inf_le_left
    let k : W ⟶ U i := homOfLE inf_le_right
    let w : Over.mk (j ≫ V.hom) ⟶ V := Over.homMk j
    have hnat (t : Section M V.left) :
        N.presheaf.map j.op (LineBundleSpecs.AdditiveHomOn.apply b V t) =
          LineBundleSpecs.AdditiveHomOn.apply b (Over.mk (j ≫ V.hom)) (M.presheaf.map j.op t) :=
      (congr(($((b : LineBundleSpecs.AdditiveHomOn M N _).naturality w.op)) t)).symm
    have hcomp : (Over.mk (j ≫ V.hom) : Over (⨆ i, U i)) =
        Over.mk (k ≫ Opens.leSupr U i) := by
      congr 1
    have hlocal (t : Section M W) :
        LineBundleSpecs.AdditiveHomOn.apply b (Over.mk (j ≫ V.hom)) t =
          LineBundleSpecs.AdditiveHomOn.apply (a i) (Over.mk k) t := by
      have he := congrArg (fun p : G.obj (op (U i)) ↦ LineBundleSpecs.AdditiveHomOn.apply p (Over.mk k) t) (hb i)
      change LineBundleSpecs.AdditiveHomOn.apply b (Over.mk (k ≫ Opens.leSupr U i)) t = _ at he
      convert he using 2
    refine ⟨W, inf_le_left, ⟨hx, hi⟩, ?_⟩
    change N.presheaf.map j.op (LineBundleSpecs.AdditiveHomOn.apply b V (r • m)) =
      N.presheaf.map j.op (r • LineBundleSpecs.AdditiveHomOn.apply b V m)
    rw [hnat, N.map_smul, hnat, M.map_smul, hlocal, hlocal]
    exact (s i : LineBundleSpecs.HomOn M N (U i)).map_smul (Over.mk k) _ _
  let c : LineBundleSpecs.HomOn M N (⨆ i, U i) := ⟨b, hlinear⟩
  refine ⟨c, fun i ↦ Subtype.ext (hb i), ?_⟩
  intro d hd
  apply Subtype.ext
  exact huniq d.val (fun i ↦ congrArg Subtype.val (hd i))

theorem homSections : LineBundleSpecs.HomSections := by
  intro X M N
  let H : X.Modules := ⟨LineBundleSpecs.homPresheaf M N, homAddPresheaf_isSheaf M N⟩
  let a := sheafifyAdj X
  have hi : IsIso (a.unit.app (LineBundleSpecs.homPresheaf M N)) :=
    a.isIso_unit_app_of_iso (X := H) (Iso.refl _)
  change IsIso (a.homEquiv _ _ (𝟙 _))
  rw [Adjunction.homEquiv_id]
  exact hi

private abbrev pTensor (P Q : X.PresheafOfModules) : X.PresheafOfModules := P ⊗ Q

private def tensorPresheafDesc {P Q T : X.PresheafOfModules}
    (b : ∀ U : X.Opensᵒᵖ,
      P.obj U →ₗ[Γ(X, U.unop)] Q.obj U →ₗ[Γ(X, U.unop)] T.obj U)
    (hb : ∀ {U V : X.Opensᵒᵖ} (i : U ⟶ V) (p : P.obj U) (q : Q.obj U),
      T.map i (b U p q) = b V (P.map i p) (Q.map i q)) :
    pTensor P Q ⟶ T where
  app U := ModuleCat.MonoidalCategory.tensorLift (fun p q ↦ b U p q)
    (fun p p' q ↦ by rw [map_add]; rfl)
    (fun r p q ↦ by rw [map_smul]; rfl)
    (fun p q q' ↦ map_add (b U p) q q')
    (fun r p q ↦ map_smul (b U p) r q)
  naturality {U V} i := ModuleCat.MonoidalCategory.tensor_ext fun p q ↦ by
    change b V (P.map i p) (Q.map i q) = T.map i (b U p q)
    exact (hb i p q).symm

private def homEvaluationAt (M N : X.Modules) (U : X.Opensᵒᵖ) :
    (LineBundleSpecs.homPresheaf M N).obj U →ₗ[Γ(X, U.unop)]
      M.val.obj U →ₗ[Γ(X, U.unop)] N.val.obj U where
  toFun f :=
    { toFun := LineBundleSpecs.AdditiveHomOn.apply
        (show HomOn M N U.unop from f).val (Over.mk (𝟙 _))
      map_add' := fun a b ↦ by
        let φ : Γ(M, U.unop) ⟶ Γ(N, U.unop) :=
          (show HomOn M N U.unop from f).val.app (op (Over.mk (𝟙 U.unop)))
        exact (ConcreteCategory.hom (C := Ab.{u}) φ).map_add a b
      map_smul' := (show HomOn M N U.unop from f).map_smul (Over.mk (𝟙 _)) }
  map_add' f g := LinearMap.ext fun m ↦ rfl
  map_smul' r f := LinearMap.ext fun m ↦ by
    let a : Section N U.unop := LineBundleSpecs.AdditiveHomOn.apply (show HomOn M N U.unop from f).val (Over.mk (𝟙 U.unop)) m
    change (show Γ(X, U.unop) from X.presheaf.map (𝟙 U) r) • a = (show Γ(X, U.unop) from r) • a
    simp

private def homEvaluationPresheaf (M N : X.Modules) :
    pTensor (LineBundleSpecs.homPresheaf M N) M.val ⟶ N.val :=
  tensorPresheafDesc (homEvaluationAt M N) (by
    intro U V i f m
    let a : HomOn M N U.unop := f
    let j : (Over.mk i.unop : Over U.unop) ⟶ Over.mk (𝟙 U.unop) := Over.homMk i.unop
    change N.presheaf.map i (LineBundleSpecs.AdditiveHomOn.apply a.val
      (Over.mk (𝟙 U.unop)) m) =
      LineBundleSpecs.AdditiveHomOn.apply a.val (Over.mk i.unop) (M.presheaf.map i m)
    exact (congr($(a.val.naturality j.op) m)).symm)

private def extendPresheaf {P : X.PresheafOfModules} {N : X.Modules} (f : P ⟶ N.val) :
    (show X.Modules from (sheafify X).obj P) ⟶ N :=
  ((sheafifyAdj X).homEquiv P N).symm f

private def homPresheafIso (M N : X.Modules) :
    LineBundleSpecs.homPresheaf M N ≅ (internalHom M N).val :=
  @asIso _ _ _ _ (LineBundleSpecs.homToSheaf M N) (homSections X M N)

/-- Evaluation of the internal Hom on the second tensor factor. -/
def eval (M N : X.Modules) : tensor (internalHom M N) M ⟶ N :=
  extendPresheaf (MonoidalCategory.tensorHom (homPresheafIso M N).inv (𝟙 M.val) ≫
    homEvaluationPresheaf M N)

private lemma extendPresheaf_fac {P : X.PresheafOfModules} {N : X.Modules} (f : P ⟶ N.val) :
    (sheafifyAdj X).unit.app P ≫ (extendPresheaf f).val = f := by
  have h := ((sheafifyAdj X).homEquiv P N).apply_symm_apply f
  exact (Adjunction.homEquiv_unit _ _ _ _).symm.trans h

private lemma extendPresheaf_ext {P : X.PresheafOfModules} {N : X.Modules}
    {f g : (show X.Modules from (sheafify X).obj P) ⟶ N}
    (h : (sheafifyAdj X).unit.app P ≫ f.val = (sheafifyAdj X).unit.app P ≫ g.val) :
    f = g :=
  ((sheafifyAdj X).homEquiv P N).injective
    ((Adjunction.homEquiv_unit _ _ _ _).trans (h.trans (Adjunction.homEquiv_unit _ _ _ _).symm))

private lemma isEvaluation_eval (M N : X.Modules) : LineBundleSpecs.IsEvaluation M N (eval M N) := by
  intro U a s
  have h := extendPresheaf_fac
    (MonoidalCategory.tensorHom (homPresheafIso M N).inv (𝟙 M.val) ≫ homEvaluationPresheaf M N)
  have h' := congr($(h).app (op U)
    ((LineBundleSpecs.homToSheaf M N).app (op U) a ⊗ₜ[Γ(X, U)] s))
  -- The canonical map to the associated sheaf is the unit of the adjunction.
  have hu : tensorToSheaf (internalHom M N) M =
      (sheafifyAdj X).unit.app (tensorPresheaf (internalHom M N) M) := by
    change (sheafifyAdj X).homEquiv _ _ (𝟙 _) = _
    rw [Adjunction.homEquiv_unit]
    exact Category.comp_id _
  change (eval M N).app U ((tensorToSheaf _ _).app (op U) (_ ⊗ₜ[Γ(X, U)] s)) = _
  rw [hu]
  refine h'.trans ?_
  change homEvaluationAt M N (op U)
    ((homPresheafIso M N).inv.app (op U) ((LineBundleSpecs.homToSheaf M N).app (op U) a)) s = _
  have hh : (homPresheafIso M N).inv.app (op U) ((LineBundleSpecs.homToSheaf M N).app (op U) a) = a :=
    congr($((homPresheafIso M N).hom_inv_id).app (op U) a)
  rw [hh]
  rfl

/-- Maps out of the sheaf tensor are determined on local simple tensors. -/
theorem tensor_hom_ext {A B T : X.Modules} {f g : tensor A B ⟶ T}
    (h : ∀ (U : X.Opens) (a : Section A U) (b : Section B U),
      f.app U (tensorSection A B U a b) = g.app U (tensorSection A B U a b)) :
    f = g := by
  apply extendPresheaf_ext (P := tensorPresheaf A B)
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro a b
  have h' := h U.unop a b
  have hu : tensorToSheaf A B = (sheafifyAdj X).unit.app (tensorPresheaf A B) :=
    (sheafifyAdj X).homEquiv_id _
  change f.app U.unop ((tensorToSheaf A B).app U (a ⊗ₜ[Γ(X, U.unop)] b)) =
    g.app U.unop ((tensorToSheaf A B).app U (a ⊗ₜ[Γ(X, U.unop)] b)) at h'
  rw [hu] at h'
  exact h'

theorem evaluation : LineBundleSpecs.Evaluation := by
  intro X M N
  refine ⟨eval M N, isEvaluation_eval M N, ?_⟩
  intro f hf
  apply tensor_hom_ext
  intro U a s
  let t := (homPresheafIso M N).inv.app (op U) a
  have eq : (LineBundleSpecs.homToSheaf M N).app (op U) t = a :=
    congr($((homPresheafIso M N).inv_hom_id).app (op U) a)
  rw [← eq, hf, isEvaluation_eval M N]

private abbrev pTensorApply {A B C : X.PresheafOfModules} (f : pTensor A B ⟶ C)
    (U : X.Opensᵒᵖ) (a : A.obj U) (b : B.obj U) : C.obj U :=
  f.app U (a ⊗ₜ[Γ(X, U.unop)] b)

private lemma pTensorApply_naturality {A B C : X.PresheafOfModules} (f : pTensor A B ⟶ C)
    {U V : X.Opensᵒᵖ} (i : U ⟶ V) (a : A.obj U) (b : B.obj U) :
    C.map i (pTensorApply f U a b) = pTensorApply f V (A.map i a) (B.map i b) :=
  (PresheafOfModules.naturality_apply f i (a ⊗ₜ[Γ(X, U.unop)] b)).symm

private def curryOn {A : X.PresheafOfModules} {B C : X.Modules}
    (f : pTensor A B.val ⟶ C.val) (U : X.Opens) (a : A.obj (op U)) : HomOn B C U :=
  ⟨{ app := fun V ↦ AddCommGrpCat.ofHom
        { toFun := fun b ↦ pTensorApply f (op V.unop.left) (A.map V.unop.hom.op a) b
          map_zero' := by
            simp only [pTensorApply, TensorProduct.tmul_zero]
            exact map_zero (f.app _).hom
          map_add' := by intro b b'; simp only [pTensorApply, TensorProduct.tmul_add, map_add] }
     naturality := by
       intro V W i
       apply AddCommGrpCat.ext
       intro b
       have ha : A.map i.unop.left.op (A.map V.unop.hom.op a) = A.map W.unop.hom.op a := by
         rw [← A.map_comp_apply, ← op_comp, Over.w]
       change pTensorApply f (op W.unop.left) (A.map W.unop.hom.op a) (B.val.map i.unop.left.op b) =
         C.val.map i.unop.left.op (pTensorApply f (op V.unop.left) (A.map V.unop.hom.op a) b)
       rw [pTensorApply_naturality, ha] }, by
    intro V r b
    change pTensorApply f (op V.left) (A.map V.hom.op a) (r • b) =
      r • (show Section C V.left from pTensorApply f (op V.left) (A.map V.hom.op a) b)
    simp only [pTensorApply, TensorProduct.tmul_smul, map_smul]⟩

private lemma homOn_ext {B C : X.Modules} {U : X.Opens} {a b : HomOn B C U}
    (h : ∀ (V : Over U) (s : Section B V.left), a.val.apply V s = b.val.apply V s) :
    a = b :=
  Subtype.ext (NatTrans.ext (funext fun V ↦ AddCommGrpCat.ext (h V.unop)))

private def curryPresheaf {A : X.PresheafOfModules} {B C : X.Modules}
    (f : pTensor A B.val ⟶ C.val) : A ⟶ LineBundleSpecs.homPresheaf B C where
  app U := ModuleCat.ofHom (Y := (LineBundleSpecs.homPresheaf B C).obj U)
    { toFun := curryOn f U.unop
      map_add' a a' := homOn_ext fun V b ↦ by
        change pTensorApply f (op V.left) (A.map V.hom.op (a + a')) b =
          pTensorApply f (op V.left) (A.map V.hom.op a) b + pTensorApply f (op V.left) (A.map V.hom.op a') b
        simp only [pTensorApply, map_add, TensorProduct.add_tmul]
      map_smul' r a := homOn_ext fun V b ↦ by
        let res : Γ(X, V.left) := X.presheaf.map V.hom.op r
        change pTensorApply f (op V.left) (A.map V.hom.op (r • a)) b =
          res • (show Section C V.left from pTensorApply f (op V.left) (A.map V.hom.op a) b)
        have h : (show A.obj (op V.left) from A.map V.hom.op (r • a)) =
            res • (show A.obj (op V.left) from A.map V.hom.op a) :=
          A.map_smul V.hom.op r a
        refine (congrArg (fun d : A.obj (op V.left) ↦ pTensorApply f (op V.left) d b) h).trans ?_
        change f.app (op V.left) ((res • (show A.obj (op V.left) from A.map V.hom.op a)) ⊗ₜ[Γ(X, V.left)] b) =
          res • (show Section C V.left from f.app (op V.left) (A.map V.hom.op a ⊗ₜ[Γ(X, V.left)] b))
        rw [← TensorProduct.smul_tmul' (R := Γ(X, V.left)) (R' := Γ(X, V.left))]
        exact (f.app (op V.left)).hom.map_smul res _ }
  naturality {U V} i := ModuleCat.hom_ext (LinearMap.ext fun a ↦ homOn_ext fun W b ↦ by
    change pTensorApply f (op W.left) (A.map W.hom.op (A.map i a)) b =
      pTensorApply f (op W.left) (A.map (W.hom ≫ i.unop).op a) b
    rw [← A.map_comp_apply]
    rfl)

private def uncurryPresheaf {A : X.PresheafOfModules} {B C : X.Modules}
    (f : A ⟶ LineBundleSpecs.homPresheaf B C) : pTensor A B.val ⟶ C.val :=
  (f ⊗ₘ 𝟙 B.val) ≫ homEvaluationPresheaf B C

private def presheafCurryEquiv (A : X.PresheafOfModules) (B C : X.Modules) :
    (pTensor A B.val ⟶ C.val) ≃ (A ⟶ LineBundleSpecs.homPresheaf B C) where
  toFun := curryPresheaf
  invFun := uncurryPresheaf
  left_inv f := by
    apply PresheafOfModules.hom_ext
    intro U
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro a b
    change pTensorApply f U (A.map (𝟙 U) a) b = pTensorApply f U a b
    rw [A.map_id]
    rfl
  right_inv g := by
    apply PresheafOfModules.hom_ext
    intro U
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    apply homOn_ext
    intro V b
    change (show HomOn B C V.left from g.app (op V.left) (A.map V.hom.op a)).val.apply
        (Over.mk (𝟙 V.left)) b =
      (show HomOn B C U.unop from g.app U a).val.apply V b
    have h := PresheafOfModules.naturality_apply g V.hom.op a
    have hh := congrArg (fun k : HomOn B C V.left ↦ k.val.apply (Over.mk (𝟙 V.left)) b) h
    exact hh

private lemma curryPresheaf_precompose {A A' : X.PresheafOfModules} {B C : X.Modules}
    (g : A ⟶ A') (f : pTensor A' B.val ⟶ C.val) :
    curryPresheaf ((g ⊗ₘ 𝟙 B.val) ≫ f) = g ≫ curryPresheaf f := by
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  apply homOn_ext
  intro V b
  change pTensorApply f (op V.left) (g.app (op V.left) (A.map V.hom.op a)) b =
    pTensorApply f (op V.left) (A'.map V.hom.op (g.app U a)) b
  rw [PresheafOfModules.naturality_apply]

private abbrev associated (P : X.PresheafOfModules) : X.Modules := (sheafify X).obj P

private abbrev sheafifyUnit (P : X.PresheafOfModules) : P ⟶ (associated P).val :=
  (sheafifyAdj X).unit.app P

/-- Sheafifying the first factor before taking a tensor with a sheaf gives the same result. -/
private def tensorSheafifyLeftIso (P : X.PresheafOfModules) (M : X.Modules) :
    associated (pTensor P M.val) ≅ tensor (associated P) M := by
  let η : P ⟶ (associated P).val := sheafifyUnit P
  let v : associated (pTensor P M.val) ⟶ tensor (associated P) M :=
    (sheafify X).map (η ⊗ₘ 𝟙 M.val)
  have hv : IsIso v := by
    rw [isIso_iff_coyoneda_map_bijective]
    intro N
    let E (A : X.PresheafOfModules) :
        (associated (pTensor A M.val) ⟶ N) ≃ (A ⟶ LineBundleSpecs.homPresheaf M N) :=
      ((sheafifyAdj X).homEquiv _ _).trans (presheafCurryEquiv A M N)
    let F : ((associated P).val ⟶ LineBundleSpecs.homPresheaf M N) ≃
        (P ⟶ LineBundleSpecs.homPresheaf M N) :=
      (Iso.homCongr (Iso.refl _) (homPresheafIso M N)).trans
        (((SheafOfModules.fullyFaithfulForget X.ringCatSheaf).homEquiv
          (X := (associated P : SheafOfModules X.ringCatSheaf)) (Y := internalHom M N)).symm.trans
          (((sheafifyAdj X).homEquiv P (internalHom M N)).trans
            (Iso.homCongr (Iso.refl _) (homPresheafIso M N).symm)))
    have hF (h : (associated P).val ⟶ LineBundleSpecs.homPresheaf M N) :
        F h = η ≫ h := by
      dsimp [F, Iso.homCongr]
      erw [Adjunction.homEquiv_unit]
      change (η ≫ (h ≫ (homPresheafIso M N).hom)) ≫ (homPresheafIso M N).inv = η ≫ h
      simp
    have he (h : tensor (associated P) M ⟶ N) :
        E P (v ≫ h) = F (E (associated P).val h) := by
      rw [hF]
      change curryPresheaf ((sheafifyAdj X).homEquiv _ _ (v ≫ h)) = _
      change curryPresheaf ((sheafifyAdj X).homEquiv _ _ ((sheafify X).map (η ⊗ₘ 𝟙 M.val) ≫ h)) = _
      rw [Adjunction.homEquiv_naturality_left, curryPresheaf_precompose]
      rfl
    let precompose : (tensor (associated P) M ⟶ N) →
        (associated (pTensor P M.val) ⟶ N) := fun h ↦ v ≫ h
    have heq : E P ∘ precompose =
        (fun h : tensor (associated P) M ⟶ N ↦ F (E (associated P).val h)) := funext he
    exact ((E P).bijective.of_comp_iff' precompose).mp
      (heq.symm ▸ (F.bijective.comp (E (associated P).val).bijective))
  exact asIso v

private def tensorSheafifyRightIso (M : X.Modules) (P : X.PresheafOfModules) :
    associated (pTensor M.val P) ≅ tensor M (associated P) :=
  sheafifyIso (BraidedCategory.braiding (show CommModules X from M.val) (show CommModules X from P)) ≪≫
    tensorSheafifyLeftIso P M ≪≫ tensorSymmetry (associated P) M

/-- The associativity isomorphism of the sheaf tensor product. -/
def tensorAssociator (M N K : X.Modules) : tensor (tensor M N) K ≅ tensor M (tensor N K) :=
  (tensorSheafifyLeftIso (tensorPresheaf M N) K).symm ≪≫
    sheafifyIso (α_ M.val N.val K.val) ≪≫ tensorSheafifyRightIso M (tensorPresheaf N K)

theorem tensorLaws : LineBundleSpecs.TensorLaws :=
  fun _ ↦ ⟨fun M ↦ ⟨tensorUnitLeft M⟩, fun M N ↦ ⟨tensorSymmetry M N⟩,
    fun M N K ↦ ⟨tensorAssociator M N K⟩⟩

/-- Change of scalars along a ring isomorphism preserves the pointwise tensor. -/
private def restrictScalarsTensorIso {R S : Type u} [CommRing R] [CommRing S]
    (e : R ≃+* S) (A B : ModuleCat.{u} S) :
    (ModuleCat.restrictScalars e.toRingHom).obj A ⊗
      (ModuleCat.restrictScalars e.toRingHom).obj B ≅
      (ModuleCat.restrictScalars e.toRingHom).obj (A ⊗ B) := by
  let F := ModuleCat.restrictScalars e.toRingHom
  let forward (P : ModuleCat.{u} S) : F.obj P →ₛₗ[e.toRingHom] P :=
    { toFun := fun a ↦ a
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let backward (P : ModuleCat.{u} S) : P →ₛₗ[e.symm.toRingHom] F.obj P :=
    { toFun := fun a ↦ a
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun s a ↦ by change s • a = e (e.symm s) • a; rw [e.apply_symm_apply] }
  let h : F.obj A ⊗ F.obj B ⟶ F.obj (A ⊗ B) := ModuleCat.ofHom
    (X := (F.obj A ⊗ F.obj B : ModuleCat R)) (Y := F.obj (A ⊗ B))
    { toFun := TensorProduct.map (forward A) (forward B)
      map_add' := map_add _
      map_smul' := fun r a ↦ (TensorProduct.map (forward A) (forward B)).map_smulₛₗ r a }
  let k : F.obj (A ⊗ B) ⟶ F.obj A ⊗ F.obj B := ModuleCat.ofHom
    (X := F.obj (A ⊗ B)) (Y := (F.obj A ⊗ F.obj B : ModuleCat R))
    { toFun := TensorProduct.map (backward A) (backward B)
      map_add' := map_add _
      map_smul' := fun r a ↦ by
        change (TensorProduct.map (backward A) (backward B)) (e r • a) = _
        rw [map_smulₛₗ]
        change e.symm (e r) • _ = r • _
        rw [e.symm_apply_apply] }
  refine ⟨h, k, ModuleCat.MonoidalCategory.tensor_ext fun _ _ ↦ rfl, ?_⟩
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  induction a using TensorProduct.inductionOn with
  | tmul x y => rfl
  | add x y hx hy =>
    change (k ≫ h).hom (x + y) = x + y
    rw [map_add, hx, hy]
    rfl

private def restrictPresheaf (f : X ⟶ Y) [IsOpenImmersion f] :
    Y.PresheafOfModules ⥤ X.PresheafOfModules :=
  let α : X.presheaf ⟶ f.opensFunctor.op ⋙ Y.presheaf := { app U := (f.appIso U.unop).inv }
  PresheafOfModules.pushforward (F := f.opensFunctor)
    (Functor.whiskerRight α (forget₂ CommRingCat RingCat))

private def restrictPresheafTensorIso (f : X ⟶ Y) [IsOpenImmersion f]
    (A B : Y.PresheafOfModules) :
    pTensor ((restrictPresheaf f).obj A) ((restrictPresheaf f).obj B) ≅
      (restrictPresheaf f).obj (pTensor A B) :=
  PresheafOfModules.isoMk (fun U ↦
    restrictScalarsTensorIso (f.appIso U.unop).symm.commRingCatIsoToRingEquiv
      (A.obj (op (f ''ᵁ U.unop))) (B.obj (op (f ''ᵁ U.unop))))
    (fun _ _ _ ↦ ModuleCat.MonoidalCategory.tensor_ext fun _ _ ↦ rfl)

private lemma isIso_extendPresheaf_of_locallyBijective {P : X.PresheafOfModules} {N : X.Modules}
    (f : P ⟶ N.val)
    [PresheafOfModules.IsLocallyInjective (Opens.grothendieckTopology X) f]
    [PresheafOfModules.IsLocallySurjective (Opens.grothendieckTopology X) f] :
    IsIso (extendPresheaf f) := by
  rw [isIso_iff_coyoneda_map_bijective]
  intro T
  let E : (N ⟶ T) ≃ (P ⟶ T.val) :=
    (SheafOfModules.fullyFaithfulForget X.ringCatSheaf).homEquiv.trans
      (PresheafOfModules.homEquivOfIsLocallyBijective f T.isSheaf)
  let F := (sheafifyAdj X).homEquiv P T
  let v : (N ⟶ T) → (associated P ⟶ T) := fun g ↦ extendPresheaf f ≫ g
  have heq : F ∘ v = E := by
    funext g
    change F (extendPresheaf f ≫ g) = f ≫ g.val
    erw [Adjunction.homEquiv_naturality_right]
    exact congrArg (fun e : P ⟶ N.val ↦ e ≫ g.val)
      (((sheafifyAdj X).homEquiv P N).apply_symm_apply f)
  exact (F.bijective.of_comp_iff' v).mp (heq.symm ▸ E.bijective)

private def restrictAssociatedIso (f : X ⟶ Y) [IsOpenImmersion f] (P : Y.PresheafOfModules) :
    associated ((restrictPresheaf f).obj P) ≅ (associated P).restrict f := by
  let jX := Opens.grothendieckTopology X
  let jY := Opens.grothendieckTopology Y
  let η := (restrictPresheaf f).map (sheafifyUnit P)
  have hη : (PresheafOfModules.toPresheaf X.ringCatSheaf.obj).map η =
      Functor.whiskerLeft f.opensFunctor.op (CategoryTheory.toSheafify jY P.presheaf) := rfl
  have hinj : PresheafOfModules.IsLocallyInjective jX η := by
    change Presheaf.IsLocallyInjective jX ((PresheafOfModules.toPresheaf _).map η)
    rw [hη]
    exact Presheaf.isLocallyInjective_whisker jX jY f.opensFunctor _
  have hsurj : PresheafOfModules.IsLocallySurjective jX η := by
    change Presheaf.IsLocallySurjective jX ((PresheafOfModules.toPresheaf _).map η)
    rw [hη]
    exact Presheaf.isLocallySurjective_whisker jX jY f.opensFunctor _
  let h := isIso_extendPresheaf_of_locallyBijective (N := (associated P).restrict f) η
  exact @asIso _ _ _ _ (extendPresheaf (N := (associated P).restrict f) η) h

/-- Restriction along an open immersion commutes with the sheaf tensor product. -/
def tensorRestrictIso (f : X ⟶ Y) [IsOpenImmersion f] (M N : Y.Modules) :
    (tensor M N).restrict f ≅ tensor (M.restrict f) (N.restrict f) :=
  (restrictAssociatedIso f (tensorPresheaf M N)).symm ≪≫
    sheafifyIso (restrictPresheafTensorIso f M.val N.val).symm

theorem tensorRestriction : LineBundleSpecs.TensorRestriction :=
  fun f _ M N ↦ ⟨tensorRestrictIso f M N⟩

theorem tensorIsLineBundle : LineBundleSpecs.TensorIsLineBundle := by
  intro X M N hM hN x
  obtain ⟨U, hx, ⟨e⟩, ⟨e'⟩⟩ := commonFrame hM hN x
  exact ⟨U, hx, ⟨tensorRestrictIso U.ι M N ≪≫ tensorIso e e' ≪≫ tensorUnitLeft _⟩⟩

private lemma overPost_surjective (f : X ⟶ Y) [IsOpenImmersion f] (U : X.Opens) :
    Function.Surjective (Over.post (X := U) f.opensFunctor).obj := by
  intro V
  let W := f ⁻¹ᵁ V.left
  have hWU : W ≤ U := by
    exact (f.preimage_image_eq U).le.trans' (f.preimage_mono (leOfHom V.hom))
  have h : f ''ᵁ W = V.left := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf]
    exact inf_eq_right.mpr ((leOfHom V.hom).trans (f.image_le_opensRange U))
  refine ⟨Over.mk (homOfLE hWU), ?_⟩
  change Over.mk (f.opensFunctor.map (homOfLE hWU)) = V
  have hmk {A B : Y.Opens} (e : A = B) (a : A ⟶ f ''ᵁ U) (b : B ⟶ f ''ᵁ U) :
      Over.mk a = Over.mk b := by
    cases e
    rw [Subsingleton.elim a b]
  exact (hmk h _ V.hom).trans (CostructuredArrow.eq_mk V).symm

private def restrictHomOn (f : X ⟶ Y) [IsOpenImmersion f]
    {M N : Y.Modules} (U : X.Opens) :
    HomOn M N (f ''ᵁ U) → HomOn (M.restrict f) (N.restrict f) U := fun a ↦
  ⟨Functor.whiskerLeft (Over.post (X := U) f.opensFunctor).op a.val,
    fun V r m ↦ a.map_smul ((Over.post f.opensFunctor).obj V) ((f.appIso V.left).inv r) m⟩

private theorem restrictHomOn_bijective (f : X ⟶ Y) [IsOpenImmersion f]
    (M N : Y.Modules) (U : X.Opens) : Function.Bijective (restrictHomOn f (M := M) (N := N) U) := by
  let F := Over.post (X := U) f.opensFunctor
  let : F.IsEquivalence :=
    { essSurj := ⟨fun V ↦ by
        obtain ⟨W, hW⟩ := overPost_surjective f U V
        exact ⟨W, ⟨eqToIso hW⟩⟩⟩ }
  let G := (Functor.whiskeringLeft _ _ Ab.{u}).obj F.op
  constructor
  · intro a b h
    apply Subtype.ext
    apply G.map_injective
    exact congrArg Subtype.val h
  · intro b
    let a : LineBundleSpecs.AdditiveHomOn M N (f ''ᵁ U) := G.preimage b.val
    have ha : G.map a = b.val := G.map_preimage _
    have ha_apply (W : Over U) (m : Section (M.restrict f) W.left) :
        a.apply (F.obj W) m = b.val.apply W m := by
      exact congr($(ha).app (op W) m)
    have hlin (V : Over (f ''ᵁ U)) (r : Γ(Y, V.left)) (m : Section M V.left) :
        a.apply V (r • m) = r • a.apply V m := by
      obtain ⟨W, rfl⟩ := overPost_surjective f U V
      let r' : Γ(X, W.left) := (f.appIso W.left).hom r
      let m' : Section M (f ''ᵁ W.left) := m
      have hr : (f.appIso W.left).inv r' = r :=
        congr($((f.appIso W.left).hom_inv_id) r)
      have h := b.map_smul W r' m'
      change b.val.apply W ((f.appIso W.left).inv r' • m') =
        (f.appIso W.left).inv r' • (show Section N (f ''ᵁ W.left) from b.val.apply W m') at h
      simp only [← ha_apply, hr] at h
      exact h
    exact ⟨⟨a, hlin⟩, Subtype.ext ha⟩

private def restrictHomPresheafIso (f : X ⟶ Y) [IsOpenImmersion f] (M N : Y.Modules) :
    (restrictPresheaf f).obj (LineBundleSpecs.homPresheaf M N) ≅
      LineBundleSpecs.homPresheaf (M.restrict f) (N.restrict f) := by
  let k (U : X.Opensᵒᵖ) :
      ((restrictPresheaf f).obj (LineBundleSpecs.homPresheaf M N)).obj U ⟶
        (LineBundleSpecs.homPresheaf (M.restrict f) (N.restrict f)).obj U :=
    ModuleCat.ofHom
      (X := ((restrictPresheaf f).obj (LineBundleSpecs.homPresheaf M N)).obj U)
      (Y := (LineBundleSpecs.homPresheaf (M.restrict f) (N.restrict f)).obj U)
      { toFun := restrictHomOn f U.unop
        map_add' := fun _ _ ↦ homOn_ext fun _ _ ↦ rfl
        map_smul' := fun r a ↦ homOn_ext fun V m ↦ by
          let E := (Over.post (X := U.unop) f.opensFunctor).obj V
          let b : Section N (f ''ᵁ V.left) := (show HomOn M N (f ''ᵁ U.unop) from a).val.apply E m
          change (show Γ(Y, f ''ᵁ V.left) from Y.presheaf.map (f.opensFunctor.op.map V.hom.op) ((f.appIso U.unop).inv r)) • b =
            (f.appIso V.left).inv (X.presheaf.map V.hom.op r) • b
          exact congrArg (fun c : Γ(Y, f ''ᵁ V.left) ↦ c • b)
            (congr($(f.appIso_inv_naturality V.hom.op) r)).symm }
  letI (U : X.Opensᵒᵖ) : IsIso (k U) :=
    (ConcreteCategory.isIso_iff_bijective _).2 (restrictHomOn_bijective f M N U.unop)
  exact PresheafOfModules.isoMk (fun U ↦ asIso (k U))
    (fun _ _ _ ↦ ModuleCat.hom_ext (LinearMap.ext fun _ ↦ homOn_ext fun _ _ ↦ rfl))

/-- Restriction of the internal Hom along an open immersion. -/
def homRestrictIso (f : X ⟶ Y) [IsOpenImmersion f] (M N : Y.Modules) :
    (internalHom M N).restrict f ≅ internalHom (M.restrict f) (N.restrict f) :=
  (restrictAssociatedIso f (LineBundleSpecs.homPresheaf M N)).symm ≪≫
    sheafifyIso (restrictHomPresheafIso f M N)

theorem homRestriction : LineBundleSpecs.HomRestriction :=
  fun f _ M N ↦ ⟨homRestrictIso f M N⟩

section Nonvanishing

variable {M : X.Modules} {U V : X.Opens}

private lemma sectionMap_app (s : Section M U) (W : U.toScheme.Opens) (r : Γ(U.toScheme, W)) :
    (M.restrictAppIso U.ι W).hom ((sectionMap s).app W r) =
      (U.ι.appIso W).inv r • restrictSection (homOfLE (U.ι_image_le W)) s := by
  let i : W ⟶ (⊤ : U.toScheme.Opens) := homOfLE le_top
  change (M.restrictAppIso U.ι W).hom
      (r • (M.restrict U.ι).presheaf.map i.op (LineBundleSpecs.sectionOnOpen s)) = _
  rw [Scheme.Modules.smul_restrictAppIso_hom_apply]
  have e : (M.restrictAppIso U.ι W).hom
      ((M.restrict U.ι).presheaf.map i.op (LineBundleSpecs.sectionOnOpen s)) =
        restrictSection (homOfLE (U.ι_image_le W)) s := by
    change M.presheaf.map (U.ι.opensFunctor.map i).op
      (M.presheaf.map (homOfLE (by simp) : U.ι ''ᵁ (⊤ : U.toScheme.Opens) ⟶ U).op s) = _
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
    rfl
  rw [e]

/-- An open inclusion lands in a region where a given section is a frame exactly
when the section acts bijectively on every subopen. -/
private theorem isIso_sectionMap_iff (s : Section M U) :
    IsIso (sectionMap s) ↔ ∀ (W : X.Opens) (h : W ≤ U),
      Function.Bijective (fun r : Γ(X, W) ↦ r • restrictSection (homOfLE h) s) := by
  rw [Scheme.Modules.Hom.isIso_iff_isIso_app]
  constructor
  · intro h W hW
    let W' := U.ι ⁻¹ᵁ W
    let e : U.ι ''ᵁ W' = W := by rw [Scheme.Hom.image_preimage_eq_opensRange_inf]; simp [inf_eq_right.mpr hW]
    have h' : IsIso ((sectionMap s).app W') := h W'
    have hb : Function.Bijective (fun r : Γ(U.toScheme, W') ↦
        (M.restrictAppIso U.ι W').hom ((sectionMap s).app W' r)) :=
      (ConcreteCategory.bijective_of_isIso (M.restrictAppIso U.ι W').hom).comp
        (ConcreteCategory.bijective_of_isIso ((sectionMap s).app W'))
    simp only [sectionMap_app] at hb
    have hsurj := ConcreteCategory.bijective_of_isIso (U.ι.appIso W').inv
    have hb' : Function.Bijective (fun r : Γ(X, U.ι ''ᵁ W') ↦
        r • restrictSection (homOfLE (U.ι_image_le W')) s) :=
      (hsurj.of_comp_iff _).mp hb
    have transport {T T' : X.Opens} (eq : T = T') (hT : T ≤ U) (hT' : T' ≤ U) :
        (Function.Bijective (fun r : Γ(X, T) ↦ r • restrictSection (homOfLE hT) s)) ↔
        (Function.Bijective (fun r : Γ(X, T') ↦ r • restrictSection (homOfLE hT') s)) := by
      subst T'
      rfl
    exact (transport e (U.ι_image_le W') hW).mp hb'
  · intro h W
    have h' := h (U.ι ''ᵁ W) (U.ι_image_le W)
    have hb' := h'.comp (ConcreteCategory.bijective_of_isIso (U.ι.appIso W).inv)
    have hb : Function.Bijective (fun r : Γ(U.toScheme, W) ↦
        (M.restrictAppIso U.ι W).hom ((sectionMap s).app W r)) := by
      rw [show (fun r : Γ(U.toScheme, W) ↦
          (M.restrictAppIso U.ι W).hom ((sectionMap s).app W r)) =
          (fun r : Γ(X, U.ι ''ᵁ W) ↦ r • restrictSection (homOfLE (U.ι_image_le W)) s) ∘
            (U.ι.appIso W).inv from funext (sectionMap_app s W)]
      exact hb'
    exact (ConcreteCategory.isIso_iff_bijective ((sectionMap s).app W)).2
      (((ConcreteCategory.bijective_of_isIso (M.restrictAppIso U.ι W).hom).of_comp_iff'
        (fun r : Γ(U.toScheme, W) ↦ (sectionMap s).app W r)).mp hb)

private theorem isIso_of_locally_app {A B : X.Modules} (f : A ⟶ B)
    (h : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ ∀ V : X.Opens, V ≤ U → IsIso (f.app V)) :
    IsIso f := by
  let F : X.Modules ⥤ TopCat.Sheaf Ab X := SheafOfModules.toSheaf _
  have he : IsIso (F.map f) := by
    rw [TopCat.Presheaf.isIso_iff_stalkFunctor_map_iso]
    intro x
    obtain ⟨U, hx, hU⟩ := h x
    let y : U.toScheme := ⟨x, hx⟩
    let e := Scheme.Modules.restrictStalkNatIso U.ι y
    have hf : IsIso ((Scheme.Modules.restrictFunctor U.ι).map f) := by
      rw [Scheme.Modules.Hom.isIso_iff_isIso_app]
      intro V
      exact hU (U.ι ''ᵁ V) (U.ι_image_le V)
    change IsIso ((Scheme.Modules.toPresheaf X ⋙
      TopCat.Presheaf.stalkFunctor Ab.{u} (U.ι y)).map f)
    rw [← isIso_comp_left_iff (e.hom.app A), ← e.hom.naturality]
    let := hf
    let : IsIso ((Scheme.Modules.restrictFunctor U.ι ⋙ Scheme.Modules.toPresheaf _ ⋙
        TopCat.Presheaf.stalkFunctor Ab.{u} y).map f) :=
      Functor.map_isIso (Scheme.Modules.toPresheaf _ ⋙ TopCat.Presheaf.stalkFunctor Ab.{u} y)
        ((Scheme.Modules.restrictFunctor U.ι).map f)
    infer_instance
  let := he
  have : IsIso ((Scheme.Modules.toPresheaf X).map f) :=
    Functor.map_isIso (TopCat.Sheaf.forget Ab X) (F.map f)
  exact isIso_of_reflects_iso f (Scheme.Modules.toPresheaf X)

@[simp]
theorem restrictSection_comp {W : X.Opens} (i : W ⟶ V) (j : V ⟶ U) (s : Section M U) :
    restrictSection i (restrictSection j s) = restrictSection (i ≫ j) s := by
  change M.presheaf.map i.op (M.presheaf.map j.op s) = M.presheaf.map (i ≫ j).op s
  rw [op_comp, Functor.map_comp]
  rfl

theorem nonvanishingTrivializes : LineBundleSpecs.NonvanishingTrivializes := by
  intro X M U s h
  let V := nonvanishing s
  let t : Section M V := restrictSection (homOfLE h) s
  apply isIso_of_locally_app (sectionMap t)
  intro x
  obtain ⟨W, ⟨hWU, hW⟩, hxW⟩ := Opens.mem_sSup.mp x.2
  have hWV : W ≤ V := le_sSup ⟨hWU, hW⟩
  refine ⟨V.ι ⁻¹ᵁ W, hxW, ?_⟩
  intro D hD
  let E := V.ι ''ᵁ D
  have hEW : E ≤ W :=
    (V.ι.image_mono hD).trans (V.ι.image_preimage_le W)
  let e := (M.restrictAppIso V.ι D).hom
  let a := (V.ι.appIso D).inv
  have hB := (isIso_sectionMap_iff (restrictSection (homOfLE hWU) s)).mp hW E hEW
  have ht : restrictSection (homOfLE (V.ι_image_le D)) t =
      restrictSection (homOfLE hEW) (restrictSection (homOfLE hWU) s) := by
    simp only [t, restrictSection_comp]
    rfl
  have hB' : Function.Bijective (fun r : Γ(V.toScheme, D) ↦ e ((sectionMap t).app D r)) := by
    have heq (r : Γ(V.toScheme, D)) :
        e ((sectionMap t).app D r) = a r •
          restrictSection (homOfLE hEW) (restrictSection (homOfLE hWU) s) :=
      (sectionMap_app t D r).trans (congrArg (fun m : Section M E ↦ a r • m) ht)
    rw [funext heq]
    exact hB.comp (ConcreteCategory.bijective_of_isIso a)
  exact (ConcreteCategory.isIso_iff_bijective ((sectionMap t).app D)).2
    (((ConcreteCategory.bijective_of_isIso e).of_comp_iff'
      (fun r : Γ(V.toScheme, D) ↦ (sectionMap t).app D r)).mp hB')

private lemma germ_restrict (s : Section M U) (i : V ⟶ U) (x : X) (hx : x ∈ V) :
    LineBundleSpecs.germ x hx (restrictSection i s) =
      LineBundleSpecs.germ x (leOfHom i hx) s :=
  TopCat.Presheaf.germ_res_apply M.presheaf i x hx s

private lemma germ_smul (s : Section M U) (r : Γ(X, U)) (x : X) (hx : x ∈ U) :
    LineBundleSpecs.germ x hx (r • s) =
      (show LineBundleSpecs.StalkRing x from X.presheaf.germ U x hx r) •
        LineBundleSpecs.germ x hx s :=
  PresheafOfModules.germ_smul (R := X.presheaf) M.val x U hx r s

private def frameStalkEquiv (t : Section M U) (ht : IsIso (sectionMap t)) (x : X) (hx : x ∈ U) :
    LineBundleSpecs.StalkRing x ≃ₗ[LineBundleSpecs.StalkRing x] LineBundleSpecs.ModuleStalk M x :=
  LinearEquiv.ofBijective (LinearMap.smulRight LinearMap.id (LineBundleSpecs.germ x hx t)) (by
    have h := (isIso_sectionMap_iff t).mp ht
    constructor
    · intro a b hab
      obtain ⟨W, hWU, hxW, aW, ha⟩ := X.presheaf.exists_le_germ_eq a hx
      obtain ⟨V, hVU, hxV, bV, hb⟩ := X.presheaf.exists_le_germ_eq b hx
      rw [← ha, ← hb] at hab ⊢
      let tW := restrictSection (homOfLE hWU) t
      let tV := restrictSection (homOfLE hVU) t
      have heq : M.presheaf.germ W x hxW (aW • tW) =
          M.presheaf.germ V x hxV (bV • tV) := by
        have eW := (germ_smul tW aW x hxW).trans
          (congrArg (fun z : LineBundleSpecs.ModuleStalk M x ↦
            (show LineBundleSpecs.StalkRing x from X.presheaf.germ W x hxW aW) • z)
            (germ_restrict t (homOfLE hWU) x hxW))
        have eV := (germ_smul tV bV x hxV).trans
          (congrArg (fun z : LineBundleSpecs.ModuleStalk M x ↦
            (show LineBundleSpecs.StalkRing x from X.presheaf.germ V x hxV bV) • z)
            (germ_restrict t (homOfLE hVU) x hxV))
        exact eW.trans (hab.trans eV.symm)
      obtain ⟨D, hxD, dW, dV, hd⟩ := M.presheaf.germ_eq x hxW hxV _ _ heq
      let hDU : D ≤ U := (leOfHom dW).trans hWU
      apply X.presheaf.germ_ext D hxD dW dV
      apply (h D hDU).1
      change X.presheaf.map dW.op aW • restrictSection (homOfLE hDU) t =
        X.presheaf.map dV.op bV • restrictSection (homOfLE hDU) t
      rw [M.map_smul, M.map_smul] at hd
      change X.presheaf.map dW.op aW • restrictSection dW tW =
        X.presheaf.map dV.op bV • restrictSection dV tV at hd
      have hW : dW ≫ homOfLE hWU = homOfLE hDU := Subsingleton.elim _ _
      have hV : dV ≫ homOfLE hVU = homOfLE hDU := Subsingleton.elim _ _
      simpa only [tW, tV, restrictSection_comp, hW, hV] using hd
    · intro m
      obtain ⟨W, hWU, hxW, mW, hm⟩ := M.presheaf.exists_le_germ_eq m hx
      obtain ⟨r, hr⟩ := (h W hWU).2 mW
      refine ⟨X.presheaf.germ W x hxW r, ?_⟩
      change (show LineBundleSpecs.StalkRing x from X.presheaf.germ W x hxW r) •
        LineBundleSpecs.germ x hx t = _
      exact (congrArg (fun a : LineBundleSpecs.ModuleStalk M x ↦
        (show LineBundleSpecs.StalkRing x from X.presheaf.germ W x hxW r) • a)
        (germ_restrict t (homOfLE hWU) x hxW).symm).trans
          ((germ_smul _ _ _ _).symm.trans ((congrArg (M.presheaf.germ W x hxW) hr).trans hm)))

private lemma span_singleton_top_iff_surjective {R A : Type*}
    [CommRing R] [AddCommGroup A] [Module R A] (a : A) :
    Submodule.span R {a} = ⊤ ↔ Function.Surjective (fun r : R ↦ r • a) := by
  constructor
  · intro h m
    exact Submodule.mem_span_singleton.mp (show m ∈ Submodule.span R {a} by rw [h]; trivial)
  · intro h
    apply top_unique
    intro m _
    exact Submodule.mem_span_singleton.mpr (h m)

private lemma span_of_frame {x : X} (e : LineBundleSpecs.StalkRing x ≃ₗ[LineBundleSpecs.StalkRing x]
    LineBundleSpecs.ModuleStalk M x) (r : LineBundleSpecs.StalkRing x) :
    Submodule.span (LineBundleSpecs.StalkRing x) {e r} = ⊤ ↔ IsUnit r := by
  rw [span_singleton_top_iff_surjective, ← Ideal.span_singleton_eq_top]
  change Function.Surjective (fun a : LineBundleSpecs.StalkRing x ↦ a • e r) ↔
    Submodule.span _ {r} = ⊤
  rw [span_singleton_top_iff_surjective]
  constructor
  · intro h a
    obtain ⟨b, hb⟩ := h (e a)
    exact ⟨b, e.injective ((e.map_smul b r).trans hb)⟩
  · intro h a
    obtain ⟨b, hb⟩ := h (e.symm a)
    exact ⟨b, (e.map_smul b r).symm.trans ((congrArg e hb).trans (e.apply_symm_apply a))⟩

private lemma nonvanishing_of_frame_coefficient {W : X.Opens} (s : Section M U)
    (t : Section M V) (ht : IsIso (sectionMap t)) (hWU : W ≤ U) (hWV : W ≤ V)
    (r : Γ(X, W)) (hr : restrictSection (homOfLE hWU) s =
      r • restrictSection (homOfLE hWV) t) :
    X.basicOpen r ≤ nonvanishing s := by
  let D := X.basicOpen r
  have hDU : D ≤ U := (X.basicOpen_le r).trans hWU
  apply le_sSup
  refine ⟨hDU, (isIso_sectionMap_iff _).2 ?_⟩
  intro E hED
  let hEW : E ≤ W := hED.trans (X.basicOpen_le r)
  let a : Γ(X, E) := X.presheaf.map (homOfLE hEW).op r
  have ha : IsUnit a := by
    have ha₀ : IsUnit (X.presheaf.map (homOfLE (X.basicOpen_le r)).op r) :=
      X.toRingedSpace.isUnit_res_basicOpen r
    have ha₁ := ha₀.map (X.presheaf.map (homOfLE hED).op).hom
    change IsUnit (X.presheaf.map (homOfLE hED).op
      (X.presheaf.map (homOfLE (X.basicOpen_le r)).op r)) at ha₁
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp] at ha₁
    exact ha₁
  have hs : restrictSection (homOfLE (hED.trans hDU)) s =
      a • restrictSection (homOfLE (hEW.trans hWV)) t := by
    have h' := congrArg (fun z : Section M W ↦ restrictSection (homOfLE hEW) z) hr
    change M.presheaf.map (homOfLE hEW).op (restrictSection (homOfLE hWU) s) =
      M.presheaf.map (homOfLE hEW).op (r • restrictSection (homOfLE hWV) t) at h'
    rw [M.map_smul] at h'
    change restrictSection (homOfLE hEW) (restrictSection (homOfLE hWU) s) =
      a • restrictSection (homOfLE hEW) (restrictSection (homOfLE hWV) t) at h'
    have eU : homOfLE hEW ≫ homOfLE hWU = homOfLE (hED.trans hDU) := Subsingleton.elim _ _
    have eV : homOfLE hEW ≫ homOfLE hWV = homOfLE (hEW.trans hWV) := Subsingleton.elim _ _
    simpa only [restrictSection_comp, eU, eV] using h'
  change Function.Bijective (fun b : Γ(X, E) ↦
    b • restrictSection (homOfLE hED) (restrictSection (homOfLE hDU) s))
  have eU : homOfLE hED ≫ homOfLE hDU = homOfLE (hED.trans hDU) := Subsingleton.elim _ _
  rw [restrictSection_comp, eU, hs]
  have hB := (isIso_sectionMap_iff t).mp ht E (hEW.trans hWV)
  have hm : Function.Bijective (fun b : Γ(X, E) ↦ b * a) := by
    exact IsUnit.isUnit_iff_mulRight_bijective.mp ha
  simpa only [Function.comp_def, mul_smul] using hB.comp hm

theorem nonvanishingGerm : LineBundleSpecs.NonvanishingGerm := by
  intro X M hM U s x hx
  constructor
  · intro h
    obtain ⟨V, ⟨hVU, hV⟩, hxV⟩ := Opens.mem_sSup.mp h
    let t := restrictSection (homOfLE hVU) s
    have he := (frameStalkEquiv t hV x hxV).surjective
    change Submodule.span (LineBundleSpecs.StalkRing x) {LineBundleSpecs.germ x hx s} = ⊤
    rw [span_singleton_top_iff_surjective, ← germ_restrict s (homOfLE hVU) x hxV]
    exact he
  · intro h
    obtain ⟨V, hxV, ⟨e⟩⟩ := hM x
    let t := (sectionEquiv M V).symm e.inv
    have ht : IsIso (sectionMap t) := by
      change IsIso ((sectionEquiv M V) t)
      rw [Equiv.apply_symm_apply]
      infer_instance
    let W := U ⊓ V
    obtain ⟨r, hr⟩ := ((isIso_sectionMap_iff t).mp ht W inf_le_right).2
      (restrictSection (homOfLE inf_le_left) s)
    have hxW : x ∈ W := ⟨hx, hxV⟩
    let E := frameStalkEquiv t ht x hxV
    have hg : LineBundleSpecs.germ x hx s = E (X.presheaf.germ W x hxW r) := by
      change LineBundleSpecs.germ x hx s =
        (show LineBundleSpecs.StalkRing x from X.presheaf.germ W x hxW r) •
          LineBundleSpecs.germ x hxV t
      rw [← germ_restrict s (homOfLE inf_le_left) x hxW, ← hr, germ_smul, germ_restrict]
    have hu := (span_of_frame E (X.presheaf.germ W x hxW r)).mp (hg ▸ h)
    exact nonvanishing_of_frame_coefficient s t ht inf_le_left inf_le_right r hr.symm
      ((X.mem_basicOpen r x hxW).2 hu)

theorem nonvanishingFiber : LineBundleSpecs.NonvanishingFiber := by
  intro X M hM U s x hx
  rw [nonvanishingGerm X M hM U s x hx]
  obtain ⟨V, hxV, ⟨e⟩⟩ := hM x
  let t := (sectionEquiv M V).symm e.inv
  have ht : IsIso (sectionMap t) := by
    change IsIso ((sectionEquiv M V) t)
    rw [Equiv.apply_symm_apply]
    infer_instance
  let E := frameStalkEquiv t ht x hxV
  let r := E.symm (LineBundleSpecs.germ x hx s)
  have he : E r = LineBundleSpecs.germ x hx s := E.apply_symm_apply _
  change (Submodule.span (LineBundleSpecs.StalkRing x) {LineBundleSpecs.germ x hx s} = ⊤) ↔
    Submodule.Quotient.mk (p := IsLocalRing.maximalIdeal (LineBundleSpecs.StalkRing x) • ⊤)
      (LineBundleSpecs.germ x hx s) ≠ 0
  rw [← he, span_of_frame E r, Ne, Submodule.Quotient.mk_eq_zero]
  let I := IsLocalRing.maximalIdeal (LineBundleSpecs.StalkRing x)
  have hh := Submodule.comap_smul_top_of_surjective I E.toLinearMap E.surjective
  change IsUnit r ↔ ¬ r ∈ Submodule.comap E.toLinearMap (I • ⊤)
  rw [hh, LinearMap.ker_eq_bot.mpr E.injective, sup_bot_eq]
  change IsUnit r ↔ r ∉ I • (⊤ : Ideal (LineBundleSpecs.StalkRing x))
  rw [Ideal.smul_eq_mul, Ideal.mul_top]
  exact IsLocalRing.notMem_maximalIdeal.symm

end Nonvanishing

private def mapHomOn {A A' B B' : X.Modules} {U : X.Opens} (f : A' ⟶ A) (g : B ⟶ B')
    (a : HomOn A B U) : HomOn A' B' U :=
  ⟨Functor.whiskerLeft (Over.forget U).op f.mapPresheaf ≫ a.val ≫
      Functor.whiskerLeft (Over.forget U).op g.mapPresheaf, by
    intro V r m
    change g.app V.left (a.val.apply V (f.app V.left (r • m))) =
      r • g.app V.left (a.val.apply V (f.app V.left m))
    rw [Scheme.Modules.Hom.app_smul, a.map_smul, Scheme.Modules.Hom.app_smul]⟩

private def homPresheafMap {A A' B B' : X.Modules} (f : A' ⟶ A) (g : B ⟶ B') :
    LineBundleSpecs.homPresheaf A B ⟶ LineBundleSpecs.homPresheaf A' B' where
  app U := ModuleCat.ofHom
      (X := (LineBundleSpecs.homPresheaf A B).obj U)
      (Y := (LineBundleSpecs.homPresheaf A' B').obj U)
    { toFun := mapHomOn f g
      map_add' := fun a b ↦ homOn_ext fun V m ↦ by
        change g.app V.left
            ((show HomOn A B U.unop from a).val.apply V (f.app V.left m) +
              (show HomOn A B U.unop from b).val.apply V (f.app V.left m)) =
          g.app V.left ((show HomOn A B U.unop from a).val.apply V (f.app V.left m)) +
            g.app V.left ((show HomOn A B U.unop from b).val.apply V (f.app V.left m))
        exact (ConcreteCategory.hom (C := Ab.{u}) (g.app V.left)).map_add _ _
      map_smul' := fun r a ↦ homOn_ext fun V m ↦ by
        let r' : Γ(X, V.left) := X.presheaf.map V.hom.op r
        let v : Section B V.left := (show HomOn A B U.unop from a).val.apply V (f.app V.left m)
        change g.app V.left (r' • v) = r' • g.app V.left v
        exact g.app_smul r' v }
  naturality _ := ModuleCat.hom_ext (LinearMap.ext fun _ ↦ homOn_ext fun _ _ ↦ rfl)

private def homPresheafCongr {A A' B B' : X.Modules} (e : A ≅ A') (d : B ≅ B') :
    LineBundleSpecs.homPresheaf A B ≅ LineBundleSpecs.homPresheaf A' B' where
  hom := homPresheafMap e.inv d.hom
  inv := homPresheafMap e.hom d.inv
  hom_inv_id := by
    apply PresheafOfModules.hom_ext
    intro U
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    apply homOn_ext
    intro V m
    change d.inv.app V.left (d.hom.app V.left
      ((show HomOn A B U.unop from a).val.apply V (e.inv.app V.left (e.hom.app V.left m)))) =
        (show HomOn A B U.unop from a).val.apply V m
    have hi : e.inv.app V.left (e.hom.app V.left m) = m := congr($(e.hom_inv_id).app V.left m)
    have hj (z : Section B V.left) : d.inv.app V.left (d.hom.app V.left z) = z :=
      congr($(d.hom_inv_id).app V.left z)
    rw [hi, hj]
  inv_hom_id := by
    apply PresheafOfModules.hom_ext
    intro U
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    apply homOn_ext
    intro V m
    change d.hom.app V.left (d.inv.app V.left
      ((show HomOn A' B' U.unop from a).val.apply V (e.hom.app V.left (e.inv.app V.left m)))) =
        (show HomOn A' B' U.unop from a).val.apply V m
    have hi : e.hom.app V.left (e.inv.app V.left m) = m := congr($(e.inv_hom_id).app V.left m)
    have hj (z : Section B' V.left) : d.hom.app V.left (d.inv.app V.left z) = z :=
      congr($(d.inv_hom_id).app V.left z)
    rw [hi, hj]

/-- Internal Hom is contravariant in the source and covariant in the target. -/
def internalHomIso {A A' B B' : X.Modules} (e : A ≅ A') (d : B ≅ B') :
    internalHom A B ≅ internalHom A' B' :=
  sheafifyIso (homPresheafCongr e d)

private def homOnFromSection (N : X.Modules) (U : X.Opens) (s : Section N U) :
    HomOn (unit X) N U :=
  ⟨{ app := fun V ↦ AddCommGrpCat.ofHom
        { toFun := fun r ↦ (show Γ(X, V.unop.left) from r) • restrictSection V.unop.hom s
          map_zero' := by
            change (0 : Γ(X, V.unop.left)) • restrictSection V.unop.hom s = 0
            simp
          map_add' := fun a b ↦ by
            change ((show Γ(X, V.unop.left) from a) + (show Γ(X, V.unop.left) from b)) •
              restrictSection V.unop.hom s = _
            rw [add_smul] }
     naturality := by
       intro V W i
       apply AddCommGrpCat.ext
       intro r
       change X.presheaf.map i.unop.left.op r • restrictSection W.unop.hom s =
         N.presheaf.map i.unop.left.op ((show Γ(X, V.unop.left) from r) • restrictSection V.unop.hom s)
       rw [N.map_smul]
       change _ = X.presheaf.map i.unop.left.op r •
         restrictSection i.unop.left (restrictSection V.unop.hom s)
       rw [restrictSection_comp, Over.w] }, by
    intro V r m
    change (r * (show Γ(X, V.left) from m)) • restrictSection V.hom s =
      r • (show Γ(X, V.left) from m) • restrictSection V.hom s
    rw [mul_smul]⟩

private lemma homOnUnit_apply (N : X.Modules) (U : X.Opens) (a : HomOn (unit X) N U)
    (V : Over U) (r : Γ(X, V.left)) :
    a.val.apply V r = r • restrictSection V.hom (a.val.apply (Over.mk (𝟙 U)) (1 : Γ(X, U))) := by
  let i : V ⟶ Over.mk (𝟙 U) := Over.homMk V.hom
  have h := congr($(a.val.naturality i.op) (1 : Γ(X, U)))
  change a.val.apply V (X.presheaf.map V.hom.op 1) =
    restrictSection V.hom (a.val.apply (Over.mk (𝟙 U)) (1 : Γ(X, U))) at h
  rw [map_one] at h
  have h' := a.map_smul V r (1 : Γ(X, V.left))
  change a.val.apply V (r * (1 : Γ(X, V.left))) = r • a.val.apply V (1 : Γ(X, V.left)) at h'
  rw [mul_one] at h'
  exact h'.trans (congrArg (fun s : Section N V.left ↦ r • s) h)

private def homPresheafUnitIso (N : X.Modules) :
    LineBundleSpecs.homPresheaf (unit X) N ≅ N.val := by
  let k (U : X.Opensᵒᵖ) :
      (LineBundleSpecs.homPresheaf (unit X) N).obj U ⟶ N.val.obj U :=
    ModuleCat.ofHom (X := (LineBundleSpecs.homPresheaf (unit X) N).obj U)
      ((LinearMap.applyₗ (R := Γ(X, U.unop)) (1 : Γ(X, U.unop))).comp (homEvaluationAt (unit X) N U))
  letI (U : X.Opensᵒᵖ) : IsIso (k U) := (ConcreteCategory.isIso_iff_bijective _).2 (by
    constructor
    · intro a b h
      apply homOn_ext
      intro V m
      rw [homOnUnit_apply N U.unop a V m, homOnUnit_apply N U.unop b V m]
      exact congrArg (fun s : Section N U.unop ↦ (show Γ(X, V.left) from m) • restrictSection V.hom s) h
    · intro s
      refine ⟨homOnFromSection N U.unop s, ?_⟩
      change (1 : Γ(X, U.unop)) • restrictSection (𝟙 U.unop) s = s
      simp [LineBundleSpecs.restrictSection])
  refine PresheafOfModules.isoMk (fun U ↦ asIso (k U)) ?_
  intro U V i
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  let b : HomOn (unit X) N U.unop := a
  let j : Over.mk i.unop ⟶ Over.mk (𝟙 U.unop) := Over.homMk i.unop
  have h := congr($(b.val.naturality j.op) (1 : Γ(X, U.unop)))
  change b.val.apply (Over.mk i.unop) (X.presheaf.map i 1) =
    N.presheaf.map i (b.val.apply (Over.mk (𝟙 U.unop)) (1 : Γ(X, U.unop))) at h
  rw [map_one] at h
  exact h

/-- Internal Hom out of the structure module is the target module. -/
def homUnitIso (M : X.Modules) : internalHom (unit X) M ≅ M :=
  sheafifyIso (homPresheafUnitIso M) ≪≫ sheafifyCounitIso M

theorem dualIsLineBundle : LineBundleSpecs.DualIsLineBundle := by
  intro X M hM x
  obtain ⟨U, hx, ⟨e⟩⟩ := hM x
  exact ⟨U, hx, ⟨homRestrictIso U.ι M (unit X) ≪≫
    internalHomIso e (Scheme.Modules.restrictUnitIso U.ι) ≪≫ homUnitIso _⟩⟩

theorem powerIsLineBundle : LineBundleSpecs.PowerIsLineBundle := by
  intro X M hM n
  have hp (N : X.Modules) (hN : IsLineBundle N) (n : ℕ) :
      IsLineBundle (tensorPower N n) := by
    induction n with
    | zero => exact unitIsLineBundle X
    | succ n ih => exact tensorIsLineBundle X _ _ ih hN
  cases n with
  | ofNat m => exact hp M hM m
  | negSucc m => exact hp (dual M) (dualIsLineBundle X M hM) (m + 1)

private lemma homEvaluationPresheaf_unit (N : X.Modules) :
    homEvaluationPresheaf (unit X) N =
      ((homPresheafUnitIso N).hom ⊗ₘ 𝟙 (unit X).val) ≫ (ρ_ N.val).hom := by
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro a r
  let b : Section N U.unop :=
    (show HomOn (unit X) N U.unop from a).val.apply (Over.mk (𝟙 U.unop)) (1 : Γ(X, U.unop))
  change (show HomOn (unit X) N U.unop from a).val.apply (Over.mk (𝟙 U.unop)) r =
    (show Γ(X, U.unop) from r) • b
  exact (homOnUnit_apply N U.unop a (Over.mk (𝟙 U.unop)) r).trans (by
    simp [LineBundleSpecs.restrictSection]
    rfl)

private lemma homEvaluationPresheaf_of_frame {M N : X.Modules} (e : M ≅ unit X) :
    IsIso (homEvaluationPresheaf M N) := by
  let E := MonoidalCategory.tensorIso (homPresheafCongr e (Iso.refl N))
    ((Scheme.Modules.toPresheafOfModules X).mapIso e)
  have h : homEvaluationPresheaf M N = E.hom ≫ homEvaluationPresheaf (unit X) N := by
    apply PresheafOfModules.hom_ext
    intro U
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro a m
    let b : HomOn M N U.unop := a
    change b.val.apply (Over.mk (𝟙 U.unop)) m =
      b.val.apply (Over.mk (𝟙 U.unop)) (e.inv.app U.unop (e.hom.app U.unop m))
    rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, e.hom_inv_id]
    rfl
  rw [h, homEvaluationPresheaf_unit]
  infer_instance

private lemma restrict_homEvaluationPresheaf (f : X ⟶ Y) [IsOpenImmersion f]
    {M N : Y.Modules} (e : M.restrict f ≅ unit X) :
    IsIso ((restrictPresheaf f).map (homEvaluationPresheaf M N)) := by
  let E := restrictPresheafTensorIso f (LineBundleSpecs.homPresheaf M N) M.val
  let D := MonoidalCategory.tensorIso (restrictHomPresheafIso f M N)
    (Iso.refl (M.restrict f).val)
  have h : E.hom ≫ (restrictPresheaf f).map (homEvaluationPresheaf M N) =
      D.hom ≫ homEvaluationPresheaf (M.restrict f) (N.restrict f) := by
    apply PresheafOfModules.hom_ext
    intro U
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro a m
    let b : HomOn M N (f ''ᵁ U.unop) := a
    change b.val.apply (Over.mk (𝟙 (f ''ᵁ U.unop))) m =
      b.val.apply (Over.mk (f.opensFunctor.map (𝟙 U.unop))) m
    rw [CategoryTheory.Functor.map_id]
  have := homEvaluationPresheaf_of_frame (N := N.restrict f) e
  rw [← isIso_comp_left_iff E.hom, h]
  infer_instance

private lemma restrictAssociatedIso_naturality (f : X ⟶ Y) [IsOpenImmersion f]
    {P Q : Y.PresheafOfModules} (a : P ⟶ Q) :
    (sheafify X).map ((restrictPresheaf f).map a) ≫ (restrictAssociatedIso f Q).hom =
      (restrictAssociatedIso f P).hom ≫ (Scheme.Modules.restrictFunctor f).map ((sheafify Y).map a) := by
  have hP := extendPresheaf_fac (N := (associated P).restrict f)
    ((restrictPresheaf f).map (sheafifyUnit P))
  have hQ := extendPresheaf_fac (N := (associated Q).restrict f)
    ((restrictPresheaf f).map (sheafifyUnit Q))
  have hn (p : Y.PresheafOfModules) : (restrictAssociatedIso f p).hom =
      extendPresheaf (N := (associated p).restrict f) ((restrictPresheaf f).map (sheafifyUnit p)) := rfl
  rw [hn, hn]
  apply extendPresheaf_ext
  change sheafifyUnit ((restrictPresheaf f).obj P) ≫
      ((sheafify X).map ((restrictPresheaf f).map a)).val ≫
        (extendPresheaf (N := (associated Q).restrict f) ((restrictPresheaf f).map (sheafifyUnit Q))).val =
    sheafifyUnit ((restrictPresheaf f).obj P) ≫
      (extendPresheaf (N := (associated P).restrict f) ((restrictPresheaf f).map (sheafifyUnit P))).val ≫
      (restrictPresheaf f).map ((sheafify Y).map a).val
  have h₀ : sheafifyUnit ((restrictPresheaf f).obj P) ≫ ((sheafify X).map ((restrictPresheaf f).map a)).val =
      (restrictPresheaf f).map a ≫ sheafifyUnit ((restrictPresheaf f).obj Q) :=
    ((sheafifyAdj X).unit.naturality ((restrictPresheaf f).map a)).symm
  rw [← Category.assoc, h₀, Category.assoc, hQ, ← Category.assoc, hP,
    ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
  exact congrArg ((restrictPresheaf f).map) ((sheafifyAdj Y).unit.naturality a)

private lemma restrict_associated_map_isIso (f : X ⟶ Y) [IsOpenImmersion f]
    {P Q : Y.PresheafOfModules} (a : P ⟶ Q) [IsIso ((restrictPresheaf f).map a)] :
    IsIso ((Scheme.Modules.restrictFunctor f).map ((sheafify Y).map a)) := by
  rw [← isIso_comp_left_iff (restrictAssociatedIso f P).hom, ← restrictAssociatedIso_naturality]
  infer_instance

private lemma restrict_eval_isIso (f : X ⟶ Y) [IsOpenImmersion f]
    {M N : Y.Modules} (e : M.restrict f ≅ unit X) :
    IsIso ((Scheme.Modules.restrictFunctor f).map (eval M N)) := by
  let a := MonoidalCategory.tensorHom (homPresheafIso M N).inv (𝟙 M.val)
  let b := homEvaluationPresheaf M N
  have he : eval M N = (sheafify Y).map (a ≫ b) ≫ (sheafifyCounitIso N).hom :=
    Adjunction.homEquiv_counit _ _ _ _
  have h := restrict_homEvaluationPresheaf f (N := N) e
  have hb : IsIso ((restrictPresheaf f).map (a ≫ b)) := by
    rw [CategoryTheory.Functor.map_comp]
    have ha : IsIso a := inferInstanceAs
      (IsIso (MonoidalCategory.tensorIso (homPresheafIso M N).symm (Iso.refl M.val)).hom)
    infer_instance
  rw [he, CategoryTheory.Functor.map_comp]
  have := restrict_associated_map_isIso f (a ≫ b)
  infer_instance

theorem dualEvaluation : LineBundleSpecs.DualEvaluation := by
  intro X M hM
  refine ⟨eval M (unit X), isEvaluation_eval M (unit X), ?_⟩
  apply isIso_of_locally_app
  intro x
  obtain ⟨U, hx, ⟨e⟩⟩ := hM x
  refine ⟨U, hx, fun V hV ↦ ?_⟩
  have hi := restrict_eval_isIso V.ι (N := unit X) (restrictFrame hV e)
  have h := (Scheme.Modules.Hom.isIso_iff_isIso_app).mp hi ⊤
  have htop : V.ι ''ᵁ (⊤ : V.toScheme.Opens) = V := by simp
  have h' : IsIso ((eval M (unit X)).app (V.ι ''ᵁ (⊤ : V.toScheme.Opens))) := h
  exact htop ▸ h'

/-- The trivial line bundle. -/
def trivialLineBundle (X : Scheme.{u}) : LineBundle X :=
  ⟨unit X, unitIsLineBundle X⟩

/-- Tensor product of line bundles. -/
def tensorLineBundle (L M : LineBundle X) : LineBundle X :=
  ⟨tensor L.val M.val, tensorIsLineBundle X _ _ L.property M.property⟩

/-- Dual of a line bundle. -/
def dualLineBundle (L : LineBundle X) : LineBundle X :=
  ⟨dual L.val, dualIsLineBundle X _ L.property⟩

/-- Signed powers of line bundles. -/
def powerLineBundle (L : LineBundle X) (n : ℤ) : LineBundle X :=
  ⟨intPower L.val n, powerIsLineBundle X _ L.property n⟩

/-- Pullback of a line bundle along an arbitrary morphism of schemes. -/
def pullbackLineBundle (f : X ⟶ Y) (L : LineBundle Y) : LineBundle X :=
  ⟨(Scheme.Modules.pullback f).obj L.val, pullbackIsLineBundle f _ L.property⟩

private def picMul : Pic X → Pic X → Pic X :=
  Quotient.map₂ tensorLineBundle (fun _ _ ⟨e⟩ _ _ ⟨d⟩ ↦ ⟨tensorIso e d⟩)

private def picInv : Pic X → Pic X :=
  Quotient.map dualLineBundle (fun _ _ ⟨e⟩ ↦ ⟨internalHomIso e (Iso.refl _)⟩)

/-- The Picard group of a scheme, with tensor product and dual. -/
instance picCommGroup (X : Scheme.{u}) : CommGroup (Pic X) where
  one := picClass (trivialLineBundle X)
  mul := picMul
  inv := picInv
  mul_assoc := by
    intro a b c
    refine Quotient.inductionOn₃ a b c fun L M N ↦ ?_
    exact Quotient.sound ⟨tensorAssociator L.val M.val N.val⟩
  one_mul := by
    intro a
    refine Quotient.inductionOn a fun L ↦ ?_
    exact Quotient.sound ⟨tensorUnitLeft L.val⟩
  mul_one := by
    intro a
    refine Quotient.inductionOn a fun L ↦ ?_
    exact Quotient.sound ⟨tensorUnitRight L.val⟩
  mul_comm := by
    intro a b
    refine Quotient.inductionOn₂ a b fun L M ↦ ?_
    exact Quotient.sound ⟨tensorSymmetry L.val M.val⟩
  inv_mul_cancel := by
    intro a
    refine Quotient.inductionOn a fun L ↦ ?_
    obtain ⟨e, _, he⟩ := dualEvaluation X L.val L.property
    exact Quotient.sound ⟨@asIso _ _ _ _ e he⟩

theorem picGroup : LineBundleSpecs.PicGroup := by
  intro X
  exact ⟨picCommGroup X, fun _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- The map on isomorphism classes of line bundles induced by pullback. -/
def pullbackPicClass (f : X ⟶ Y) : Pic Y → Pic X :=
  Quotient.map (pullbackLineBundle f) (fun _ _ ⟨e⟩ ↦ ⟨(Scheme.Modules.pullback f).mapIso e⟩)

@[simp]
theorem pullbackPicClass_id (X : Scheme.{u}) (a : Pic X) :
    pullbackPicClass (𝟙 X) a = a := by
  refine Quotient.inductionOn a fun L ↦ ?_
  exact Quotient.sound ⟨(Scheme.Modules.pullbackId (X := X)).app L.val⟩

@[simp]
theorem pullbackPicClass_comp (f : X ⟶ Y) (g : Y ⟶ Z) (a : Pic Z) :
    pullbackPicClass (f ≫ g) a = pullbackPicClass f (pullbackPicClass g a) := by
  refine Quotient.inductionOn a fun L ↦ ?_
  exact Quotient.sound ⟨(Scheme.Modules.pullbackComp f g).symm.app L.val⟩

/-- Pull a section back to the inverse image of its open. -/
def pullbackSection (f : X ⟶ Y) {M : Y.Modules} {U : Y.Opens} (s : Section M U) :
    Section ((Scheme.Modules.pullback f).obj M) (f ⁻¹ᵁ U) :=
  ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).app U s

/-- Restriction commutes with forming the tensor of two sections. -/
theorem restrictSection_tensorSection {M N : X.Modules} {U V : X.Opens} (i : V ⟶ U)
    (s : Section M U) (t : Section N U) :
    restrictSection i (tensorSection M N U s t) =
      tensorSection M N V (restrictSection i s) (restrictSection i t) :=
  (PresheafOfModules.naturality_apply (tensorToSheaf M N) i.op
    (s ⊗ₜ[Γ(X, U)] t)).symm

private def pushTensorPresheaf (f : X ⟶ Y) (M N : X.Modules) :
    tensorPresheaf ((Scheme.Modules.pushforward f).obj M) ((Scheme.Modules.pushforward f).obj N) ⟶
      ((Scheme.Modules.pushforward f).obj (tensor M N)).val :=
  tensorPresheafDesc
    (fun U ↦
      { toFun := fun a ↦
          { toFun := fun b ↦ tensorSection M N (f ⁻¹ᵁ U.unop) a b
            map_add' := fun b b' ↦ by
              change (tensorToSheaf M N).app _ (a ⊗ₜ[Γ(X, f ⁻¹ᵁ U.unop)] (b + b')) = _
              rw [TensorProduct.tmul_add]
              exact map_add ((tensorToSheaf M N).app _).hom _ _
            map_smul' := fun r b ↦ by
              let c : Γ(X, f ⁻¹ᵁ U.unop) := f.app U.unop r
              change (tensorToSheaf M N).app _ (a ⊗ₜ[Γ(X, f ⁻¹ᵁ U.unop)] (c • (show Section N (f ⁻¹ᵁ U.unop) from b))) =
                c • (tensorSection M N (f ⁻¹ᵁ U.unop) a b)
              rw [TensorProduct.tmul_smul]
              exact ((tensorToSheaf M N).app _).hom.map_smul c _ }
        map_add' := fun a a' ↦ LinearMap.ext fun b ↦ by
          change (tensorToSheaf M N).app _ ((a + a') ⊗ₜ[Γ(X, f ⁻¹ᵁ U.unop)] b) = _
          rw [TensorProduct.add_tmul]
          exact map_add ((tensorToSheaf M N).app _).hom _ _
        map_smul' := fun r a ↦ LinearMap.ext fun b ↦ by
          let c : Γ(X, f ⁻¹ᵁ U.unop) := f.app U.unop r
          change (tensorToSheaf M N).app _ ((c • (show Section M (f ⁻¹ᵁ U.unop) from a)) ⊗ₜ[Γ(X, f ⁻¹ᵁ U.unop)] b) =
            c • (tensorSection M N (f ⁻¹ᵁ U.unop) a b)
          rw [← TensorProduct.smul_tmul' (R := Γ(X, f ⁻¹ᵁ U.unop))]
          exact ((tensorToSheaf M N).app _).hom.map_smul c _ })
    (fun i a b ↦ restrictSection_tensorSection ((Opens.map f.base).map i.unop) a b)

/-- The canonical map from a pullback of a tensor to the tensor of the pullbacks. -/
def pullbackTensorHom (f : X ⟶ Y) (M N : Y.Modules) :
    (Scheme.Modules.pullback f).obj (tensor M N) ⟶
      tensor ((Scheme.Modules.pullback f).obj M) ((Scheme.Modules.pullback f).obj N) :=
  let adj := Scheme.Modules.pullbackPushforwardAdjunction f
  (adj.homEquiv _ _).symm
    (extendPresheaf (((adj.unit.app M).val ⊗ₘ (adj.unit.app N).val) ≫
      pushTensorPresheaf f ((Scheme.Modules.pullback f).obj M) ((Scheme.Modules.pullback f).obj N)))

/-- The pullback comparison acts on local tensors by pulling back both factors. -/
theorem pullbackTensorHom_section (f : X ⟶ Y) (M N : Y.Modules) (U : Y.Opens)
    (s : Section M U) (t : Section N U) :
    (pullbackTensorHom f M N).app (f ⁻¹ᵁ U) (pullbackSection f (tensorSection M N U s t)) =
      tensorSection ((Scheme.Modules.pullback f).obj M) ((Scheme.Modules.pullback f).obj N)
        (f ⁻¹ᵁ U) (pullbackSection f s) (pullbackSection f t) := by
  let adj := Scheme.Modules.pullbackPushforwardAdjunction f
  let k := ((adj.unit.app M).val ⊗ₘ (adj.unit.app N).val) ≫
    pushTensorPresheaf f ((Scheme.Modules.pullback f).obj M) ((Scheme.Modules.pullback f).obj N)
  have h₀ : adj.unit.app (tensor M N) ≫ (Scheme.Modules.pushforward f).map (pullbackTensorHom f M N) =
      extendPresheaf k :=
    (Adjunction.homEquiv_unit adj (tensor M N) _ (pullbackTensorHom f M N)).symm.trans
      ((adj.homEquiv (tensor M N) _).apply_symm_apply (extendPresheaf k))
  have h₁ := extendPresheaf_fac k
  have h₂ : tensorToSheaf M N = sheafifyUnit (tensorPresheaf M N) :=
    (sheafifyAdj Y).homEquiv_id _
  have h₃ := congr($(h₀).app U (tensorSection M N U s t))
  have h₄ := congr($(h₁).app (op U) (s ⊗ₜ[Γ(Y, U)] t))
  refine h₃.trans ?_
  change (extendPresheaf k).app U ((tensorToSheaf M N).app (op U) (s ⊗ₜ[Γ(Y, U)] t)) = _
  rw [h₂]
  exact h₄

/-- Apply two module morphisms to the factors of a sheaf tensor product. -/
def tensorMap {A B C D : X.Modules} (a : A ⟶ C) (b : B ⟶ D) :
    tensor A B ⟶ tensor C D :=
  (sheafify X).map (a.val ⊗ₘ b.val)

theorem tensorMap_section {A B C D : X.Modules} (a : A ⟶ C) (b : B ⟶ D)
    (U : X.Opens) (s : Section A U) (t : Section B U) :
    (tensorMap a b).app U (tensorSection A B U s t) =
      tensorSection C D U (a.app U s) (b.app U t) := by
  have h := (sheafifyAdj X).unit.naturality (a.val ⊗ₘ b.val)
  exact (congr($(h).app (op U) (s ⊗ₜ[Γ(X, U)] t))).symm

private lemma pullbackSection_map (f : X ⟶ Y) {A B : Y.Modules} (a : A ⟶ B)
    (U : Y.Opens) (s : Section A U) :
    ((Scheme.Modules.pullback f).map a).app (f ⁻¹ᵁ U) (pullbackSection f s) =
      pullbackSection f (a.app U s) := by
  exact (congr($((Scheme.Modules.pullbackPushforwardAdjunction f).unit.naturality a).app U s)).symm

private lemma pullbackTensor_hom_ext (f : X ⟶ Y) {M N : Y.Modules} {P : X.Modules}
    {g h : (Scheme.Modules.pullback f).obj (tensor M N) ⟶ P}
    (H : ∀ (U : Y.Opens) (s : Section M U) (t : Section N U),
      g.app (f ⁻¹ᵁ U) (pullbackSection f (tensorSection M N U s t)) =
      h.app (f ⁻¹ᵁ U) (pullbackSection f (tensorSection M N U s t))) : g = h := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _).injective
  apply tensor_hom_ext
  intro U s t
  simp only [Adjunction.homEquiv_unit, Scheme.Modules.Hom.comp_app]
  exact H U s t

private lemma pullbackTensorHom_naturality (f : X ⟶ Y) {M N M' N' : Y.Modules}
    (a : M ⟶ M') (b : N ⟶ N') :
    (Scheme.Modules.pullback f).map (tensorMap a b) ≫ pullbackTensorHom f M' N' =
      pullbackTensorHom f M N ≫
        tensorMap ((Scheme.Modules.pullback f).map a) ((Scheme.Modules.pullback f).map b) := by
  apply pullbackTensor_hom_ext f
  intro U s t
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, pullbackSection_map,
    tensorMap_section, pullbackTensorHom_section]

private lemma pullbackSection_comp (f : X ⟶ Y) (g : Y ⟶ Z) {M : Z.Modules}
    (U : Z.Opens) (s : Section M U) :
    ((Scheme.Modules.pullbackComp f g).inv.app M).app ((f ≫ g) ⁻¹ᵁ U)
      (pullbackSection (f ≫ g) s) = pullbackSection f (pullbackSection g s) := by
  let A := (Scheme.Modules.pullbackPushforwardAdjunction g).comp
    (Scheme.Modules.pullbackPushforwardAdjunction f)
  let B := Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g)
  have h := unit_conjugateEquiv A B (Scheme.Modules.pullbackComp f g).inv M
  change A.unit.app M ≫ _ = B.unit.app M ≫ _ at h
  rw [show conjugateEquiv A B (Scheme.Modules.pullbackComp f g).inv =
      (Scheme.Modules.pushforwardComp f g).hom from Scheme.Modules.conjugateEquiv_pullbackComp_inv f g] at h
  exact (congr($(h).app U s)).symm

private lemma pullbackSection_comp_hom (f : X ⟶ Y) (g : Y ⟶ Z) {M : Z.Modules}
    (U : Z.Opens) (s : Section M U) :
    ((Scheme.Modules.pullbackComp f g).hom.app M).app ((f ≫ g) ⁻¹ᵁ U)
      (pullbackSection f (pullbackSection g s)) = pullbackSection (f ≫ g) s := by
  rw [← pullbackSection_comp f g U s]
  exact congr($((Scheme.Modules.pullbackComp f g).inv_hom_id_app M).app ((f ≫ g) ⁻¹ᵁ U)
    (pullbackSection (f ≫ g) s))

set_option maxHeartbeats 600000 in
private lemma pullbackTensorHom_comp (f : X ⟶ Y) (g : Y ⟶ Z) (M N : Z.Modules) :
    pullbackTensorHom (f ≫ g) M N =
      (Scheme.Modules.pullbackComp f g).inv.app (tensor M N) ≫
        (Scheme.Modules.pullback f).map (pullbackTensorHom g M N) ≫
          pullbackTensorHom f ((Scheme.Modules.pullback g).obj M) ((Scheme.Modules.pullback g).obj N) ≫
            tensorMap ((Scheme.Modules.pullbackComp f g).hom.app M)
              ((Scheme.Modules.pullbackComp f g).hom.app N) := by
  apply pullbackTensor_hom_ext (f ≫ g)
  intro U s t
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  rw [pullbackTensorHom_section, pullbackSection_comp]
  have h0 := pullbackTensorHom_section g M N U s t
  have h1 := pullbackSection_map f (pullbackTensorHom g M N) (g ⁻¹ᵁ U)
    (pullbackSection g (tensorSection M N U s t))
  have h2 := congrArg (pullbackSection f) h0
  have h3 := pullbackTensorHom_section f ((Scheme.Modules.pullback g).obj M)
    ((Scheme.Modules.pullback g).obj N) (g ⁻¹ᵁ U) (pullbackSection g s) (pullbackSection g t)
  have h4 := tensorMap_section ((Scheme.Modules.pullbackComp f g).hom.app M)
    ((Scheme.Modules.pullbackComp f g).hom.app N) ((f ≫ g) ⁻¹ᵁ U)
    (pullbackSection f (pullbackSection g s)) (pullbackSection f (pullbackSection g t))
  erw [h1.trans h2, h3, h4, pullbackSection_comp_hom f g U s, pullbackSection_comp_hom f g U t]

private lemma pullbackUnitIso_section (f : X ⟶ Y) (U : Y.Opens) (r : Γ(Y, U)) :
    (pullbackUnitIso f).hom.app (f ⁻¹ᵁ U) (pullbackSection (M := unit Y) f r) = f.app U r := by
  let adj := Scheme.Modules.pullbackPushforwardAdjunction f
  have h : adj.unit.app (unit Y) ≫ (Scheme.Modules.pushforward f).map (pullbackUnitIso f).hom =
      (show unit Y ⟶ (Scheme.Modules.pushforward f).obj (unit X) from
        SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom) :=
    (Adjunction.homEquiv_unit adj (unit Y) (unit X) (pullbackUnitIso f).hom).symm.trans
      (SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit
        (F := Opens.map f.base) f.toRingCatSheafHom)
  exact congr($(h).app U r)

private lemma tensorUnitLeft_section (M : X.Modules) (U : X.Opens)
    (r : Γ(X, U)) (s : Section M U) :
    (tensorUnitLeft M).hom.app U (tensorSection (unit X) M U r s) = r • s := by
  let a : tensorPresheaf (unit X) M ⟶ M.val :=
    (λ_ (show CommModules X from M.val)).hom
  have h : (tensorUnitLeft M).hom = extendPresheaf a :=
    (Adjunction.homEquiv_counit (sheafifyAdj X) (tensorPresheaf (unit X) M) M a).symm
  have hfac := extendPresheaf_fac a
  rw [h]
  exact congr($(hfac).app (op U) (r ⊗ₜ[Γ(X, U)] s))

private lemma pullbackTensorHom_unit (f : X ⟶ Y) :
    IsIso (pullbackTensorHom f (unit Y) (unit Y)) := by
  let E := tensorIso (pullbackUnitIso f) (pullbackUnitIso f) ≪≫ tensorUnitLeft (unit X)
  have h : pullbackTensorHom f (unit Y) (unit Y) ≫ E.hom =
      (Scheme.Modules.pullback f).map (tensorUnitLeft (unit Y)).hom ≫ (pullbackUnitIso f).hom := by
    apply pullbackTensor_hom_ext f
    intro U r s
    change (tensorUnitLeft (unit X)).hom.app (f ⁻¹ᵁ U)
      ((tensorMap (pullbackUnitIso f).hom (pullbackUnitIso f).hom).app (f ⁻¹ᵁ U)
        ((pullbackTensorHom f (unit Y) (unit Y)).app (f ⁻¹ᵁ U)
          (pullbackSection f (tensorSection (unit Y) (unit Y) U r s)))) =
      (pullbackUnitIso f).hom.app (f ⁻¹ᵁ U)
        (((Scheme.Modules.pullback f).map (tensorUnitLeft (unit Y)).hom).app (f ⁻¹ᵁ U)
          (pullbackSection f (tensorSection (unit Y) (unit Y) U r s)))
    rw [pullbackTensorHom_section, tensorMap_section, pullbackSection_map, tensorUnitLeft_section,
      tensorUnitLeft_section, pullbackUnitIso_section, pullbackUnitIso_section, pullbackUnitIso_section]
    exact ((f.app U).hom.map_mul r s).symm
  rw [← isIso_comp_right_iff _ E.hom, h]
  infer_instance

private lemma pullbackTensorHom_of_frames (f : X ⟶ Y) {M N : Y.Modules}
    (e : M ≅ unit Y) (d : N ≅ unit Y) : IsIso (pullbackTensorHom f M N) := by
  let E := tensorIso ((Scheme.Modules.pullback f).mapIso e) ((Scheme.Modules.pullback f).mapIso d)
  have he := pullbackTensorHom_naturality f e.hom d.hom
  have h := pullbackTensorHom_unit f
  change (Scheme.Modules.pullback f).map (tensorIso e d).hom ≫ pullbackTensorHom f _ _ =
    pullbackTensorHom f M N ≫ E.hom at he
  rw [← isIso_comp_right_iff _ E.hom, ← he]
  infer_instance

private lemma tensorRestrictIso_inv_section (f : X ⟶ Y) [IsOpenImmersion f]
    (M N : Y.Modules) (U : X.Opens) (a : Section M (f ''ᵁ U)) (b : Section N (f ''ᵁ U)) :
    (tensorRestrictIso f M N).inv.app U (tensorSection (M.restrict f) (N.restrict f) U a b) =
      tensorSection M N (f ''ᵁ U) a b := by
  let P := tensorPresheaf M N
  let Q := tensorPresheaf (M.restrict f) (N.restrict f)
  let c : Q ⟶ (restrictPresheaf f).obj P := (restrictPresheafTensorIso f M.val N.val).hom
  let d : (restrictPresheaf f).obj P ⟶ ((associated P).restrict f).val :=
    (restrictPresheaf f).map (sheafifyUnit P)
  have h : (tensorRestrictIso f M N).inv =
      (sheafify X).map c ≫ extendPresheaf d := rfl
  have he : sheafifyUnit Q ≫ (tensorRestrictIso f M N).inv.val = c ≫ d := by
    rw [h]
    change sheafifyUnit Q ≫ ((sheafify X).map c).val ≫ (extendPresheaf d).val = _
    rw [← Category.assoc]
    have hn : sheafifyUnit Q ≫ ((sheafify X).map c).val =
        c ≫ sheafifyUnit ((restrictPresheaf f).obj P) := ((sheafifyAdj X).unit.naturality c).symm
    rw [hn, Category.assoc, extendPresheaf_fac]
  exact congr($(he).app (op U) (a ⊗ₜ[Γ(X, U)] b))

private lemma tensorRestrictIso_section (f : X ⟶ Y) [IsOpenImmersion f]
    (M N : Y.Modules) (U : X.Opens) (a : Section M (f ''ᵁ U)) (b : Section N (f ''ᵁ U)) :
    (tensorRestrictIso f M N).hom.app U (tensorSection M N (f ''ᵁ U) a b) =
      tensorSection (M.restrict f) (N.restrict f) U a b := by
  rw [← tensorRestrictIso_inv_section f M N U a b]
  exact congr($((tensorRestrictIso f M N).inv_hom_id).app U
    (tensorSection (M.restrict f) (N.restrict f) U a b))

private lemma restrictPullbackSection (f : X ⟶ Y) [IsOpenImmersion f] (M : Y.Modules)
    (U : Y.Opens) (s : Section M U) :
    ((Scheme.Modules.restrictFunctorIsoPullback f).inv.app M).app (f ⁻¹ᵁ U)
      (pullbackSection f s) = restrictSection (homOfLE (f.image_preimage_le U)) s := by
  let A := Scheme.Modules.restrictAdjunction f
  let B := Scheme.Modules.pullbackPushforwardAdjunction f
  have h := Adjunction.unit_leftAdjointUniq_hom_app A B M
  have h' : A.unit.app M = B.unit.app M ≫ (Scheme.Modules.pushforward f).map
      ((Scheme.Modules.restrictFunctorIsoPullback f).inv.app M) := by
    rw [← h, Category.assoc, ← CategoryTheory.Functor.map_comp]
    simp [Scheme.Modules.restrictFunctorIsoPullback]
  exact (congr($(h').app U s)).symm

private lemma restrictPullbackSection_hom (f : X ⟶ Y) [IsOpenImmersion f] (M : Y.Modules)
    (U : Y.Opens) (s : Section M U) :
    ((Scheme.Modules.restrictFunctorIsoPullback f).hom.app M).app (f ⁻¹ᵁ U)
      (show Section (M.restrict f) (f ⁻¹ᵁ U) from
        restrictSection (M := M) (homOfLE (f.image_preimage_le U)) s) = pullbackSection f s := by
  rw [← restrictPullbackSection f M U s]
  exact congr($((Scheme.Modules.restrictFunctorIsoPullback f).inv_hom_id_app M).app (f ⁻¹ᵁ U)
    (pullbackSection f s))

private lemma pullbackTensorHom_of_openImmersion (f : X ⟶ Y) [IsOpenImmersion f]
    (M N : Y.Modules) : IsIso (pullbackTensorHom f M N) := by
  let E := Scheme.Modules.restrictFunctorIsoPullback f
  let I := E.symm.app (tensor M N) ≪≫ tensorRestrictIso f M N ≪≫
    tensorIso (E.app M) (E.app N)
  have h : pullbackTensorHom f M N = I.hom := by
    apply pullbackTensor_hom_ext f
    intro U s t
    have h0 := pullbackTensorHom_section f M N U s t
    rw [h0]
    change _ = (tensorMap (E.hom.app M) (E.hom.app N)).app (f ⁻¹ᵁ U)
      ((tensorRestrictIso f M N).hom.app (f ⁻¹ᵁ U)
        ((E.inv.app (tensor M N)).app (f ⁻¹ᵁ U) (pullbackSection f (tensorSection M N U s t))))
    rw [restrictPullbackSection, restrictSection_tensorSection, tensorRestrictIso_section,
      tensorMap_section, restrictPullbackSection_hom, restrictPullbackSection_hom]
  rw [h]
  infer_instance

private lemma isIso_app_of_restrictIso {M N : X.Modules} (a : M ⟶ N) {U V : X.Opens}
    (h : V ≤ U) (ha : IsIso ((Scheme.Modules.restrictFunctor U.ι).map a)) : IsIso (a.app V) := by
  let W := U.ι ⁻¹ᵁ V
  have he : U.ι ''ᵁ W = V := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf]
    simp [inf_eq_right.mpr h]
  have hi := (Scheme.Modules.Hom.isIso_iff_isIso_app).mp ha W
  have h' : IsIso (a.app (U.ι ''ᵁ W)) := hi
  exact he ▸ h'

/-- On line bundles the pullback tensor comparison is an isomorphism. -/
theorem isIso_pullbackTensorHom (f : X ⟶ Y) {M N : Y.Modules}
    (hM : IsLineBundle M) (hN : IsLineBundle N) :
    IsIso (pullbackTensorHom f M N) := by
  apply isIso_of_locally_app
  intro x
  obtain ⟨U, hx, ⟨e⟩, ⟨d⟩⟩ := commonFrame hM hN (f x)
  let W := f ⁻¹ᵁ U
  let i := W.ι
  let j := U.ι
  let g := f ∣_ U
  have hi := pullbackTensorHom_of_openImmersion i ((Scheme.Modules.pullback f).obj M)
    ((Scheme.Modules.pullback f).obj N)
  have hj := pullbackTensorHom_of_openImmersion j M N
  have hg := pullbackTensorHom_of_frames g
    ((Scheme.Modules.restrictFunctorIsoPullback j).symm.app M ≪≫ e)
    ((Scheme.Modules.restrictFunctorIsoPullback j).symm.app N ≪≫ d)
  have h₀ : IsIso (pullbackTensorHom (g ≫ j) M N) := by
    rw [pullbackTensorHom_comp g j]
    have ht : IsIso (tensorMap ((Scheme.Modules.pullbackComp g j).hom.app M)
        ((Scheme.Modules.pullbackComp g j).hom.app N)) :=
      (tensorIso ((Scheme.Modules.pullbackComp g j).app M) ((Scheme.Modules.pullbackComp g j).app N)).isIso_hom
    infer_instance
  have h₁ : IsIso (pullbackTensorHom (i ≫ f) M N) := (morphismRestrict_ι f U) ▸ h₀
  rw [pullbackTensorHom_comp i f] at h₁
  have ht : IsIso (tensorMap ((Scheme.Modules.pullbackComp i f).hom.app M)
      ((Scheme.Modules.pullbackComp i f).hom.app N)) :=
    (tensorIso ((Scheme.Modules.pullbackComp i f).app M) ((Scheme.Modules.pullbackComp i f).app N)).isIso_hom
  have h₂ : IsIso ((Scheme.Modules.pullback i).map (pullbackTensorHom f M N)) := by
    rwa [isIso_comp_left_iff, ← Category.assoc, isIso_comp_right_iff, isIso_comp_right_iff] at h₁
  have h₃ : IsIso ((Scheme.Modules.restrictFunctor i).map (pullbackTensorHom f M N)) := by
    let α := (Scheme.Modules.restrictFunctorIsoPullback i).hom
    rw [← isIso_comp_right_iff _ (α.app _), α.naturality]
    infer_instance
  exact ⟨W, hx, fun V hV ↦ isIso_app_of_restrictIso _ hV h₃⟩

theorem linePullbackTensor : LineBundleSpecs.LinePullbackTensor := by
  intro X Y f M N hM hN
  exact ⟨@asIso _ _ _ _ (pullbackTensorHom f M N) (isIso_pullbackTensorHom f hM hN)⟩

/-- The induced homomorphism between Picard groups. -/
def pullbackPic (f : X ⟶ Y) : Pic Y →* Pic X where
  toFun := pullbackPicClass f
  map_one' := Quotient.sound ⟨pullbackUnitIso f⟩
  map_mul' a b := by
    refine Quotient.inductionOn₂ a b fun L M ↦ ?_
    obtain ⟨e⟩ := linePullbackTensor f L.val M.val L.property M.property
    exact Quotient.sound ⟨e⟩

theorem picFunctorial : LineBundleSpecs.PicFunctorial := by
  refine ⟨picCommGroup, fun _ _ _ _ ↦ rfl, ⟨fun f ↦ pullbackPic f, ?_, ?_, ?_⟩⟩
  · intros
    rfl
  · exact pullbackPicClass_id
  · exact pullbackPicClass_comp

private lemma unitHom_ext_top {M : X.Modules} {a b : unit X ⟶ M}
    (h : a.app ⊤ (1 : Γ(X, ⊤)) = b.app ⊤ (1 : Γ(X, ⊤))) : a = b :=
  ((SheafOfModules.unitHomEquiv (show SheafOfModules X.ringCatSheaf from M)).trans
    (globalSectionEquiv M)).injective h

private lemma sectionMap_top {M : X.Modules} {U : X.Opens} (s : Section M U) :
    (sectionMap s).app ⊤ (1 : Γ(U.toScheme, ⊤)) = LineBundleSpecs.sectionOnOpen s := by
  change (1 : Γ(U.toScheme, ⊤)) • (M.restrict U.ι).presheaf.map (𝟙 (op ⊤))
    (LineBundleSpecs.sectionOnOpen s) = _
  simp

private lemma sectionOnOpen_tensor {M N : X.Modules} {U : X.Opens}
    (s : Section M U) (t : Section N U) :
    (tensorRestrictIso U.ι M N).inv.app ⊤
        (tensorSection (M.restrict U.ι) (N.restrict U.ι) ⊤
          (LineBundleSpecs.sectionOnOpen s) (LineBundleSpecs.sectionOnOpen t)) =
      LineBundleSpecs.sectionOnOpen (tensorSection M N U s t) := by
  let i : U.ι ''ᵁ (⊤ : U.toScheme.Opens) ⟶ U := homOfLE (by simp)
  change _ = restrictSection i (tensorSection M N U s t)
  rw [restrictSection_tensorSection]
  exact tensorRestrictIso_inv_section U.ι M N ⊤ (restrictSection i s) (restrictSection i t)

private lemma tensor_frame {M N : X.Modules} {U : X.Opens} {s : Section M U} {t : Section N U}
    (hs : IsIso (sectionMap s)) (ht : IsIso (sectionMap t)) :
    IsIso (sectionMap (tensorSection M N U s t)) := by
  let A := @asIso _ _ _ _ (sectionMap s) hs
  let B := @asIso _ _ _ _ (sectionMap t) ht
  let C := tensorUnitLeft (unit U.toScheme)
  let E := C.symm ≪≫ tensorIso A B ≪≫ (tensorRestrictIso U.ι M N).symm
  have h1 : C.inv.app ⊤ (1 : Γ(U.toScheme, ⊤)) =
      tensorSection (unit U.toScheme) (unit U.toScheme) ⊤
        (1 : Γ(U.toScheme, ⊤)) (1 : Γ(U.toScheme, ⊤)) := by
    have this : C.hom.app ⊤
        (tensorSection (unit U.toScheme) (unit U.toScheme) ⊤
          (1 : Γ(U.toScheme, ⊤)) (1 : Γ(U.toScheme, ⊤))) = (1 : Γ(U.toScheme, ⊤)) :=
      (tensorUnitLeft_section (unit U.toScheme) ⊤ (1 : Γ(U.toScheme, ⊤)) (1 : Γ(U.toScheme, ⊤))).trans (one_smul _ _)
    let v := tensorSection (unit U.toScheme) (unit U.toScheme) ⊤
      (1 : Γ(U.toScheme, ⊤)) (1 : Γ(U.toScheme, ⊤))
    exact (congrArg (fun z : Γ(U.toScheme, ⊤) ↦ C.inv.app ⊤ z) this.symm).trans
      (congr($(C.hom_inv_id).app ⊤ v))
  have h : (sectionMap (tensorSection M N U s t)) = E.hom := by
    apply unitHom_ext_top
    rw [sectionMap_top]
    change _ = (tensorRestrictIso U.ι M N).inv.app ⊤
      ((tensorMap (sectionMap s) (sectionMap t)).app ⊤ (C.inv.app ⊤ (1 : Γ(U.toScheme, ⊤))))
    rw [h1, tensorMap_section, sectionMap_top, sectionMap_top]
    exact (sectionOnOpen_tensor s t).symm
  rw [h]
  infer_instance

private lemma nonvanishing_criterion {M : X.Modules} (hM : IsLineBundle M) {U V W : X.Opens}
    (s : Section M U) (t : Section M V) (ht : IsIso (sectionMap t))
    (hU : W ≤ U) (hV : W ≤ V) (a : Γ(X, W))
    (ha : restrictSection (homOfLE hU) s = a • restrictSection (homOfLE hV) t)
    (x : X) (hx : x ∈ W) : x ∈ nonvanishing s ↔ x ∈ X.basicOpen a := by
  rw [nonvanishingGerm X M hM U s x (hU hx), X.mem_basicOpen a x hx]
  let E := frameStalkEquiv t ht x (hV hx)
  have h : LineBundleSpecs.germ x (hU hx) s = E (X.presheaf.germ W x hx a) := by
    rw [← germ_restrict s (homOfLE hU) x hx, ha, germ_smul, germ_restrict]
    rfl
  change (Submodule.span (LineBundleSpecs.StalkRing x) {LineBundleSpecs.germ x (hU hx) s} = ⊤) ↔ _
  rw [h, span_of_frame E (X.presheaf.germ W x hx a)]

@[simp]
theorem restrictSection_self {M : X.Modules} {U : X.Opens} (s : Section M U) :
    restrictSection (homOfLE (le_refl U)) s = s := by
  have h : homOfLE (le_refl U) = 𝟙 U := Subsingleton.elim _ _
  simp [LineBundleSpecs.restrictSection]

private lemma tensorSection_smul {M N : X.Modules} (U : X.Opens)
    (a b : Γ(X, U)) (s : Section M U) (t : Section N U) :
    tensorSection M N U (a • s) (b • t) =
      (a * b) • tensorSection M N U s t := by
  change (tensorToSheaf M N).app (op U) ((a • s) ⊗ₜ[Γ(X, U)] (b • t)) =
    (a * b) • (show Section (tensor M N) U from
      (tensorToSheaf M N).app (op U) (s ⊗ₜ[Γ(X, U)] t))
  rw [← TensorProduct.smul_tmul' (R := Γ(X, U)), TensorProduct.tmul_smul, smul_smul]
  exact ((tensorToSheaf M N).app (op U)).hom.map_smul (a * b) _

/-- Nonvanishing of a pure tensor of sections of two line bundles. -/
theorem nonvanishing_tensor {M N : X.Modules} (hM : IsLineBundle M) (hN : IsLineBundle N)
    {U : X.Opens} (s : Section M U) (t : Section N U) :
    nonvanishing (tensorSection M N U s t) = nonvanishing s ⊓ nonvanishing t := by
  apply SetLike.ext
  intro x
  by_cases hx : x ∈ U
  · obtain ⟨V, hxV, ⟨e⟩, ⟨d⟩⟩ := commonFrame hM hN x
    let W := U ⊓ V
    let a₀ := (sectionEquiv M W).symm (restrictFrame inf_le_right e).inv
    let b₀ := (sectionEquiv N W).symm (restrictFrame inf_le_right d).inv
    have ha₀ : IsIso (sectionMap a₀) := by
      change IsIso ((sectionEquiv M W) a₀)
      rw [Equiv.apply_symm_apply]
      infer_instance
    have hb₀ : IsIso (sectionMap b₀) := by
      change IsIso ((sectionEquiv N W) b₀)
      rw [Equiv.apply_symm_apply]
      infer_instance
    obtain ⟨a, ha⟩ := ((isIso_sectionMap_iff a₀).mp ha₀ W le_rfl).2
      (restrictSection (homOfLE inf_le_left) s)
    obtain ⟨b, hb⟩ := ((isIso_sectionMap_iff b₀).mp hb₀ W le_rfl).2
      (restrictSection (homOfLE inf_le_left) t)
    have hW : x ∈ W := ⟨hx, hxV⟩
    have eA : restrictSection (homOfLE inf_le_left) s = a • a₀ := by
      simpa only [restrictSection_self] using ha.symm
    have eB : restrictSection (homOfLE inf_le_left) t = b • b₀ := by
      simpa only [restrictSection_self] using hb.symm
    have eAB : restrictSection (homOfLE inf_le_left) (tensorSection M N U s t) =
        (a * b) • tensorSection M N W a₀ b₀ := by
      rw [restrictSection_tensorSection, eA, eB, tensorSection_smul]
    change x ∈ nonvanishing (tensorSection M N U s t) ↔
      x ∈ nonvanishing s ∧ x ∈ nonvanishing t
    rw [nonvanishing_criterion hM s a₀ ha₀ inf_le_left le_rfl a (by simpa only [restrictSection_self] using eA) x hW,
      nonvanishing_criterion hN t b₀ hb₀ inf_le_left le_rfl b (by simpa only [restrictSection_self] using eB) x hW,
      nonvanishing_criterion (tensorIsLineBundle X _ _ hM hN) _ _
        (tensor_frame ha₀ hb₀) inf_le_left le_rfl (a * b)
          (by simpa only [restrictSection_self] using eAB) x hW]
    rw [X.basicOpen_mul]
    rfl
  · exact ⟨fun h ↦ False.elim (hx (nonvanishingLe X _ U _ h)),
      fun h ↦ False.elim (hx (nonvanishingLe X _ U _ h.1))⟩

private lemma germ_map {M N : X.Modules} (f : M ⟶ N) {U : X.Opens} (s : Section M U)
    (x : X) (hx : x ∈ U) :
    LineBundleSpecs.germ x hx (f.app U s) =
      (TopCat.Presheaf.stalkFunctor Ab.{u} x).map f.mapPresheaf (LineBundleSpecs.germ x hx s) := by
  exact (TopCat.Presheaf.stalkFunctor_map_germ_apply U x hx f.mapPresheaf s).symm

private def stalkMap {M N : X.Modules} (f : M ⟶ N) (x : X) :
    LineBundleSpecs.ModuleStalk M x →ₗ[LineBundleSpecs.StalkRing x] LineBundleSpecs.ModuleStalk N x where
  toFun := (TopCat.Presheaf.stalkFunctor Ab.{u} x).map f.mapPresheaf
  map_add' := map_add (ConcreteCategory.hom (C := Ab.{u}) ((TopCat.Presheaf.stalkFunctor Ab.{u} x).map f.mapPresheaf))
  map_smul' r m := by
    obtain ⟨U, hx, a, ha⟩ := X.presheaf.exists_germ_eq r
    obtain ⟨V, hVU, hxV, b, hb⟩ := M.presheaf.exists_le_germ_eq m hx
    let c : Γ(X, V) := X.presheaf.map (homOfLE hVU).op a
    have hc : X.presheaf.germ V x hxV c = r := (TopCat.Presheaf.germ_res_apply _ _ _ _ _).trans ha
    rw [← hc, ← hb]
    change (TopCat.Presheaf.stalkFunctor Ab.{u} x).map f.mapPresheaf
        ((show LineBundleSpecs.StalkRing x from X.presheaf.germ V x hxV c) • LineBundleSpecs.germ x hxV b) =
      (show LineBundleSpecs.StalkRing x from X.presheaf.germ V x hxV c) •
        (show LineBundleSpecs.ModuleStalk N x from
          (TopCat.Presheaf.stalkFunctor Ab.{u} x).map f.mapPresheaf (LineBundleSpecs.germ x hxV b))
    rw [← germ_smul, ← germ_map, ← germ_map, Scheme.Modules.Hom.app_smul, germ_smul]

private lemma nonvanishing_iso {M N : X.Modules} (hM : IsLineBundle M) (hN : IsLineBundle N)
    (e : M ≅ N) {U : X.Opens} (s : Section M U) :
    nonvanishing (e.hom.app U s) = nonvanishing s := by
  apply SetLike.ext
  intro x
  by_cases hx : x ∈ U
  · rw [nonvanishingGerm X N hN U _ x hx, nonvanishingGerm X M hM U s x hx]
    change (Submodule.span (LineBundleSpecs.StalkRing x) {LineBundleSpecs.germ x hx (e.hom.app U s)} = ⊤) ↔
      (Submodule.span (LineBundleSpecs.StalkRing x) {LineBundleSpecs.germ x hx s} = ⊤)
    let E := LinearEquiv.ofBijective (stalkMap e.hom x)
      (ConcreteCategory.bijective_of_isIso ((Scheme.Modules.toPresheaf X ⋙
        TopCat.Presheaf.stalkFunctor Ab.{u} x).map e.hom))
    have h := germ_map e.hom s x hx
    rw [h, span_singleton_top_iff_surjective, span_singleton_top_iff_surjective]
    constructor
    · intro h y
      obtain ⟨r, hr⟩ := h (E y)
      exact ⟨r, E.injective ((E.map_smul r _).trans hr)⟩
    · intro h y
      obtain ⟨r, hr⟩ := h (E.symm y)
      exact ⟨r, (E.map_smul r _).symm.trans ((congrArg E hr).trans (E.apply_symm_apply y))⟩
  · exact ⟨fun h ↦ False.elim (hx (nonvanishingLe X _ U _ h)),
      fun h ↦ False.elim (hx (nonvanishingLe X _ U _ h))⟩

/-- Concatenate nonnegative tensor powers. -/
def tensorPowerAddIso (M : X.Modules) (a : ℕ) (b : ℕ) :
    tensor (tensorPower M a) (tensorPower M b) ≅ tensorPower M (a + b) :=
  match b with
  | 0 => tensorUnitRight _
  | n + 1 => (tensorAssociator (tensorPower M a) (tensorPower M n) M).symm ≪≫
      tensorIso (tensorPowerAddIso M a n) (Iso.refl M)

private def positiveSectionPower {M : X.Modules} (n : ℕ) (s : Section (tensorPower M n) ⊤) :
    (b : ℕ) → Section (tensorPower M ((b + 1) * n)) ⊤
  | 0 => (eqToHom (congrArg (tensorPower M) (Nat.one_mul n).symm)).app ⊤ s
  | b + 1 =>
    let e := tensorPowerAddIso M ((b + 1) * n) n ≪≫ eqToIso (congrArg (tensorPower M)
      (Nat.succ_mul (b + 1) n).symm)
    e.hom.app ⊤ (tensorSection _ _ ⊤ (positiveSectionPower n s b) s)

private lemma positiveSectionPower_nonvanishing {M : X.Modules} (hM : IsLineBundle M)
    (n : ℕ) (s : Section (tensorPower M n) ⊤) (b : ℕ) :
    nonvanishing (positiveSectionPower n s b) = nonvanishing s := by
  have hp (a : ℕ) : IsLineBundle (tensorPower M a) := powerIsLineBundle X M hM (Int.ofNat a)
  induction b with
  | zero =>
    exact nonvanishing_iso (hp n) (hp (1 * n)) (eqToIso (congrArg (tensorPower M) (Nat.one_mul n).symm)) s
  | succ b ih =>
    let e := tensorPowerAddIso M ((b + 1) * n) n ≪≫ eqToIso (congrArg (tensorPower M)
      (Nat.succ_mul (b + 1) n).symm)
    change nonvanishing (e.hom.app ⊤ (tensorSection _ _ ⊤ (positiveSectionPower n s b) s)) = _
    rw [nonvanishing_iso (tensorIsLineBundle X _ _ (hp _) (hp n)) (hp _) e,
      nonvanishing_tensor (hp _) (hp n), ih, inf_idem]

theorem ampleOpenIntersections : LineBundleSpecs.AmpleOpenIntersections := by
  intro X L U V hU hV
  obtain ⟨hU, a, ha, s, hs⟩ := hU
  obtain ⟨_, b, hb, t, ht⟩ := hV
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ha)
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hb)
  let S := positiveSectionPower (a + 1) s b
  let T' := positiveSectionPower (b + 1) t a
  let E : tensorPower L.val ((a + 1) * (b + 1)) ≅ tensorPower L.val ((b + 1) * (a + 1)) :=
    eqToIso (congrArg (tensorPower L.val) (Nat.mul_comm _ _))
  let T : Section (tensorPower L.val ((b + 1) * (a + 1))) ⊤ := E.hom.app ⊤ T'
  have hp (n : ℕ) : IsLineBundle (tensorPower L.val n) :=
    powerIsLineBundle X L.val L.property (Int.ofNat n)
  have eS : nonvanishing S = U := (positiveSectionPower_nonvanishing L.property _ _ _).trans hs
  have eT : nonvanishing T = V :=
    (nonvanishing_iso (hp _) (hp _) E T').trans ((positiveSectionPower_nonvanishing L.property _ _ _).trans ht)
  let frame := restrictSection (homOfLE (le_top : U ≤ ⊤)) S
  have hframe : IsIso (sectionMap frame) := by
    have h := nonvanishingTrivializes X _ ⊤ S le_top
    revert frame
    rw [← eS]
    exact h
  obtain ⟨r, hr⟩ := ((isIso_sectionMap_iff frame).mp hframe U le_rfl).2
    (restrictSection (homOfLE (le_top : U ≤ ⊤)) T)
  have heq : U ⊓ V = X.basicOpen r := by
    apply SetLike.ext
    intro x
    change x ∈ U ∧ x ∈ V ↔ x ∈ X.basicOpen r
    by_cases hx : x ∈ U
    · rw [and_iff_right hx, ← eT]
      exact nonvanishing_criterion (hp _) T frame hframe le_top le_rfl r hr.symm x hx
    · exact ⟨fun h ↦ (hx h.1).elim, fun h ↦ (hx (X.basicOpen_le r h)).elim⟩
  rw [heq]
  exact hU.basicOpen r

theorem ampleOpenCoverQuasiSeparated : LineBundleSpecs.AmpleOpenCoverQuasiSeparated := by
  intro X L h
  let A := {U : X.Opens // U ∈ LineBundleSpecs.ampleOpens L.val}
  let opens : A → X.Opens := Subtype.val
  have hcover : IsOpenCover opens := by
    change (⨆ i, opens i) = ⊤
    apply top_unique
    intro x _
    obtain ⟨U, hU, hx⟩ := h x
    exact Opens.mem_iSup.mpr ⟨⟨U, hU⟩, hx⟩
  apply X.quasiSeparatedSpace_of_isOpenCover opens hcover (fun U ↦ U.property.1)
  intro U V
  exact (ampleOpenIntersections X L U.val V.val U.property V.property).isCompact

private abbrev unitSectionMap (M : X.Modules) (s : Section M ⊤) : unit X ⟶ M :=
  (SheafOfModules.unitHomEquiv (show SheafOfModules X.ringCatSheaf from M)).symm
    (LineBundleSpecs.globalSectionFamily M s)

private lemma freeInclusion_eval (M : X.Modules) {ι : Type u} (s : ι → Section M ⊤) (i : ι) :
    (show unit X ⟶ (SheafOfModules.free (R := X.ringCatSheaf) ι : X.Modules) from
      SheafOfModules.ιFree i) ≫ sectionEvaluation M s = unitSectionMap M (s i) := by
  let M' : SheafOfModules X.ringCatSheaf := M
  let a : ι → M'.sections := fun j ↦ LineBundleSpecs.globalSectionFamily M (s j)
  let E := M'.freeHomEquiv (I := ι)
  exact (SheafOfModules.unitHomEquiv_symm_freeHomEquiv_apply (E.symm a) i).symm.trans
    (congrArg (fun h : ι → M'.sections ↦ M'.unitHomEquiv.symm (h i)) (E.apply_symm_apply a))

private lemma unitSectionMap_app (M : X.Modules) (s : Section M ⊤) (U : X.Opens) (r : Γ(X, U)) :
    (unitSectionMap M s).app U r = r • restrictSection (homOfLE le_top) s :=
  rfl

private lemma germInFiber_restrict {M : X.Modules} {U V : X.Opens} (s : Section M U)
    (i : V ⟶ U) (x : X) (hx : x ∈ V) :
    LineBundleSpecs.germInFiber x hx (restrictSection i s) =
      LineBundleSpecs.germInFiber x (leOfHom i hx) s :=
  congrArg Submodule.Quotient.mk (germ_restrict s i x hx)

private def sectionsVanishingAt (M : X.Modules) (x : X) :
    (show SheafOfModules X.ringCatSheaf from M).Submodule where
  obj U :=
    { carrier := {s | ∀ hx : x ∈ U.unop, LineBundleSpecs.germInFiber x hx s = 0}
      zero_mem' := fun hx ↦ by
        change (Submodule.mkQ _) (M.presheaf.germ U.unop x hx 0) = 0
        rw [map_zero (ConcreteCategory.hom (C := Ab.{u}) (M.presheaf.germ U.unop x hx)), map_zero]
      add_mem' := by
        intro s t hs ht hx
        change (Submodule.mkQ _) (M.presheaf.germ U.unop x hx (s + t)) = 0
        rw [map_add (ConcreteCategory.hom (C := Ab.{u}) (M.presheaf.germ U.unop x hx)), map_add]
        exact (congrArg₂ (· + ·) (hs hx) (ht hx)).trans (zero_add 0)
      smul_mem' := by
        intro r s hs hx
        change (Submodule.mkQ _) (LineBundleSpecs.germ x hx ((show Γ(X, U.unop) from r) • s)) = 0
        rw [germ_smul, map_smul]
        exact (congrArg (fun y : LineBundleSpecs.residueFiber M x ↦
          (show LineBundleSpecs.StalkRing x from X.presheaf.germ U.unop x hx r) • y) (hs hx)).trans
            (smul_zero _) }
  map i := fun s hs hx ↦
    (germInFiber_restrict s i.unop x hx).trans (hs (leOfHom i.unop hx))
  isSheaf {U} s hs := by
    intro hx
    obtain ⟨V, i, hi, hxV⟩ := hs x hx
    have hV : LineBundleSpecs.germInFiber x hxV (restrictSection i s) = 0 := hi hxV
    exact (germInFiber_restrict s i x hxV).symm.trans hV

theorem generationCover : LineBundleSpecs.GenerationCover := by
  classical
  intro X L ι s
  constructor
  · intro h
    apply top_unique
    intro x _
    by_contra hx
    have hz (i : ι) : LineBundleSpecs.germInFiber x (show x ∈ (⊤ : X.Opens) from trivial) (s i) = 0 := by
      apply not_not.mp
      intro h
      apply hx
      exact Opens.mem_iSup.mpr ⟨i, (nonvanishingFiber X L.val L.property ⊤ (s i) x trivial).2 h⟩
    let N := sectionsVanishingAt L.val x
    let inc : (show X.Modules from N.toSheafOfModules) ⟶ L.val := N.ι
    let lifts : ι → Section (show X.Modules from N.toSheafOfModules) ⊤ :=
      fun i ↦ ⟨s i, fun _ ↦ hz i⟩
    have heq : sectionEvaluation L.val s = sectionEvaluation N.toSheafOfModules lifts ≫ inc := by
      apply Cofan.IsColimit.hom_ext (SheafOfModules.isColimitFreeCofan (R := X.ringCatSheaf) ι)
      intro i
      let I : unit X ⟶ (SheafOfModules.free (R := X.ringCatSheaf) ι : X.Modules) :=
        SheafOfModules.ιFree i
      change I ≫ sectionEvaluation L.val s = I ≫ sectionEvaluation N.toSheafOfModules lifts ≫ inc
      rw [← Category.assoc, freeInclusion_eval L.val s i,
        freeInclusion_eval (show X.Modules from N.toSheafOfModules) lifts i]
      apply unitHom_ext_top
      rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
        unitSectionMap_app, unitSectionMap_app, restrictSection_self, restrictSection_self,
        one_smul, one_smul]
      rfl
    have hm : Mono inc := inferInstanceAs (Mono N.ι)
    have hepi : Epi inc := by
      change Epi (sectionEvaluation L.val s) at h
      rw [heq] at h
      exact epi_of_epi (sectionEvaluation N.toSheafOfModules lifts) _
    have hiso := isIso_of_mono_of_epi inc
    obtain ⟨U, hxU, ⟨d⟩⟩ := L.property x
    let t := (sectionEquiv L.val U).symm d.inv
    have ht : IsIso (sectionMap t) := by
      change IsIso ((sectionEquiv L.val U) t)
      rw [Equiv.apply_symm_apply]
      infer_instance
    have hgen : LineBundleSpecs.GermGenerates x hxU t :=
      (span_singleton_top_iff_surjective _).2 (frameStalkEquiv t ht x hxU).surjective
    have hnv := (nonvanishingGerm X L.val L.property U t x hxU).2 hgen
    have hnz := (nonvanishingFiber X L.val L.property U t x hxU).1 hnv
    obtain ⟨v, hv⟩ := (ConcreteCategory.bijective_of_isIso (inc.app U)).2 t
    exact hnz (hv ▸ (v.property hxU))
  · intro h
    constructor
    intro B p q hpq
    have he (i : ι) : unitSectionMap L.val (s i) ≫ p = unitSectionMap L.val (s i) ≫ q := by
      rw [← freeInclusion_eval, Category.assoc, hpq, ← Category.assoc]
    apply Scheme.Modules.hom_ext
    intro U
    apply AddCommGrpCat.ext
    intro b
    apply B.isSheaf.section_ext
    intro x hx
    have hx' : x ∈ ⨆ i, nonvanishing (s i) := h.symm ▸ (show x ∈ (⊤ : X.Opens) from trivial)
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx'
    let V := nonvanishing (s i)
    let W := U ⊓ V
    have hV : IsIso (sectionMap (restrictSection (M := L.val) (homOfLE (le_top : V ≤ ⊤)) (s i))) :=
      nonvanishingTrivializes X L.val ⊤ (s i) le_top
    obtain ⟨r, hr⟩ := ((isIso_sectionMap_iff _).mp hV W inf_le_right).2
      (restrictSection (homOfLE inf_le_left) b)
    refine ⟨W, inf_le_left, ⟨hx, hi⟩, ?_⟩
    have h1 := congr($(he i).app W r)
    have hh : (unitSectionMap L.val (s i)).app W r = restrictSection (homOfLE inf_le_left) b := by
      rw [unitSectionMap_app, ← hr, restrictSection_comp]
      congr 2
    rw [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
      ConcreteCategory.comp_apply, hh] at h1
    exact (congr($(p.mapPresheaf.naturality (homOfLE inf_le_left).op) b)).symm.trans
      (h1.trans (congr($(q.mapPresheaf.naturality (homOfLE inf_le_left).op) b)))

end

end SchemeFoundations.LineBundles
