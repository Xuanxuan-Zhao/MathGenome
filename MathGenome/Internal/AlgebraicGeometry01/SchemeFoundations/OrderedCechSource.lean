import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.OrderedCechSource
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AffineCoverCohomology
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.Algebra.Category.Grp.EnoughInjectives
import MathGenome.Internal.AdvancedHomologicalAlgebra.AdvancedHomologicalAlgebra.SheafUniverseTransport
import MathGenome.Internal.AdvancedHomologicalAlgebra.AdvancedHomologicalAlgebra.InjectiveCechExactness
import MathGenome.Internal.LinearAlgebraicGroups.LinearAlgebraicGroups.Cohomology.OrderedCechInjectiveRows
import Batteries.Tactic.OpenPrivate

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex
open LinearAlgebraicGroups.Specs.OrderedCechComparison
open Specs.SchemeFoundations.OrderedCechSource
open Specs.SchemeFoundations.AffineCoverCohomology (orderedCechValue)
open _root_.SchemeFoundations.LineBundleSpecs
open scoped AlgebraicGeometry

universe u

namespace SchemeFoundations.OrderedCechSource

open private homPresheafIso from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
open private sheafCech_d_apply from
  MathGenome.Internal.LinearAlgebraicGroups.LinearAlgebraicGroups.Cohomology.OrderedCechComparison

set_option linter.style.haveILetI false

variable {A : CommRingCat.{u}} {X : Scheme.{u}} {J : Type u} [LinearOrder J]

private abbrev Cech (p : X ⟶ Spec A) (U : J → X.Opens) (F : X.Modules) :=
  (orderedCechValue p U).obj F

set_option backward.isDefEq.respectTransparency false in
private def localHomLinearEquiv (E W : X.Modules) (V : X.Opens) :
    Γ(internalHom E W, V) ≃ₗ[Γ(X, V)] HomOn E W V :=
  ((PresheafOfModules.evaluation X.ringCatSheaf.obj (op V)).mapIso
    (homPresheafIso E W).symm).toLinearEquiv

set_option backward.isDefEq.respectTransparency false in
private theorem localHomLinearEquiv_restrict (E W : X.Modules)
    {V V' : X.Opens} (i : V' ⟶ V) (x : Γ(internalHom E W, V)) :
    localHomLinearEquiv E W V' ((internalHom E W).val.map i.op x) =
      (localHomLinearEquiv E W V x).restrict i := by
  change (homPresheafIso E W).inv.app (op V') ((internalHom E W).val.map i.op x) =
    (homPresheaf E W).map i.op ((homPresheafIso E W).inv.app (op V) x)
  exact PresheafOfModules.naturality_apply (homPresheafIso E W).inv i.op x

private lemma localHom_ext {M N : X.Modules} {V : X.Opens}
    {g h : HomOn M N V} (eq : ∀ W s, g.val.apply W s = h.val.apply W s) :
    g = h :=
  Subtype.ext (NatTrans.ext (funext fun W ↦ AddCommGrpCat.ext (eq W.unop)))

section Representability

abbrev overModules (V : X.Opens) := SheafOfModules.overFunctor.{u} X.ringCatSheaf V

set_option backward.isDefEq.respectTransparency false in
/-- The local maps in the Hom presheaf are the morphisms on the over site. -/
def localHomEquiv (M N : X.Modules) (V : X.Opens) :
    ((overModules V).obj M ⟶ (overModules V).obj N) ≃+ HomOn M N V where
  toFun f :=
    ⟨(PresheafOfModules.toPresheaf _).map f.val, fun W r x ↦
      (f.val.app (op W)).hom.map_smul r x⟩
  invFun h :=
    { val :=
        { app := fun W ↦ ModuleCat.ofHom
            { toFun := fun x ↦ h.val.apply W.unop x
              map_add' := fun x y ↦ map_add (h.val.app W).hom x y
              map_smul' := fun r x ↦ h.map_smul W.unop r x }
          naturality := fun {W₁ W₂} i ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦ by
            change h.val.apply W₂.unop (M.presheaf.map (i.unop.left).op x) =
              N.presheaf.map (i.unop.left).op (h.val.apply W₁.unop x)
            exact congr($(h.val.naturality i) x)) } }
  left_inv f := by
    ext W x
    rfl
  right_inv h := localHom_ext fun _ _ ↦ rfl
  map_add' f g := localHom_ext fun _ _ ↦ rfl

set_option backward.isDefEq.respectTransparency false in
theorem localHomEquiv_postcompose {M N N' : X.Modules} (V : X.Opens)
    (f : (overModules V).obj M ⟶ (overModules V).obj N) (g : N ⟶ N') :
    localHomEquiv M N' V (f ≫ (overModules V).map g) =
      postcompose g (localHomEquiv M N V f) :=
  localHom_ext fun _ _ ↦ rfl

abbrev openExtension (V : X.Opens) : SheafOfModules.{u} (X.ringCatSheaf.over V) ⥤ X.Modules :=
  (overModules V).leftAdjoint

instance (V : X.Opens) : (overModules V).Additive where
  map_add := by
    intros
    ext W x
    rfl

instance (V : X.Opens) : ((overModules V).leftAdjoint).Additive :=
  (Adjunction.ofIsRightAdjoint (overModules V)).left_adjoint_additive

/-- The extension by zero of the restriction of the module represents local maps. -/
def extensionHomEquiv (M N : X.Modules) (V : X.Opens) :
    ((openExtension V).obj ((overModules V).obj M) ⟶ N) ≃+ HomOn M N V :=
  ((Adjunction.ofIsRightAdjoint (overModules V)).homAddEquiv _ _).trans (localHomEquiv M N V)

set_option backward.isDefEq.respectTransparency false in
theorem extensionHomEquiv_postcompose {M N N' : X.Modules} (V : X.Opens)
    (f : (openExtension V).obj ((overModules V).obj M) ⟶ N) (g : N ⟶ N') :
    extensionHomEquiv M N' V (f ≫ g) = postcompose g (extensionHomEquiv M N V f) := by
  let adj := Adjunction.ofIsRightAdjoint (overModules V)
  change localHomEquiv M N' V (adj.homEquiv _ _ (f ≫ g)) =
    postcompose g (localHomEquiv M N V (adj.homEquiv _ _ f))
  exact (congrArg (localHomEquiv M N' V) (adj.homEquiv_naturality_right f g)).trans
    (localHomEquiv_postcompose V _ g)

variable (U : J → X.Opens) (M : X.Modules)

/-- The term of the ordered chain of extensions by zero. -/
def coverChainTerm (n : ℕ) : X.Modules := ∐ extensionTerm U M n

set_option backward.isDefEq.respectTransparency false in
/-- Maps from a chain term are families of maps on the intersections. -/
def chainLocalize (n : ℕ) (N : X.Modules) :
    (coverChainTerm U M n ⟶ N) ≃+ (∀ t : Fin (n + 1) ↪o J, HomOn M N (tupleOpen U t)) where
  toFun f t := extensionHomEquiv M N (tupleOpen U t) (Sigma.ι (extensionTerm U M n) t ≫ f)
  invFun f := Sigma.desc (fun t ↦ (extensionHomEquiv M N (tupleOpen U t)).symm (f t))
  left_inv f := by
    apply Sigma.hom_ext
    intro t
    rw [Sigma.ι_comp_desc]
    exact (extensionHomEquiv M N (tupleOpen U t)).symm_apply_apply _
  right_inv f := by
    funext t
    let v := fun t ↦ (extensionHomEquiv M N (tupleOpen U t)).symm (f t)
    change extensionHomEquiv M N (tupleOpen U t)
      (Sigma.ι (extensionTerm U M n) t ≫ Sigma.desc v) = f t
    rw [Sigma.ι_comp_desc]
    exact AddEquiv.apply_symm_apply _ _
  map_add' f g := by
    funext t
    simp only [Preadditive.comp_add, map_add, Pi.add_apply]

set_option backward.isDefEq.respectTransparency false in
theorem chainLocalize_postcompose {N N' : X.Modules} (n : ℕ)
    (f : coverChainTerm U M n ⟶ N) (g : N ⟶ N') (t : Fin (n + 1) ↪o J) :
    chainLocalize U M n N' (f ≫ g) t = postcompose g (chainLocalize U M n N f t) := by
  change extensionHomEquiv M N' (tupleOpen U t) (Sigma.ι (extensionTerm U M n) t ≫ f ≫ g) = _
  rw [← Category.assoc, extensionHomEquiv_postcompose]
  rfl

/-- The face homomorphism is obtained by restricting the local structural map
from the face intersection to the full intersection. -/
def coverFace (n : ℕ) (i : Fin (n + 2)) :
    coverChainTerm U M (n + 1) ⟶ coverChainTerm U M n :=
  (chainLocalize U M (n + 1) (coverChainTerm U M n)).symm fun t ↦
    (chainLocalize U M n (coverChainTerm U M n) (𝟙 _) (i.succAboveOrderEmb.trans t)).restrict
      (homOfLE (tupleOpen_le U t i.succAboveOrderEmb))

/-- Alternating boundary of the ordered chain. -/
def coverBoundary (n : ℕ) : coverChainTerm U M (n + 1) ⟶ coverChainTerm U M n :=
  ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • coverFace U M n i

private theorem postcompose_restrict {M N N' : X.Modules} (f : N ⟶ N')
    {V W : X.Opens} (i : W ⟶ V) (g : HomOn M N V) :
    postcompose f (g.restrict i) = (postcompose f g).restrict i :=
  localHom_ext fun _ _ ↦ rfl

theorem chainLocalize_face {N : X.Modules} (n : ℕ) (i : Fin (n + 2))
    (f : coverChainTerm U M n ⟶ N) (t : Fin (n + 2) ↪o J) :
    chainLocalize U M (n + 1) N (coverFace U M n i ≫ f) t =
      (chainLocalize U M n N f (i.succAboveOrderEmb.trans t)).restrict
        (homOfLE (tupleOpen_le U t i.succAboveOrderEmb)) := by
  rw [chainLocalize_postcompose]
  simp only [coverFace, AddEquiv.apply_symm_apply, postcompose_restrict]
  rw [← chainLocalize_postcompose, Category.id_comp]

theorem chainLocalize_boundary {N : X.Modules} (n : ℕ)
    (f : coverChainTerm U M n ⟶ N) (t : Fin (n + 2) ↪o J) :
    chainLocalize U M (n + 1) N (coverBoundary U M n ≫ f) t =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        (chainLocalize U M n N f (i.succAboveOrderEmb.trans t)).restrict
          (homOfLE (tupleOpen_le U t i.succAboveOrderEmb)) := by
  simp only [coverBoundary, Preadditive.sum_comp, Preadditive.zsmul_comp,
    map_sum, map_zsmul, Finset.sum_apply, Pi.smul_apply, chainLocalize_face]

theorem cechDifferential_apply (p : X ⟶ Spec A) (F : X.Modules) (n : ℕ)
    (x : (Cech p U F).X n) (t : Fin (n + 2) ↪o J) :
    (Cech p U F).d n (n + 1) x t =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • F.presheaf.map
        (homOfLE (tupleOpen_le U t i.succAboveOrderEmb)).op (x (i.succAboveOrderEmb.trans t)) := by
  exact congrFun (sheafCech_d_apply (X := Over.mk p) U F n x) t

/-- Realize maps from the extension-by-zero terms as cochains of the common
internal Hom sheaf. -/
def representCochain (p : X ⟶ Spec A) (N : X.Modules) (n : ℕ) :
    (coverChainTerm U M n ⟶ N) ≃+ (Cech p U (internalHom M N)).X n :=
  (chainLocalize U M n N).trans
    (AddEquiv.piCongrRight fun t ↦ (localHomLinearEquiv M N (tupleOpen U t)).symm.toAddEquiv)

set_option backward.isDefEq.respectTransparency false in
theorem representCochain_boundary (p : X ⟶ Spec A) {N : X.Modules} (n : ℕ)
    (f : coverChainTerm U M n ⟶ N) :
    representCochain U M p N (n + 1) (coverBoundary U M n ≫ f) =
      (Cech p U (internalHom M N)).d n (n + 1) (representCochain U M p N n f) := by
  funext t
  apply (localHomLinearEquiv M N (tupleOpen U t)).injective
  rw [cechDifferential_apply, map_sum]
  change (localHomLinearEquiv M N (tupleOpen U t))
    ((localHomLinearEquiv M N (tupleOpen U t)).symm
      (chainLocalize U M (n + 1) N (coverBoundary U M n ≫ f) t)) = _
  rw [LinearEquiv.apply_symm_apply, chainLocalize_boundary]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul]
  let V := tupleOpen U (i.succAboveOrderEmb.trans t)
  let W := tupleOpen U t
  let j : W ⟶ V := homOfLE (tupleOpen_le U t i.succAboveOrderEmb)
  let g : HomOn M N V := chainLocalize U M n N f (i.succAboveOrderEmb.trans t)
  change (-1 : ℤ) ^ (i : ℕ) • g.restrict j =
    (-1 : ℤ) ^ (i : ℕ) • localHomLinearEquiv M N W
      ((internalHom M N).val.map j.op ((localHomLinearEquiv M N V).symm g))
  rw [localHomLinearEquiv_restrict, LinearEquiv.apply_symm_apply]

theorem coverBoundary_squared (p : X ⟶ Spec A) (n : ℕ) :
    coverBoundary U M (n + 1) ≫ coverBoundary U M n = 0 := by
  apply (representCochain U M p (coverChainTerm U M n) (n + 2)).injective
  rw [representCochain_boundary, map_zero, ← Category.comp_id (coverBoundary U M n),
    representCochain_boundary, ← ConcreteCategory.comp_apply, d_comp_d]
  rfl

/-- The non-augmented ordered Čech chain of a sheaf of modules. -/
def coverChain (p : X ⟶ Spec A) : ChainComplex X.Modules ℕ :=
  ChainComplex.of (coverChainTerm U M) (coverBoundary U M) (coverBoundary_squared U M p)

/-- The augmentation is induced by restriction of the identity. -/
def coverAugmentationComponent : coverChainTerm U M 0 ⟶ M :=
  (chainLocalize U M 0 M).symm (fun t ↦ restrictMap (𝟙 M) (tupleOpen U t))

private theorem restrictMap_restrict {M N : X.Modules} (f : M ⟶ N)
    {V W : X.Opens} (i : W ⟶ V) :
    (restrictMap f V).restrict i = restrictMap f W :=
  localHom_ext fun _ _ ↦ rfl

private theorem coverAugmentationComponent_closed :
    coverBoundary U M 0 ≫ coverAugmentationComponent U M = 0 := by
  apply (chainLocalize U M 1 M).injective
  funext t
  rw [chainLocalize_boundary, map_zero, Pi.zero_apply]
  simp only [coverAugmentationComponent, AddEquiv.apply_symm_apply, restrictMap_restrict]
  rw [Fin.sum_univ_two]
  simp

set_option backward.isDefEq.respectTransparency false in
/-- The chain augmentation in cohomological degree zero. -/
def coverAugmentation (p : X ⟶ Spec A) :
    (coverChain U M p).extend ComplexShape.embeddingDownNat ⟶ single M := by
  let K := coverChain U M p
  let e := ComplexShape.embeddingDownNat
  let e₀ : (K.extend e).X 0 ≅ K.X 0 := K.extendXIso e (rfl : e.f 0 = 0)
  refine mkHomToSingle (e₀.hom ≫ coverAugmentationComponent U M) ?_
  intro i hi
  have hi' : i = -1 := by change i + 1 = 0 at hi; omega
  subst i
  have hd := K.extend_d_eq (e := e) (i := 1) (j := 0) (i' := -1) (j' := 0) rfl rfl
  change (K.extend e).d (-1) 0 ≫ e₀.hom ≫ coverAugmentationComponent U M = 0
  have hK : K.d 1 0 = coverBoundary U M 0 :=
    ChainComplex.of_d (coverChainTerm U M) (coverBoundary U M) 0
  rw [hd]
  simp only [Category.assoc, e₀, Iso.inv_hom_id_assoc, hK,
    coverAugmentationComponent_closed, Limits.comp_zero]

set_option backward.isDefEq.respectTransparency false in
/-- An exactness proof for the augmented chain suffices to package it as the
chosen sheaf Čech resolution. -/
def coverSourceOfQuasiIso (p : X ⟶ Spec A) (h : QuasiIso (coverAugmentation U M p)) :
    CechSource U M where
  chain := coverChain U M p
  localize := chainLocalize U M
  naturality n _ _ f g t := chainLocalize_postcompose U M n g f t
  boundary n N f t := by
    simpa only [coverChain, ChainComplex.of_d] using chainLocalize_boundary U M n f t
  augment := coverAugmentation U M p
  quasiIso := h
  augment_component t := by
    rw [coverAugmentation, mkHomToSingle_f]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id,
      Iso.inv_hom_id_assoc, coverAugmentationComponent]
    exact congrFun ((chainLocalize U M 0 M).apply_symm_apply _) t

end Representability

section CoverStalks

open AdvancedHomologicalAlgebra.SheafTheory (stalkFunctor stalkRing stalkForgetIso)
open AdvancedHomologicalAlgebra.SheafUniverseTransport
  (extensionFromOverUnitIsIso overExtensionZeroOffOpen)

private def coverStalk (x : X) : X.Modules ⥤ AddCommGrpCat.{u} :=
  stalkFunctor X.ringCatSheaf x ⋙ forget₂ (ModuleCat.{u} (stalkRing X.ringCatSheaf x))
    AddCommGrpCat.{u}

private def coverStalkIso (x : X) :
    coverStalk x ≅ Scheme.Modules.toPresheaf X ⋙ TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x :=
  stalkForgetIso X.ringCatSheaf x

private abbrev extendRestriction (V : X.Opens) (M : X.Modules) :=
  (openExtension V).obj ((overModules V).obj M)

private abbrev extensionCounit (V : X.Opens) (M : X.Modules) : extendRestriction V M ⟶ M :=
  (Adjunction.ofIsRightAdjoint (overModules V)).counit.app M

set_option backward.isDefEq.respectTransparency false in
private theorem extensionHomEquiv_counit {M N : X.Modules} (V : X.Opens) (g : M ⟶ N) :
    extensionHomEquiv M N V (extensionCounit V M ≫ g) = restrictMap g V := by
  rw [extensionHomEquiv_postcompose]
  let A := Adjunction.ofIsRightAdjoint (overModules V)
  have h : A.homEquiv _ _ (extensionCounit V M) = 𝟙 ((overModules V).obj M) := by
    rw [Adjunction.homEquiv_unit, A.right_triangle_components]
  change postcompose g (localHomEquiv M M V (A.homEquiv _ _ (extensionCounit V M))) = _
  rw [h]
  exact localHom_ext fun _ _ ↦ rfl

set_option backward.isDefEq.respectTransparency false in
private theorem stalk_extension_counit_isIso (x : X) (V : X.Opens) (hx : x ∈ V)
    (M : X.Modules) : IsIso ((coverStalk x).map (extensionCounit V M)) := by
  let A := Adjunction.ofIsRightAdjoint (overModules V)
  let η := A.unit.app ((overModules V).obj M)
  haveI : IsIso η := extensionFromOverUnitIsIso X.ringCatSheaf V _
  haveI : IsIso (η ≫ (overModules V).map (extensionCounit V M)) := by
    rw [A.right_triangle_components]
    infer_instance
  haveI : IsIso ((overModules V).map (extensionCounit V M)) :=
    IsIso.of_isIso_comp_left η _
  let z : V.toScheme := ⟨x, hx⟩
  let E := Scheme.Modules.toPresheaf V.toScheme ⋙ TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} z
  let e : (overModules V) ⋙ ((Scheme.Modules.overEquiv V).functor ⋙ E) ≅ coverStalk x :=
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (Scheme.Modules.overFunctorEquiv V) E ≪≫
      Scheme.Modules.restrictStalkNatIso V.ι z ≪≫ (coverStalkIso x).symm
  have hi : IsIso ((overModules V ⋙ (Scheme.Modules.overEquiv V).functor ⋙ E).map
      (extensionCounit V M)) := by
    change IsIso (((Scheme.Modules.overEquiv V).functor ⋙ E).map
      ((overModules V).map (extensionCounit V M)))
    infer_instance
  have he := NatIso.naturality_2 e.symm (extensionCounit V M)
  exact he ▸ (inferInstance : IsIso
    (e.inv.app _ ≫ (overModules V ⋙ (Scheme.Modules.overEquiv V).functor ⋙ E).map
      (extensionCounit V M) ≫ e.hom.app _))

private theorem stalk_extension_zero (x : X) (V : X.Opens) (hx : x ∉ V)
    (M : X.Modules) : IsZero ((coverStalk x).obj (extendRestriction V M)) :=
  overExtensionZeroOffOpen X.ringCatSheaf V ((overModules V).obj M) x hx

private instance (x : X) : (coverStalk x).Additive := by
  let F := stalkFunctor X.ringCatSheaf x
  let G := forget₂ (ModuleCat.{u} (stalkRing X.ringCatSheaf x)) AddCommGrpCat.{u}
  letI : F.Additive := AdvancedHomologicalAlgebra.SheafInjectivesAndRestriction.stalkAdditive
    X.ringCatSheaf x
  change (F ⋙ G).Additive
  infer_instance

private instance (x : X) : PreservesColimitsOfSize.{u, u} (coverStalk x) := by
  let F := stalkFunctor X.ringCatSheaf x
  let G := forget₂ (ModuleCat.{u} (stalkRing X.ringCatSheaf x)) AddCommGrpCat.{u}
  letI : PreservesColimitsOfSize.{u, u} F :=
    (AdvancedHomologicalAlgebra.SheafInjectivesAndRestriction.stalkSkyscraperAdjunction
      X.ringCatSheaf x).leftAdjoint_preservesColimits
  letI : PreservesColimitsOfSize.{u, u} G := by dsimp [G]; infer_instance
  change PreservesColimitsOfSize.{u, u} (F ⋙ G)
  exact comp_preservesColimits F G

private def extensionInclusion {V W : X.Opens} (i : V ⟶ W) (M : X.Modules) :
    extendRestriction V M ⟶ extendRestriction W M :=
  (extensionHomEquiv M (extendRestriction W M) V).symm
    ((extensionHomEquiv M (extendRestriction W M) W (𝟙 _)).restrict i)

set_option backward.isDefEq.respectTransparency false in
private theorem extensionInclusion_counit {V W : X.Opens} (i : V ⟶ W) (M : X.Modules) :
    extensionInclusion i M ≫ extensionCounit W M = extensionCounit V M := by
  apply (extensionHomEquiv M M V).injective
  rw [extensionHomEquiv_postcompose, extensionInclusion, AddEquiv.apply_symm_apply,
    postcompose_restrict, ← extensionHomEquiv_postcompose, Category.id_comp]
  have hc (D : X.Opens) : extensionHomEquiv M M D (extensionCounit D M) =
      restrictMap (𝟙 M) D := by
    simpa only [Category.comp_id] using extensionHomEquiv_counit D (𝟙 M)
  rw [hc, hc, restrictMap_restrict]

set_option backward.isDefEq.respectTransparency false in
private theorem sigma_coverFace (U : J → X.Opens) (M : X.Modules) (n : ℕ) (i : Fin (n + 2))
    (t : Fin (n + 2) ↪o J) :
    Sigma.ι (extensionTerm U M (n + 1)) t ≫ coverFace U M n i =
      extensionInclusion (homOfLE (tupleOpen_le U t i.succAboveOrderEmb)) M ≫
        Sigma.ι (extensionTerm U M n) (i.succAboveOrderEmb.trans t) := by
  apply (extensionHomEquiv M (coverChainTerm U M n) (tupleOpen U t)).injective
  change chainLocalize U M (n + 1) _ (coverFace U M n i) t = _
  rw [coverFace, AddEquiv.apply_symm_apply, extensionHomEquiv_postcompose, extensionInclusion,
    AddEquiv.apply_symm_apply, postcompose_restrict, ← extensionHomEquiv_postcompose, Category.id_comp]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem sigma_coverAugmentation (U : J → X.Opens) (M : X.Modules) (t : Fin 1 ↪o J) :
    Sigma.ι (extensionTerm U M 0) t ≫ coverAugmentationComponent U M =
      extensionCounit (tupleOpen U t) M := by
  apply (extensionHomEquiv M M (tupleOpen U t)).injective
  change chainLocalize U M 0 M (coverAugmentationComponent U M) t = _
  rw [coverAugmentationComponent, AddEquiv.apply_symm_apply]
  symm
  simpa only [Category.comp_id] using extensionHomEquiv_counit (tupleOpen U t) (𝟙 M)

end CoverStalks

section ComparingChains

variable {U : J → X.Opens} {M : X.Modules} (K L : CechSource U M)

private def sourceMapComponent (n : ℕ) : K.chain.X n ⟶ L.chain.X n :=
  (K.localize n (L.chain.X n)).symm (L.localize n (L.chain.X n) (𝟙 _))

private theorem sourceMapComponent_localize (n : ℕ) {N : X.Modules}
    (g : L.chain.X n ⟶ N) (t : Fin (n + 1) ↪o J) :
    K.localize n N (sourceMapComponent K L n ≫ g) t = L.localize n N g t := by
  rw [K.naturality, sourceMapComponent, AddEquiv.apply_symm_apply, ← L.naturality, Category.id_comp]

/-- Maps between two ordered source models are fixed by the local
representing properties. -/
def sourceMap : K.chain ⟶ L.chain where
  f := sourceMapComponent K L
  comm' i j hij := by
    obtain rfl : i = j + 1 := hij.symm
    apply (K.localize (j + 1) (L.chain.X j)).injective
    funext t
    rw [sourceMapComponent_localize, K.boundary, ← Category.comp_id (L.chain.d (j + 1) j),
      L.boundary]
    simp only [sourceMapComponent, AddEquiv.apply_symm_apply]

@[simp]
theorem sourceMap_id : sourceMap K K = 𝟙 _ := by
  apply HomologicalComplex.hom_ext
  intro n
  change sourceMapComponent K K n = _
  exact AddEquiv.symm_apply_apply _ _

theorem sourceMap_comp (P : CechSource U M) :
    sourceMap K L ≫ sourceMap L P = sourceMap K P := by
  apply HomologicalComplex.hom_ext
  intro n
  apply (K.localize n (P.chain.X n)).injective
  funext t
  change K.localize n (P.chain.X n) (sourceMapComponent K L n ≫ sourceMapComponent L P n) t =
    K.localize n (P.chain.X n) (sourceMapComponent K P n) t
  rw [sourceMapComponent_localize, sourceMapComponent, sourceMapComponent,
    AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]

abbrev sourceMapInt :=
  extendMap (sourceMap K L) ComplexShape.embeddingDownNat

set_option backward.isDefEq.respectTransparency false in
theorem sourceMap_augment : sourceMapInt K L ≫ L.augment = K.augment := by
  apply HomologicalComplex.to_single_hom_ext
  apply (cancel_epi (K.chain.extendXIso ComplexShape.embeddingDownNat
    (by simp : ComplexShape.embeddingDownNat.f 0 = (0 : ℤ))).inv).mp
  apply (cancel_mono (singleObjXSelf (.up ℤ) 0 M).hom).mp
  rw [comp_f, extendMap_f (sourceMap K L) _ (by simp : ComplexShape.embeddingDownNat.f 0 = (0 : ℤ))]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  apply (K.localize 0 M).injective
  funext t
  change K.localize 0 M (sourceMapComponent K L 0 ≫
    ((L.chain.extendXIso ComplexShape.embeddingDownNat (by simp)).inv ≫
      L.augment.f 0 ≫ (singleObjXSelf (.up ℤ) 0 M).hom)) t =
    K.localize 0 M ((K.chain.extendXIso ComplexShape.embeddingDownNat (by simp)).inv ≫
      K.augment.f 0 ≫ (singleObjXSelf (.up ℤ) 0 M).hom) t
  rw [sourceMapComponent_localize, ← Category.assoc, L.augment_component,
    ← Category.assoc, K.augment_component]

end ComparingChains

section StalkExactness

open private exact_of_least from
  MathGenome.Internal.LinearAlgebraicGroups.LinearAlgebraicGroups.Cohomology.OrderedCechInjectiveRows
open private exact_of_hom_lifting from
  MathGenome.Internal.AdvancedHomologicalAlgebra.AdvancedHomologicalAlgebra.InjectiveCechExactness
open LinearAlgebraicGroups.Specs.OrderedCechInjectiveRows (face)

variable (U : J → X.Opens) (M : X.Modules) (x : X)

private abbrev Vertices := {j : J // x ∈ U j}

private abbrev localTuple {n : ℕ} (t : Fin (n + 1) ↪o Vertices U x) :
    Fin (n + 1) ↪o J :=
  t.trans (OrderEmbedding.subtype _)

private theorem mem_tuple {n : ℕ} (t : Fin (n + 1) ↪o J) :
    x ∈ tupleOpen U t ↔ ∀ i, x ∈ U (t i) := by
  change x ∈ ((⨅ i, U (t i)) : X.Opens) ↔ _
  rw [← SetLike.mem_coe, TopologicalSpace.Opens.coe_iInf, Set.mem_iInter]
  rfl

private theorem localTuple_mem {n : ℕ} (t : Fin (n + 1) ↪o Vertices U x) :
    x ∈ tupleOpen U (localTuple U x t) :=
  (mem_tuple U x _).2 (fun i ↦ (t i).2)

private def liftTuple {n : ℕ} (t : Fin (n + 1) ↪o J)
    (h : x ∈ tupleOpen U t) : Fin (n + 1) ↪o Vertices U x :=
  OrderEmbedding.ofStrictMono (fun i ↦ ⟨t i, (mem_tuple U x t).1 h i⟩) t.strictMono

private theorem localTuple_liftTuple {n : ℕ} (t : Fin (n + 1) ↪o J)
    (h : x ∈ tupleOpen U t) : localTuple U x (liftTuple U x t h) = t := by
  ext i
  rfl

private theorem liftTuple_localTuple {n : ℕ} (t : Fin (n + 1) ↪o Vertices U x)
    (h : x ∈ tupleOpen U (localTuple U x t)) :
    liftTuple U x (localTuple U x t) h = t := by
  ext i
  rfl

private theorem leastVertex [Fintype J] (hU : (⨆ j, U j) = ⊤) :
    ∃ a : Vertices U x, ∀ j, a ≤ j := by
  classical
  have h : x ∈ ⨆ j, U j := hU.symm ▸ trivial
  obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.mp h
  letI : Nonempty (Vertices U x) := ⟨⟨j, hj⟩⟩
  letI : Fintype (Vertices U x) := Fintype.ofFinite _
  exact ⟨Finset.univ.min' Finset.univ_nonempty, fun k ↦
    Finset.min'_le _ k (Finset.mem_univ k)⟩

private def stalkInclusion (n : ℕ) (t : Fin (n + 1) ↪o J) :
    (coverStalk x).obj (extensionTerm U M n t) ⟶
      (coverStalk x).obj (coverChainTerm U M n) :=
  (coverStalk x).map (Sigma.ι (extensionTerm U M n) t)

private def stalkCoproduct (n : ℕ) :
    IsColimit (Cofan.mk ((coverStalk x).obj (coverChainTerm U M n))
      (stalkInclusion U M x n)) :=
  (Cofan.isColimitMapCoconeEquiv (coverStalk x) _ _).toFun
    (isColimitOfPreserves (coverStalk x) (coproductIsCoproduct (extensionTerm U M n)))

private def activeStalkIso {n : ℕ} (t : Fin (n + 1) ↪o J) (h : x ∈ tupleOpen U t) :
    (coverStalk x).obj (extensionTerm U M n t) ≅ (coverStalk x).obj M :=
  haveI := stalk_extension_counit_isIso x (tupleOpen U t) h M
  asIso ((coverStalk x).map (extensionCounit (tupleOpen U t) M))

/-- Each active summand contributes a copy of the stalk of the coefficient. -/
private def stalkGenerator (n : ℕ) (t : Fin (n + 1) ↪o Vertices U x) :
    (coverStalk x).obj M ⟶ (coverStalk x).obj (coverChainTerm U M n) :=
  (activeStalkIso U M x _ (localTuple_mem U x t)).inv ≫
    stalkInclusion U M x n (localTuple U x t)

private theorem stalkGenerator_hom_ext {n : ℕ} {G : AddCommGrpCat.{u}}
    {f g : (coverStalk x).obj (coverChainTerm U M n) ⟶ G}
    (h : ∀ t, stalkGenerator U M x n t ≫ f = stalkGenerator U M x n t ≫ g) :
    f = g := by
  apply Cofan.IsColimit.hom_ext (stalkCoproduct U M x n)
  intro t
  change stalkInclusion U M x n t ≫ f = stalkInclusion U M x n t ≫ g
  by_cases ht : x ∈ tupleOpen U t
  · let v := liftTuple U x t ht
    have hv : localTuple U x v = t := localTuple_liftTuple U x t ht
    have he := h v
    simp only [stalkGenerator, Category.assoc] at he
    have he' := (cancel_epi (activeStalkIso U M x _ (localTuple_mem U x v)).inv).mp he
    rwa [hv] at he'
  · exact (stalk_extension_zero x (tupleOpen U t) ht M).eq_of_src _ _

private def stalkDesc {n : ℕ} {G : AddCommGrpCat.{u}}
    (f : (Fin (n + 1) ↪o Vertices U x) → ((coverStalk x).obj M ⟶ G)) :
    (coverStalk x).obj (coverChainTerm U M n) ⟶ G := by
  classical
  exact Cofan.IsColimit.desc (stalkCoproduct U M x n) fun t ↦
    if h : x ∈ tupleOpen U t then
      (activeStalkIso U M x t h).hom ≫ f (liftTuple U x t h)
    else 0

private theorem stalkGenerator_desc {n : ℕ} {G : AddCommGrpCat.{u}}
    (f : (Fin (n + 1) ↪o Vertices U x) → ((coverStalk x).obj M ⟶ G))
    (t : Fin (n + 1) ↪o Vertices U x) :
    stalkGenerator U M x n t ≫ stalkDesc U M x f = f t := by
  classical
  let v := localTuple U x t
  have hv : x ∈ tupleOpen U v := localTuple_mem U x t
  have h := Cofan.IsColimit.fac (stalkCoproduct U M x n)
    (fun t ↦ if h : x ∈ tupleOpen U t then
      (activeStalkIso U M x t h).hom ≫ f (liftTuple U x t h) else 0) v
  change stalkInclusion U M x n v ≫ stalkDesc U M x f = _ at h
  rw [dite_eq_left hv, liftTuple_localTuple] at h
  rw [stalkGenerator, Category.assoc, h, Iso.inv_hom_id_assoc]

set_option backward.isDefEq.respectTransparency false in
private theorem stalkGenerator_face (n : ℕ)
    (t : Fin (n + 2) ↪o Vertices U x) (i : Fin (n + 2)) :
    stalkGenerator U M x (n + 1) t ≫ (coverStalk x).map (coverFace U M n i) =
      stalkGenerator U M x n (face t i) := by
  let v := localTuple U x t
  let w := localTuple U x (face t i)
  let I : tupleOpen U v ⟶ tupleOpen U w :=
    homOfLE (tupleOpen_le U v i.succAboveOrderEmb)
  let e := activeStalkIso U M x v (localTuple_mem U x t)
  let e' := activeStalkIso U M x w (localTuple_mem U x (face t i))
  have h : (coverStalk x).map (extensionInclusion I M) ≫ e'.hom = e.hom := by
    change _ ≫ (coverStalk x).map (extensionCounit (tupleOpen U w) M) =
      (coverStalk x).map (extensionCounit (tupleOpen U v) M)
    rw [← Functor.map_comp, extensionInclusion_counit]
  have he : e.inv ≫ (coverStalk x).map (extensionInclusion I M) = e'.inv := by
    apply (cancel_mono e'.hom).mp
    rw [Category.assoc, h, e.inv_hom_id, e'.inv_hom_id]
  change (e.inv ≫ (coverStalk x).map (Sigma.ι (extensionTerm U M (n + 1)) v)) ≫ _ =
    e'.inv ≫ (coverStalk x).map (Sigma.ι (extensionTerm U M n) w)
  rw [Category.assoc, ← Functor.map_comp, sigma_coverFace, Functor.map_comp, ← Category.assoc, he]
  rfl

private theorem stalkGenerator_boundary (n : ℕ)
    (t : Fin (n + 2) ↪o Vertices U x) :
    stalkGenerator U M x (n + 1) t ≫ (coverStalk x).map (coverBoundary U M n) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • stalkGenerator U M x n (face t i) := by
  simp only [coverBoundary, Functor.map_sum, Functor.map_zsmul, Preadditive.comp_sum,
    Preadditive.comp_zsmul, stalkGenerator_face]

set_option backward.isDefEq.respectTransparency false in
private theorem stalkGenerator_augmentation (t : Fin 1 ↪o Vertices U x) :
    stalkGenerator U M x 0 t ≫ (coverStalk x).map (coverAugmentationComponent U M) =
      𝟙 _ := by
  change (activeStalkIso U M x _ (localTuple_mem U x t)).inv ≫
    (coverStalk x).map (Sigma.ι (extensionTerm U M 0) (localTuple U x t)) ≫
      (coverStalk x).map (coverAugmentationComponent U M) = _
  have h := (coverStalk x).map_comp
    (Sigma.ι (extensionTerm U M 0) (localTuple U x t)) (coverAugmentationComponent U M)
  rw [sigma_coverAugmentation] at h
  rw [← h]
  exact Iso.inv_hom_id _

private theorem stalkBoundary_exact [Fintype J] (hU : (⨆ j, U j) = ⊤)
    (p : X ⟶ Spec A) (n : ℕ) :
    ((ShortComplex.mk (coverBoundary U M (n + 1)) (coverBoundary U M n)
      (coverBoundary_squared U M p n)).map (coverStalk x)).Exact := by
  obtain ⟨a, ha⟩ := leastVertex U x hU
  apply exact_of_hom_lifting
  intro G _ f hf
  change (coverStalk x).map (coverBoundary U M (n + 1)) ≫ f = 0 at hf
  let c : (Fin (n + 2) ↪o Vertices U x) → ((coverStalk x).obj M ⟶ G) :=
    fun t ↦ stalkGenerator U M x (n + 1) t ≫ f
  have hc (t : Fin (n + 3) ↪o Vertices U x) :
      ∑ i : Fin (n + 3), (-1 : ℤ) ^ (i : ℕ) • c (face t i) = 0 := by
    change ∑ i : Fin (n + 3), (-1 : ℤ) ^ (i : ℕ) •
      (stalkGenerator U M x (n + 1) (face t i) ≫ f) = 0
    simp only [← Preadditive.zsmul_comp, ← Preadditive.sum_comp,
      ← stalkGenerator_boundary, Category.assoc, hf, comp_zero]
  obtain ⟨b, hb⟩ := exact_of_least a ha n c hc
  refine ⟨stalkDesc U M x b, ?_⟩
  change (coverStalk x).map (coverBoundary U M n) ≫ stalkDesc U M x b = f
  apply stalkGenerator_hom_ext U M x
  intro t
  rw [← Category.assoc, stalkGenerator_boundary, Preadditive.sum_comp]
  simp only [Preadditive.zsmul_comp, stalkGenerator_desc]
  exact hb t

private def vertexTuple {D : Type*} [LinearOrder D] (a : D) : Fin 1 ↪o D :=
  OrderEmbedding.ofStrictMono (fun _ ↦ a) (fun i j hij ↦
    ((Subsingleton.elim i j).not_lt hij).elim)

private theorem vertexTuple_eq {D : Type*} [LinearOrder D] (t : Fin 1 ↪o D) :
    vertexTuple (t 0) = t := by
  ext i
  rw [show i = 0 from Subsingleton.elim _ _]
  rfl

private def edgeTuple {D : Type*} [LinearOrder D] (a b : D) (h : a < b) : Fin 2 ↪o D :=
  OrderEmbedding.ofStrictMono (Fin.cons a (fun _ ↦ b))
    (Fin.strictMono_cons.mpr ⟨fun _ ↦ h, fun i j hij ↦
      ((Subsingleton.elim i j).not_lt hij).elim⟩)

private theorem stalkAugmentation_exact [Fintype J] (hU : (⨆ j, U j) = ⊤) :
    ((ShortComplex.mk (coverBoundary U M 0) (coverAugmentationComponent U M)
      (coverAugmentationComponent_closed U M)).map (coverStalk x)).Exact := by
  obtain ⟨a, ha⟩ := leastVertex U x hU
  apply exact_of_hom_lifting
  intro G _ f hf
  change (coverStalk x).map (coverBoundary U M 0) ≫ f = 0 at hf
  refine ⟨stalkGenerator U M x 0 (vertexTuple a) ≫ f, ?_⟩
  change (coverStalk x).map (coverAugmentationComponent U M) ≫ _ = f
  apply stalkGenerator_hom_ext U M x
  intro t
  rw [← Category.assoc, stalkGenerator_augmentation, Category.id_comp]
  obtain he | hl := (ha (t 0)).eq_or_lt
  · rw [he, vertexTuple_eq]
  · let w := edgeTuple a (t 0) hl
    have h₀ : face w 0 = t := by
      rw [← vertexTuple_eq t]
      ext k
      rw [show k = 0 from Fin.eq_zero (k : Fin 1)]
      rfl
    have h₁ : face w 1 = vertexTuple a := by
      ext k
      rw [show k = 0 from Fin.eq_zero (k : Fin 1)]
      rfl
    have h := congrArg (fun g ↦ stalkGenerator U M x 1 w ≫ g) hf
    rw [← Category.assoc, stalkGenerator_boundary, Preadditive.sum_comp,
      comp_zero, Fin.sum_univ_two, h₀, h₁] at h
    simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one,
      pow_one, neg_one_zsmul, Preadditive.neg_comp, ← sub_eq_add_neg] at h
    exact (sub_eq_zero.mp h).symm

private theorem stalkAugmentation_epi [Fintype J] (hU : (⨆ j, U j) = ⊤) :
    Epi ((coverStalk x).map (coverAugmentationComponent U M)) := by
  obtain ⟨a, _⟩ := leastVertex U x hU
  exact ⟨fun g h eq ↦ by
    have e := congrArg (fun f ↦ stalkGenerator U M x 0 (vertexTuple a) ≫ f) eq
    simpa only [← Category.assoc, stalkGenerator_augmentation, Category.id_comp] using e⟩

end StalkExactness

section Resolution

open AdvancedHomologicalAlgebra.InjectiveCechExactness
  (exact_of_largeStalk_exact epi_of_largeStalk_surjective)
open AdvancedHomologicalAlgebra.CechChains (largeStalk)

private def additiveStalk (x : X) : X.Modules ⥤ AddCommGrpCat.{u} :=
  largeStalk.{u, u} X.ringCatSheaf x

private def additiveStalkIso (x : X) : coverStalk x ≅ additiveStalk x :=
  coverStalkIso x

private instance (x : X) : (additiveStalk x).Additive :=
  Functor.additive_of_iso (additiveStalkIso x)

private theorem exact_of_coverStalk (S : ShortComplex X.Modules)
    (h : ∀ x : X, (S.map (coverStalk x)).Exact) : S.Exact := by
  apply exact_of_largeStalk_exact.{u, u} S
  intro x
  have hx : (S.map (additiveStalk x)).Exact :=
    ShortComplex.exact_of_iso (S.mapNatIso (additiveStalkIso x)) (h x)
  exact (ShortComplex.ab_exact_iff _).mp hx

private theorem epi_of_coverStalk {M N : X.Modules} (f : M ⟶ N)
    (h : ∀ x : X, Epi ((coverStalk x).map f)) : Epi f := by
  apply epi_of_largeStalk_surjective.{u, u} f
  intro x
  haveI := h x
  let e := additiveStalkIso x
  have he := NatIso.naturality_2 e.symm f
  have h' : Epi ((additiveStalk x).map f) :=
    he ▸ (inferInstance : Epi (e.inv.app _ ≫ (coverStalk x).map f ≫ e.hom.app _))
  exact (AddCommGrpCat.epi_iff_surjective _).mp h'

variable (U : J → X.Opens) (M : X.Modules) [Fintype J]

set_option backward.isDefEq.respectTransparency false in
/-- The augmentation of the ordered Čech chain is a quasi-isomorphism. -/
theorem coverAugmentation_quasiIso (p : X ⟶ Spec A) (hU : (⨆ j, U j) = ⊤) :
    QuasiIso (coverAugmentation U M p) := by
  let K := coverChain U M p
  let e := ComplexShape.embeddingDownNat
  let H := K.extend e
  have augExact : (ShortComplex.mk (coverBoundary U M 0) (coverAugmentationComponent U M)
      (coverAugmentationComponent_closed U M)).Exact :=
    exact_of_coverStalk _ (fun x ↦ stalkAugmentation_exact U M x hU)
  have augEpi : Epi (coverAugmentationComponent U M) :=
    epi_of_coverStalk _ (fun x ↦ stalkAugmentation_epi U M x hU)
  rw [quasiIso_iff]
  intro i
  by_cases h₀ : i = 0
  · subst i
    have hd : H.d 0 1 = 0 := (K.isZero_extend_X e 1 (by
      intro k
      change -(k : ℤ) ≠ 1
      omega)).eq_of_tgt _ _
    rw [quasiIsoAt_iff' (coverAugmentation U M p) (-1) 0 1
        ((ComplexShape.up ℤ).prev_eq' (by decide))
        ((ComplexShape.up ℤ).next_eq' (by decide)),
        ShortComplex.quasiIso_iff_of_zeros' _ hd (by rfl) (by rfl)]
    let e₁ : H.X (-1) ≅ K.X 1 := K.extendXIso e (rfl : e.f 1 = -1)
    let e₀ : H.X 0 ≅ K.X 0 := K.extendXIso e (rfl : e.f 0 = 0)
    let eM : (single M).X 0 ≅ M := singleObjXSelf (.up ℤ) 0 M
    have haug : (coverAugmentation U M p).f 0 = e₀.hom ≫ coverAugmentationComponent U M ≫ eM.inv := by
      dsimp only [coverAugmentation]
      rw [mkHomToSingle_f, Category.assoc]
    constructor
    · refine ShortComplex.exact_of_iso (ShortComplex.isoMk e₁ e₀ eM ?_ ?_).symm augExact
      · symm
        change H.d (-1) 0 ≫ e₀.hom = e₁.hom ≫ coverBoundary U M 0
        have hd' : H.d (-1) 0 = e₁.hom ≫ coverBoundary U M 0 ≫ e₀.inv := by
          have h := K.extend_d_eq (e := e) (i' := -1) (j' := 0) (i := 1) (j := 0) rfl rfl
          exact h
        rw [hd']
        simp
      · symm
        change (coverAugmentation U M p).f 0 ≫ eM.hom = e₀.hom ≫ coverAugmentationComponent U M
        rw [haug]
        simp
    · change Epi ((coverAugmentation U M p).f 0)
      rw [haug]
      infer_instance
  · rw [quasiIsoAt_iff_exactAt' _ i
      (ExactAt.of_isZero (isZero_single_obj_X (.up ℤ) 0 M i h₀))]
    change H.ExactAt i
    by_cases hi : i < 0
    · let n := (-i - 1).toNat
      have hn : e.f (n + 1) = i := by
        change -((n + 1 : ℕ) : ℤ) = i
        dsimp [n]
        omega
      rw [K.extend_exactAt_iff e hn]
      rw [exactAt_iff' K (n + 2) (n + 1) n
        ((ComplexShape.down ℕ).prev_eq' (i := n + 1) (j := n + 2) rfl)
        ((ComplexShape.down ℕ).next_eq' (i := n + 1) (j := n) rfl)]
      let S := ShortComplex.mk (coverBoundary U M (n + 1)) (coverBoundary U M n)
        (coverBoundary_squared U M p n)
      have hExact : S.Exact := exact_of_coverStalk S (fun x ↦ stalkBoundary_exact U M x hU p n)
      refine ShortComplex.exact_of_iso
        (ShortComplex.isoMk (S₁ := S) (S₂ := K.sc' (n + 2) (n + 1) n)
          (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_) hExact
      · change 𝟙 _ ≫ K.d (n + 2) (n + 1) = coverBoundary U M (n + 1) ≫ 𝟙 _
        rw [Category.id_comp, Category.comp_id]
        exact ChainComplex.of_d _ _ (n + 1)
      · change 𝟙 _ ≫ K.d (n + 1) n = coverBoundary U M n ≫ 𝟙 _
        rw [Category.id_comp, Category.comp_id]
        exact ChainComplex.of_d _ _ n
    · exact K.extend_exactAt e i (fun n hn ↦ by
        change -(n : ℤ) = i at hn
        omega)

private abbrev canonicalBase {X : Scheme.{u}} : X ⟶ Spec (CommRingCat.of (ULift.{u} ℤ)) :=
  specULiftZIsTerminal.from X

set_option backward.isDefEq.respectTransparency false in
theorem orderedSource : orderedSourceType.{u} := by
  intro X J _ _ U hU M
  let K := coverSourceOfQuasiIso U M canonicalBase (coverAugmentation_quasiIso U M canonicalBase hU)
  refine ⟨K, fun n ↦ Iso.refl _, ?_⟩
  intro n N f t W
  change ((chainLocalize U M n N f t).val.app (op W)) = _
  simp only [Iso.refl_hom, Category.id_comp]
  rfl

end Resolution

end SchemeFoundations.OrderedCechSource
