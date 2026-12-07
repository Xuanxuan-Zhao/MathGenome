import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.FiniteLocallyFreeDualTensor
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import Mathlib.AlgebraicGeometry.Modules.Tilde
import Mathlib.LinearAlgebra.Contraction
import Mathlib.RingTheory.Flat.Basic
import Mathlib.CategoryTheory.Limits.Constructions.EpiMono
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory
open scoped AlgebraicGeometry TensorProduct

universe u

namespace SchemeFoundations.FiniteLocallyFreeDualTensor

open LineBundleSpecs
open LineBundles (tensorMap tensorMap_section tensor_hom_ext)
open FiniteLocallyFreeDualTensorSpecs
open private homPresheafIso homPresheafUnitIso homOnFromSection
  tensorPresheafDesc presheafCurryEquiv extendPresheaf_fac isIso_of_locally_app
  restrictAssociatedIso restrictAssociatedIso_naturality isIso_app_of_restrictIso
  restrict_associated_map_isIso restrictPresheaf restrictHomPresheafIso
  restrictPresheafTensorIso homPresheafCongr from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles

noncomputable section

set_option linter.style.haveILetI false

variable {X Y : Scheme.{u}}

local instance : MonoidalCategory X.PresheafOfModules :=
  PresheafOfModulesOfCommRing.monoidalCategory (R := X.presheaf)

private abbrev assocSheaf (X : Scheme.{u}) :=
  PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)

private abbrev assocAdj (X : Scheme.{u}) :=
  PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)

/-- The coefficient functor for fixed source. -/
abbrev internalHomFunctor := @FiniteLocallyFreeDualTensorSpecs.internalHomFunctor

set_option backward.isDefEq.respectTransparency false in
theorem mapInternalHom_section {E E' W W' : X.Modules} (f : E' ⟶ E) (g : W ⟶ W')
    (U : X.Opens) (a : HomOn E W U) :
    (mapInternalHom f g).app U ((homToSheaf E W).app (op U) a) =
      (homToSheaf E' W').app (op U) (mapLocalHom f g a) :=
  (congr($((assocAdj X).unit.naturality (mapHomPresheaf f g)).app (op U) a)).symm

theorem internalHomFunctorSections : InternalHomFunctorSections :=
  fun {_} E {_ _} g U a ↦ mapInternalHom_section (𝟙 E) g U a

private lemma mapInternalHom_id (E W : X.Modules) :
    mapInternalHom (𝟙 E) (𝟙 W) = 𝟙 (internalHom E W) :=
  (internalHomFunctor E).map_id W

/-- Right tensoring with a fixed module. -/
private def tensorRight (E : X.Modules) : X.Modules ⥤ X.Modules where
  obj W := tensor W E
  map g := tensorMap g (𝟙 E)
  map_id W := by
    apply tensor_hom_ext
    intro U s t
    rw [tensorMap_section]
    rfl
  map_comp g h := by
    apply tensor_hom_ext
    intro U s t
    change (tensorMap (g ≫ h) (𝟙 E)).app U _ =
      (tensorMap h (𝟙 E)).app U ((tensorMap g (𝟙 E)).app U _)
    rw [tensorMap_section, tensorMap_section, tensorMap_section]
    rfl

private def tensorHomEquiv (A E W : X.Modules) :
    (tensor A E ⟶ W) ≃ (A ⟶ internalHom E W) :=
  ((assocAdj X).homEquiv _ W).trans
    ((presheafCurryEquiv A.val E W).trans
      (((Iso.homCongr (Iso.refl A.val) (homPresheafIso E W))).trans
        ((SheafOfModules.fullyFaithfulForget X.ringCatSheaf).homEquiv (X := A)
          (Y := internalHom E W)).symm))

private lemma homFromSheaf_toSheaf (E W : X.Modules) (U : X.Opens) (a : HomOn E W U) :
    (homPresheafIso E W).inv.app (op U) ((homToSheaf E W).app (op U) a) = a :=
  congr($((homPresheafIso E W).hom_inv_id).app (op U) a)

private lemma homToSheaf_fromSheaf (E W : X.Modules) (U : X.Opens) (a : Section (internalHom E W) U) :
    (homToSheaf E W).app (op U) ((homPresheafIso E W).inv.app (op U) a) = a :=
  congr($((homPresheafIso E W).inv_hom_id).app (op U) a)

set_option backward.isDefEq.respectTransparency false in
private lemma tensorHomEquiv_symm_app {A E W : X.Modules} (g : A ⟶ internalHom E W)
    (U : X.Opens) (a : Section A U) (e : Section E U) :
    ((tensorHomEquiv A E W).symm g).app U (tensorSection A E U a e) =
      (show HomOn E W U from (homPresheafIso E W).inv.app (op U) (g.app U a)).val.apply
        (Over.mk (𝟙 U)) e := by
  let f := (presheafCurryEquiv A.val E W).symm (g.val ≫ (homPresheafIso E W).inv)
  exact congr($(extendPresheaf_fac f).app (op U) (a ⊗ₜ[Γ(X,U)] e))

set_option backward.isDefEq.respectTransparency false in
private def tensorHomAdj (E : X.Modules) : tensorRight E ⊣ internalHomFunctor E :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun A W ↦ tensorHomEquiv A E W
      homEquiv_naturality_left_symm := by
        intro A B W f g
        apply tensor_hom_ext
        intro U a e
        change ((tensorHomEquiv A E W).symm (f ≫ g)).app U _ =
          ((tensorHomEquiv B E W).symm g).app U
            ((tensorMap f (𝟙 E)).app U (tensorSection A E U a e))
        rw [tensorMap_section, tensorHomEquiv_symm_app, tensorHomEquiv_symm_app]
        rfl
      homEquiv_naturality_right := by
        intro A W Z f g
        apply (tensorHomEquiv A E Z).symm.injective
        refine ((tensorHomEquiv A E Z).symm_apply_apply (f ≫ g)).trans ?_
        apply tensor_hom_ext
        intro U a e
        rw [tensorHomEquiv_symm_app]
        let h := (tensorHomEquiv A E W) f
        let b : HomOn E W U := (homPresheafIso E W).inv.app (op U) (h.app U a)
        have h₁ : (homToSheaf E W).app (op U) b = h.app U a :=
          homToSheaf_fromSheaf E W U _
        have h₂ := tensorHomEquiv_symm_app h U a e
        have eh : (tensorHomEquiv A E W).symm h = f :=
          (tensorHomEquiv A E W).symm_apply_apply f
        rw [eh] at h₂
        change g.app U (f.app U (tensorSection A E U a e)) =
          (show HomOn E Z U from (homPresheafIso E Z).inv.app (op U)
            ((mapInternalHom (𝟙 E) g).app U (h.app U a))).val.apply (Over.mk (𝟙 U)) e
        rw [← h₁, mapInternalHom_section, homFromSheaf_toSheaf]
        exact congrArg (fun z : Section W U ↦ g.app U z) h₂ }

private instance (E : X.Modules) : (internalHomFunctor E).IsRightAdjoint :=
  (tensorHomAdj E).isRightAdjoint

set_option backward.isDefEq.respectTransparency false in
private def scalarHomOn (E W : X.Modules) (U : X.Opens)
    (a : HomOn E (unit X) U) (w : Section W U) : HomOn E W U :=
  ⟨a.val ≫ (homOnFromSection W U w).val, fun V r s ↦ by
    change (homOnFromSection W U w).val.apply V (a.val.apply V (r • s)) =
      r • (homOnFromSection W U w).val.apply V (a.val.apply V s)
    rw [a.map_smul, HomOn.map_smul]⟩

private lemma scalarHomOn_apply (E W : X.Modules) (U : X.Opens)
    (a : HomOn E (unit X) U) (w : Section W U) (V : Over U) (s : Section E V.left) :
    (scalarHomOn E W U a w).val.apply V s =
      (show Γ(X, V.left) from a.val.apply V s) • restrictSection V.hom w := rfl

set_option backward.isDefEq.respectTransparency false in
private def scalarHomAt (E W : X.Modules) (U : X.Opensᵒᵖ) :
    (homPresheaf E (unit X)).obj U →ₗ[Γ(X, U.unop)]
      W.val.obj U →ₗ[Γ(X, U.unop)] (homPresheaf E W).obj U where
  toFun a :=
    { toFun := scalarHomOn E W U.unop a
      map_add' w w' := localHom_ext fun V s ↦ by
        simp only [scalarHomOn_apply, restrictSection, map_add, smul_add]
        rfl
      map_smul' r w := localHom_ext fun V s ↦ by
        change (scalarHomOn E W U.unop a (r • w)).val.apply V s =
          X.presheaf.map V.hom.op r • (scalarHomOn E W U.unop a w).val.apply V s
        rw [scalarHomOn_apply, scalarHomOn_apply]
        let c : Γ(X, V.left) := a.val.apply V s
        change c • restrictSection V.hom (r • w) =
          X.presheaf.map V.hom.op r • (c • restrictSection V.hom w)
        have he : restrictSection V.hom (r • w) =
            X.presheaf.map V.hom.op r • restrictSection V.hom w := W.map_smul _ _ _
        rw [he, smul_comm c] }
  map_add' a b := LinearMap.ext fun w ↦ localHom_ext fun V s ↦ by
    let c : Γ(X, V.left) := a.val.apply V s
    let d : Γ(X, V.left) := b.val.apply V s
    change (c + d) • restrictSection V.hom w =
      c • restrictSection V.hom w + d • restrictSection V.hom w
    exact add_smul c d _
  map_smul' r a := LinearMap.ext fun w ↦ localHom_ext fun V s ↦ by
    let c : Γ(X, V.left) := a.val.apply V s
    let r' : Γ(X, V.left) := X.presheaf.map V.hom.op r
    change (r' * c) • restrictSection V.hom w = r' • (c • restrictSection V.hom w)
    exact mul_smul _ _ _

set_option backward.isDefEq.respectTransparency false in
private def dualTensorPresheaf (E W : X.Modules) :
    (homPresheaf E (unit X) ⊗ W.val) ⟶ homPresheaf E W :=
  tensorPresheafDesc (scalarHomAt E W) (by
    intro U V i a w
    apply localHom_ext
    intro T s
    change (scalarHomOn E W U.unop a w).val.apply ((Over.map i.unop).obj T) s =
      (scalarHomOn E W V.unop ((show HomOn E (unit X) U.unop from a).restrict i.unop)
        (W.val.map i w)).val.apply T s
    rw [scalarHomOn_apply, scalarHomOn_apply]
    let c : Γ(X, T.left) := a.val.apply ((Over.map i.unop).obj T) s
    change c • restrictSection (T.hom ≫ i.unop) w =
      c • restrictSection T.hom (restrictSection i.unop w)
    exact congrArg (fun z : Section W T.left ↦ c • z)
      (LineBundles.restrictSection_comp T.hom i.unop (M := W) w).symm)

/-- The canonical map from the dual tensor to internal Hom. -/
def dualTensorHom (E W : X.Modules) : tensor (dual E) W ⟶ internalHom E W :=
  (assocSheaf X).map
    (MonoidalCategory.tensorHom (C := X.PresheafOfModules) (homPresheafIso E (unit X)).inv (𝟙 W.val) ≫ dualTensorPresheaf E W)

set_option backward.isDefEq.respectTransparency false in
private lemma dualTensorHom_app (E W : X.Modules) (U : X.Opens)
    (a : HomOn E (unit X) U) (w : Section W U) :
    (dualTensorHom E W).app U
        (tensorSection (dual E) W U ((homToSheaf E (unit X)).app (op U) a) w) =
      (homToSheaf E W).app (op U) (scalarHomOn E W U a w) := by
  let f := MonoidalCategory.tensorHom (C := X.PresheafOfModules) (homPresheafIso E (unit X)).inv (𝟙 W.val) ≫ dualTensorPresheaf E W
  have h := (assocAdj X).unit.naturality f
  have h' := (congr($(h).app (op U) ((homToSheaf E (unit X)).app (op U) a ⊗ₜ[Γ(X,U)] w))).symm
  refine h'.trans ?_
  change (homToSheaf E W).app (op U) (scalarHomOn E W U
    ((homPresheafIso E (unit X)).inv.app (op U) ((homToSheaf E (unit X)).app (op U) a)) w) = _
  rw [homFromSheaf_toSheaf]

theorem dualTensorHom_isComparison (E W : X.Modules) :
    IsDualTensorComparison E W (dualTensorHom E W) :=
  fun U a w ↦ ⟨_, dualTensorHom_app E W U a w, scalarHomOn_apply E W U a w⟩

set_option backward.isDefEq.respectTransparency false in
private lemma scalarHomOn_natural {E E' W W' : X.Modules} (f : E' ⟶ E) (g : W ⟶ W')
    (U : X.Opens) (a : HomOn E (unit X) U) (w : Section W U) :
    scalarHomOn E' W' U (mapLocalHom f (𝟙 (unit X)) a) (g.app U w) =
      mapLocalHom f g (scalarHomOn E W U a w) := by
  apply localHom_ext
  intro V s
  let c : Γ(X, V.left) := a.val.apply V (f.app V.left s)
  change c • restrictSection V.hom (g.app U w) =
    g.app V.left (c • restrictSection V.hom w)
  rw [g.app_smul]
  exact congrArg (fun z : Section W' V.left ↦ c • z)
    (PresheafOfModules.naturality_apply g.val V.hom.op w).symm

set_option backward.isDefEq.respectTransparency false in
theorem dualTensorHom_natural {E E' W W' : X.Modules} (f : E' ⟶ E) (g : W ⟶ W') :
    mapTensor (mapInternalHom f (𝟙 (unit X))) g ≫ dualTensorHom E' W' =
      dualTensorHom E W ≫ mapInternalHom f g := by
  apply tensor_hom_ext
  intro U a w
  let b : HomOn E (unit X) U := (homPresheafIso E (unit X)).inv.app (op U) a
  have ha : (homToSheaf E (unit X)).app (op U) b = a := homToSheaf_fromSheaf E (unit X) U a
  let c := mapLocalHom f (𝟙 (unit X)) b
  have hb := mapInternalHom_section f (𝟙 (unit X)) U b
  have hc := tensorMap_section (mapInternalHom f (𝟙 (unit X))) g U a w
  change (dualTensorHom E' W').app U
    ((tensorMap (mapInternalHom f (𝟙 (unit X))) g).app U
      (tensorSection (dual E) W U a w)) =
    (mapInternalHom f g).app U ((dualTensorHom E W).app U (tensorSection (dual E) W U a w))
  have hd : (tensorMap (mapInternalHom f (𝟙 (unit X))) g).app U
      (tensorSection (dual E) W U a w) =
      tensorSection (dual E') W' U ((homToSheaf E' (unit X)).app (op U) c) (g.app U w) :=
    hc.trans (congrArg (fun z ↦ tensorSection (dual E') W' U z (g.app U w))
      ((congrArg ((mapInternalHom f (𝟙 (unit X))).app U) ha.symm).trans hb))
  rw [hd, dualTensorHom_app E' W' U c, scalarHomOn_natural f g U b w]
  exact (mapInternalHom_section f g U (scalarHomOn E W U b w)).symm.trans
    (congrArg ((mapInternalHom f g).app U)
      ((dualTensorHom_app E W U b w).symm.trans
        (congrArg (fun z ↦ (dualTensorHom E W).app U (tensorSection (dual E) W U z w)) ha)))

private lemma restrictSection_id {W : X.Modules} (U : X.Opens) (s : Section W U) :
    restrictSection (𝟙 U) s = s := by
  change W.presheaf.map (𝟙 (op U)) s = s
  simp

section Frames

attribute [local instance] Classical.propDecidable

/-- The injections and projections of a finite free frame. -/
private structure Frame (I : Type u) [Fintype I] (E : X.Modules) where
  gen : I → (unit X ⟶ E)
  coord : I → (E ⟶ unit X)
  gen_coord : ∀ i j, gen i ≫ coord j = if i = j then 𝟙 (unit X) else 0
  total : ∑ i, coord i ≫ gen i = 𝟙 E

private abbrev freeSheaf (X : Scheme.{u}) (I : Type u) : X.Modules :=
  SheafOfModules.free I

private abbrev freeInj {I : Type u} (i : I) : unit X ⟶ freeSheaf X I :=
  SheafOfModules.ιFree i

private noncomputable def freeProj {I : Type u} (j : I) :
    freeSheaf X I ⟶ unit X := by
  classical
  exact Sigma.desc (f := fun _ : I ↦ unit X) (fun i ↦ if i = j then 𝟙 (unit X) else 0)

private lemma freeInj_comp_freeProj {I : Type u} (i j : I) :
    freeInj (X := X) i ≫ freeProj j = if i = j then 𝟙 (unit X) else 0 := by
  classical
  exact Sigma.ι_comp_desc (f := fun _ : I ↦ unit X) _ _

private def freeFrame (X : Scheme.{u}) (I : Type u) [Fintype I] :
    Frame I (freeSheaf X I) where
  gen := freeInj
  coord := freeProj
  gen_coord := freeInj_comp_freeProj
  total := by
    classical
    apply Sigma.hom_ext (f := fun _ : I ↦ unit X)
    intro i
    change freeInj i ≫ ∑ j : I, freeProj j ≫ freeInj j = freeInj i ≫ 𝟙 _
    simp [Preadditive.comp_sum, ← Category.assoc, freeInj_comp_freeProj, ite_comp]

private def Frame.ofIso {I : Type u} [Fintype I] {E F : X.Modules}
    (p : Frame I F) (e : E ≅ F) : Frame I E where
  gen i := p.gen i ≫ e.inv
  coord i := e.hom ≫ p.coord i
  gen_coord i j := by
    classical
    simpa [Category.assoc] using p.gen_coord i j
  total := by
    calc
      _ = e.hom ≫ (∑ i, p.coord i ≫ p.gen i) ≫ e.inv := by
        rw [Preadditive.sum_comp, Preadditive.comp_sum]
        simp only [Category.assoc]
      _ = 𝟙 E := by rw [p.total]; simp

private def sectionLinearMap {E W : X.Modules} (a : E ⟶ W) (U : X.Opens) :
    Section E U →ₗ[Γ(X, U)] Section W U :=
  (a.val.app (op U)).hom

private abbrev frameVector {I : Type u} [Fintype I] {E : X.Modules} (p : Frame I E)
    (U : X.Opens) (i : I) : Section E U :=
  (p.gen i).app U (1 : Γ(X, U))

private abbrev frameCoord {I : Type u} [Fintype I] {E : X.Modules} (p : Frame I E)
    (U : X.Opens) (i : I) : Section E U →ₗ[Γ(X, U)] Γ(X, U) :=
  sectionLinearMap (p.coord i) U

private lemma frameCoord_vector {I : Type u} [Fintype I] {E : X.Modules} (p : Frame I E)
    (U : X.Opens) (i j : I) :
    frameCoord p U j (frameVector p U i) = if i = j then (1 : Γ(X, U)) else 0 := by
  classical
  have h := congr($(p.gen_coord i j).app U (1 : Γ(X, U)))
  split_ifs at h ⊢ <;> exact h

set_option backward.isDefEq.respectTransparency false in
private lemma frame_sum_vectors {I : Type u} [Fintype I] {E : X.Modules} (p : Frame I E)
    (U : X.Opens) (s : Section E U) :
    (∑ i, frameCoord p U i s • frameVector p U i) = s := by
  letI : (Scheme.Modules.toPresheafOfModules X).Additive :=
    inferInstanceAs (SheafOfModules.forget X.ringCatSheaf).Additive
  let F := Scheme.Modules.toPresheafOfModules X ⋙ PresheafOfModules.evaluation X.ringCatSheaf.obj (op U)
  have h := congrArg F.map p.total
  rw [F.map_sum, F.map_id] at h
  have h' := congr($(h).hom s)
  simp only [ModuleCat.hom_sum, LinearMap.sum_apply] at h'
  refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans h'
  have hsmul := (p.gen i).app_smul (U := U) (frameCoord p U i s) (1 : Γ(X,U))
  change (p.gen i).app U (frameCoord p U i s * (1 : Γ(X,U))) = _ at hsmul
  rw [mul_one] at hsmul
  exact hsmul.symm

set_option backward.isDefEq.respectTransparency false in
private def frameEquiv {I : Type u} [Fintype I] {E : X.Modules} (p : Frame I E)
    (U : X.Opens) : Section E U ≃ₗ[Γ(X, U)] (I → Γ(X, U)) :=
  LinearEquiv.ofBijective (LinearMap.pi (frameCoord p U))
    ⟨fun s t h ↦ by
      rw [← frame_sum_vectors p U s, ← frame_sum_vectors p U t]
      exact Finset.sum_congr rfl fun i _ ↦ congrArg (fun r : Γ(X, U) ↦ r • frameVector p U i)
        (congrFun h i),
    fun r ↦ by
      classical
      refine ⟨∑ i, r i • frameVector p U i, ?_⟩
      funext j
      change frameCoord p U j (∑ i, r i • frameVector p U i) = r j
      simp only [map_sum, map_smul, frameCoord_vector]
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        simp [hij]
      · simp⟩

set_option backward.isDefEq.respectTransparency false in
private def frameBasis {I : Type u} [Fintype I] {E : X.Modules} (p : Frame I E)
    (U : X.Opens) : Module.Basis I Γ(X, U) (Section E U) :=
  Module.Basis.ofEquivFun (frameEquiv p U)

private def frameHomEval {I : Type u} [Fintype I] {E : X.Modules} (p : Frame I E)
    (W : X.Modules) (U : X.Opens) :
    HomOn E W U →ₗ[Γ(X, U)] (I → Section W U) where
  toFun a i := a.val.apply (Over.mk (𝟙 U)) (frameVector p U i)
  map_add' _ _ := rfl
  map_smul' r a := by
    funext i
    let s : Section W U := a.val.apply (Over.mk (𝟙 U)) (frameVector p U i)
    change (X.presheaf.map (𝟙 _) r : Γ(X, U)) • s = r • s
    rw [CategoryTheory.Functor.map_id]
    rfl

set_option backward.isDefEq.respectTransparency false in
private lemma frameHom_formula {I : Type u} [Fintype I] {E : X.Modules} (p : Frame I E)
    (W : X.Modules) (U : X.Opens) (a : HomOn E W U) (V : Over U) (s : Section E V.left) :
    a.val.apply V s = ∑ i, frameCoord p V.left i s • restrictSection V.hom (frameHomEval p W U a i) := by
  conv_lhs => rw [← frame_sum_vectors p V.left s]
  change (ConcreteCategory.hom (C := Ab) (a.val.app (op V))) _ = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [show (ConcreteCategory.hom (C := Ab) (a.val.app (op V)))
      (frameCoord p V.left i s • frameVector p V.left i) =
      frameCoord p V.left i s • a.val.apply V (frameVector p V.left i) from a.map_smul _ _ _]
  congr 1
  let j : V ⟶ Over.mk (𝟙 U) := Over.homMk V.hom
  have h := congr($(a.val.naturality j.op) (frameVector p U i))
  have hg : restrictSection V.hom (frameVector p U i) = frameVector p V.left i := by
    have hn := PresheafOfModules.naturality_apply (p.gen i).val V.hom.op (1 : Γ(X, U))
    change (p.gen i).app V.left (X.presheaf.map V.hom.op (1 : Γ(X, U))) =
      restrictSection V.hom (frameVector p U i) at hn
    rw [map_one] at hn
    exact hn.symm
  change a.val.apply V (restrictSection V.hom (frameVector p U i)) = _ at h
  rw [hg] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
private lemma frameHomEval_bijective {I : Type u} [Fintype I] {E : X.Modules} (p : Frame I E)
    (W : X.Modules) (U : X.Opens) : Function.Bijective (frameHomEval p W U) := by
  classical
  constructor
  · intro a b h
    apply localHom_ext
    intro V s
    rw [frameHom_formula p W U a, frameHom_formula p W U b, h]
  · intro w
    let a : HomOn E W U := ∑ i, mapLocalHom (p.coord i) (𝟙 W) (homOnFromSection W U (w i))
    refine ⟨a, ?_⟩
    funext j
    dsimp only [a]
    rw [map_sum, Finset.sum_apply]
    have he (i : I) : frameHomEval p W U
        (mapLocalHom (p.coord i) (𝟙 W) (homOnFromSection W U (w i))) j =
        (if j = i then (1 : Γ(X, U)) else 0) • w i := by
      change frameCoord p U i (frameVector p U j) •
        restrictSection (𝟙 U) (w i) = _
      rw [frameCoord_vector, restrictSection_id]
    simp_rw [he]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [Ne.symm hij]
    · simp

private def localHomLinear {E W : X.Modules} (U : X.Opens) :
    HomOn E W U →ₗ[Γ(X, U)] (Section E U →ₗ[Γ(X, U)] Section W U) where
  toFun a :=
    { toFun := a.val.apply (Over.mk (𝟙 U))
      map_add' := (ConcreteCategory.hom (C := Ab) (a.val.app (op (Over.mk (𝟙 U))))).map_add
      map_smul' := a.map_smul (Over.mk (𝟙 U)) }
  map_add' a b := LinearMap.ext fun _ ↦ rfl
  map_smul' r a := LinearMap.ext fun s ↦ by
    let w : Section W U := a.val.apply (Over.mk (𝟙 U)) s
    change (X.presheaf.map (𝟙 _) r : Γ(X, U)) • w = r • w
    rw [CategoryTheory.Functor.map_id]
    rfl

set_option backward.isDefEq.respectTransparency false in
private def frameLocalHomEquiv {I : Type u} [Fintype I] {E : X.Modules} (p : Frame I E)
    (W : X.Modules) (U : X.Opens) :
    HomOn E W U ≃ₗ[Γ(X, U)] (Section E U →ₗ[Γ(X, U)] Section W U) :=
  LinearEquiv.ofBijective (localHomLinear U)
    ⟨fun a b h ↦ (frameHomEval_bijective p W U).1
      (funext fun i ↦ LinearMap.congr_fun h (frameVector p U i)),
    fun l ↦ by
      obtain ⟨a, ha⟩ := (frameHomEval_bijective p W U).2 (fun i ↦ l (frameVector p U i))
      refine ⟨a, LinearMap.ext fun s ↦ ?_⟩
      have h (i : I) : localHomLinear U a (frameVector p U i) = l (frameVector p U i) :=
        congrFun ha i
      rw [← frame_sum_vectors p U s, map_sum, map_sum]
      simp only [map_smul, h]⟩

set_option backward.isDefEq.respectTransparency false in
private lemma dualTensorPresheaf_isIso_of_frame {I : Type u} [Fintype I] {E : X.Modules}
    (p : Frame I E) (W : X.Modules) : IsIso (dualTensorPresheaf E W) := by
  classical
  let F := dualTensorPresheaf E W
  haveI h (U : X.Opensᵒᵖ) : IsIso (F.app U) := by
    let V := U.unop
    let φ := frameLocalHomEquiv p (unit X) V
    let ψ := frameLocalHomEquiv p W V
    let e := (TensorProduct.congr φ (LinearEquiv.refl (Γ(X, V)) (Section W V))).trans
      ((_root_.dualTensorHomEquivOfBasis (N := Section W V) (frameBasis p V)).trans ψ.symm)
    apply (ConcreteCategory.isIso_iff_bijective _).2
    have he : (F.app U).hom = e.toLinearMap := by
      apply TensorProduct.ext'
      intro a w
      apply ψ.injective
      change ψ (scalarHomOn E W V a w) =
        ψ (ψ.symm ((_root_.dualTensorHomEquivOfBasis (N := Section W V) (frameBasis p V))
          (φ a ⊗ₜ[Γ(X,V)] w)))
      rw [LinearEquiv.apply_symm_apply]
      ext s
      let r : Γ(X, V) := localHomLinear V a s
      let w' : Section W V := w
      change (scalarHomOn E W V a w').val.apply (Over.mk (𝟙 V)) s = r • w' 
      exact congrArg (fun z : Section W V ↦ r • z) (restrictSection_id V w')
    change Function.Bijective (F.app U).hom
    rw [he]
    exact e.bijective
  exact (PresheafOfModules.isoMk (fun U ↦ asIso (F.app U)) (fun _ _ i ↦ F.naturality i)).isIso_hom

set_option backward.isDefEq.respectTransparency false in
private lemma restrictDualTensorPresheaf_isIso (f : X ⟶ Y) [IsOpenImmersion f]
    {E : Y.Modules} (W : Y.Modules) {I : Type u} [Fintype I] (p : Frame I (E.restrict f)) :
    IsIso ((restrictPresheaf f).map (dualTensorPresheaf E W)) := by
  let P := homPresheaf E (unit Y)
  let Q := W.val
  let α := restrictPresheafTensorIso f P Q
  let β := restrictHomPresheafIso f E W
  let γ := (restrictHomPresheafIso f E (unit Y)) ≪≫
    homPresheafCongr (Iso.refl (E.restrict f)) (Scheme.Modules.restrictUnitIso f)
  let δ := MonoidalCategory.tensorIso (C := X.PresheafOfModules) γ (Iso.refl (W.restrict f).val)
  have h : α.hom ≫ (restrictPresheaf f).map (dualTensorPresheaf E W) ≫ β.hom =
      δ.hom ≫ dualTensorPresheaf (E.restrict f) (W.restrict f) := by
    apply PresheafOfModules.hom_ext
    intro U
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro a w
    apply localHom_ext
    intro V s
    let T := (Over.post (X := U.unop) f.opensFunctor).obj V
    let r : Γ(Y, f ''ᵁ V.left) := (show HomOn E (unit Y) (f ''ᵁ U.unop) from a).val.apply T s
    let z : Section W (f ''ᵁ V.left) := restrictSection T.hom w
    change r • z = (f.appIso V.left).inv ((f.appIso V.left).hom r) • z
    rw [← ConcreteCategory.comp_apply, Iso.hom_inv_id]
    rfl
  have hi := dualTensorPresheaf_isIso_of_frame p (W.restrict f)
  rw [← isIso_comp_right_iff _ β.hom, ← isIso_comp_left_iff α.hom, h]
  infer_instance

set_option backward.isDefEq.respectTransparency false in
private lemma dualTensorHom_isIso_of_presheaf (E W : X.Modules)
    [IsIso (dualTensorPresheaf E W)] : IsIso (dualTensorHom E W) := by
  unfold dualTensorHom
  infer_instance

set_option backward.isDefEq.respectTransparency false in
theorem dualTensorHom_isIso (E W : X.Modules) (hE : IsFiniteLocallyFree E) :
    IsIso (dualTensorHom E W) := by
  apply isIso_of_locally_app
  intro x
  obtain ⟨U, hx, n, ⟨e⟩⟩ := hE x
  let f := U.ι
  have hp := restrictDualTensorPresheaf_isIso f W
    ((freeFrame U.toScheme (ULift.{u} (Fin n))).ofIso e)
  have hα := restrict_associated_map_isIso f (dualTensorPresheaf E W)
  have hβ : IsIso ((Scheme.Modules.restrictFunctor f).map
      ((assocSheaf X).map (MonoidalCategory.tensorHom (C := X.PresheafOfModules)
        (homPresheafIso E (unit X)).inv (𝟙 W.val)))) := by infer_instance
  have h : IsIso ((Scheme.Modules.restrictFunctor f).map (dualTensorHom E W)) := by
    unfold dualTensorHom
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
    infer_instance
  exact ⟨U, hx, fun _ hV ↦ isIso_app_of_restrictIso _ hV h⟩

/-- The canonical comparison as an isomorphism for finite locally free source. -/
def dualTensorIso (E W : X.Modules) (hE : IsFiniteLocallyFree E) :
    tensor (dual E) W ≅ internalHom E W :=
  haveI := dualTensorHom_isIso E W hE
  asIso (dualTensorHom E W)

theorem dualTensorComparison : DualTensorComparison :=
  fun _ ↦ ⟨dualTensorHom, dualTensorHom_isComparison, dualTensorHom_isIso, dualTensorHom_natural⟩

private def unitFrame (X : Scheme.{u}) : Frame PUnit.{u + 1} (unit X) where
  gen _ := 𝟙 _
  coord _ := 𝟙 _
  gen_coord i j := by simp [Subsingleton.elim i j]
  total := by simp

theorem rankOneComparison : RankOneComparison := by
  intro X W
  haveI := dualTensorPresheaf_isIso_of_frame (unitFrame X) W
  exact ⟨dualTensorHom (unit X) W, dualTensorHom_isComparison _ _, dualTensorHom_isIso_of_presheaf _ _⟩

end Frames

section FrameProducts

private def frameEvaluation {E : X.Modules} (v : unit X ⟶ E) (W : X.Modules) :
    internalHom E W ⟶ W :=
  (Scheme.Modules.fullyFaithfulToPresheafOfModules (X := X)).preimage
    ((homPresheafIso E W).inv ≫ mapHomPresheaf v (𝟙 W) ≫ (homPresheafUnitIso W).hom)

set_option backward.isDefEq.respectTransparency false in
private lemma frameEvaluation_app {E : X.Modules} (v : unit X ⟶ E) (W : X.Modules)
    (U : X.Opens) (a : HomOn E W U) :
    (frameEvaluation v W).app U ((homToSheaf E W).app (op U) a) =
      a.val.apply (Over.mk (𝟙 U)) (v.app U (1 : Γ(X, U))) := by
  have h := (Scheme.Modules.fullyFaithfulToPresheafOfModules (X := X)).map_preimage
    (X := internalHom E W) (Y := W)
    ((homPresheafIso E W).inv ≫ mapHomPresheaf v (𝟙 W) ≫ (homPresheafUnitIso W).hom)
  have h' := congr($(h).app (op U) ((homToSheaf E W).app (op U) a))
  refine h'.trans ?_
  change (show HomOn E W U from (homPresheafIso E W).inv.app (op U)
      ((homToSheaf E W).app (op U) a)).val.apply (Over.mk (𝟙 U)) (v.app U (1 : Γ(X, U))) = _
  rw [homFromSheaf_toSheaf]

set_option backward.isDefEq.respectTransparency false in
private lemma frameEvaluation_natural {E : X.Modules} (v : unit X ⟶ E)
    {W W' : X.Modules} (g : W ⟶ W') :
    (internalHomFunctor E).map g ≫ frameEvaluation v W' = frameEvaluation v W ≫ g := by
  apply Scheme.Modules.hom_ext
  intro U
  apply AddCommGrpCat.ext
  intro a
  let b : HomOn E W U := (homPresheafIso E W).inv.app (op U) a
  have hb : (homToSheaf E W).app (op U) b = a := homToSheaf_fromSheaf E W U a
  change (frameEvaluation v W').app U ((mapInternalHom (𝟙 E) g).app U a) =
    g.app U ((frameEvaluation v W).app U a)
  rw [← hb, mapInternalHom_section, frameEvaluation_app, frameEvaluation_app]
  rfl

set_option backward.isDefEq.respectTransparency false in
private def frameProductIso {I : Type u} [Fintype I] {E : X.Modules}
    (p : Frame I E) (W : X.Modules) :
    internalHom E W ≅ finitePower I W := by
  let η : internalHom E W ⟶ finitePower I W := Pi.lift (fun i ↦ frameEvaluation (p.gen i) W)
  have he (i : I) : η ≫ Pi.π (fun _ : I ↦ W) i = frameEvaluation (p.gen i) W := Pi.lift_comp_π _ _
  haveI h : IsIso η := by
    apply (Scheme.Modules.Hom.isIso_iff_isIso_app).2
    intro U
    apply (ConcreteCategory.isIso_iff_bijective _).2
    let G := PresheafOfModules.evaluation X.ringCatSheaf.obj (op U)
    let F := Scheme.Modules.toPresheafOfModules X ⋙ G ⋙ forget (ModuleCat Γ(X,U))
    haveI : PreservesLimits F := comp_preservesLimits _ _
    let e₀ := PreservesProduct.iso F (fun _ : I ↦ W)
    let e₁ := Types.productIso (fun _ : I ↦ Section W U)
    let e := e₀ ≪≫ e₁
    have hb : Function.Bijective e.hom := ConcreteCategory.bijective_of_isIso _
    have hk : e.hom ∘ (η.app U) = fun a ↦ frameHomEval p W U
        ((homPresheafIso E W).inv.app (op U) a) := by
      funext a i
      have hp := Types.productIso_hom_comp_eval (fun _ : I ↦ Section W U) i
      change ((e₁.hom) (e₀.hom (η.app U a))) i = _
      have hp' := congr($(hp) (e₀.hom (η.app U a)))
      refine hp'.trans ?_
      have hproj : e₀.hom ≫ Pi.π (fun _ : I ↦ F.obj W) i = F.map (Pi.π (fun _ : I ↦ W) i) :=
        piComparison_comp_π F _ i
      have hproj' := congr($(hproj) (η.app U a))
      refine hproj'.trans ?_
      change (Pi.π (fun _ : I ↦ W) i).app U (η.app U a) = _
      have hi := congr($(he i).app U a)
      refine hi.trans ?_
      rw [← homToSheaf_fromSheaf E W U a, frameEvaluation_app]
      rw [homFromSheaf_toSheaf]
      rfl
    have hβ : Function.Bijective ((homPresheafIso E W).inv.app (op U)) :=
      ConcreteCategory.bijective_of_isIso (G.mapIso (homPresheafIso E W).symm).hom
    exact (hb.of_comp_iff' _).mp (hk ▸ (frameHomEval_bijective p W U).comp hβ)
  exact asIso η

set_option backward.isDefEq.respectTransparency false in
private lemma frameProductIso_hom_π {I : Type u} [Fintype I] {E : X.Modules}
    (p : Frame I E) (W : X.Modules) (i : I) :
    (frameProductIso p W).hom ≫ Pi.π (fun _ : I ↦ W) i = frameEvaluation (p.gen i) W :=
  Pi.lift_comp_π _ _

theorem freeFrameComparison : FreeFrameComparison.{u} := by
  intro X n
  let I := ULift.{u} (Fin n)
  let p := freeFrame X I
  refine ⟨frameProductIso p, ?_, ?_⟩
  · intro W W' g i
    exact (congrArg (fun k ↦ (internalHomFunctor (freeSheaf X I)).map g ≫ k)
        (frameProductIso_hom_π p W' i)).trans
      ((frameEvaluation_natural (p.gen i) g).trans
        ((congrArg (fun k ↦ k ≫ g) (frameProductIso_hom_π p W i)).symm.trans
          (Category.assoc _ _ _)))
  · intro W i U a
    exact (congr($(frameProductIso_hom_π p W i).app U ((homToSheaf (freeSheaf X I) W).app (op U) a))).trans
      (frameEvaluation_app (freeInj i) W U a)

end FrameProducts

set_option backward.isDefEq.respectTransparency false in
private lemma tensorSymmetry_app (A B : X.Modules) (U : X.Opens) (a : Section A U) (b : Section B U) :
    (LineBundles.tensorSymmetry A B).hom.app U (tensorSection A B U a b) =
      tensorSection B A U b a := by
  letI := PresheafOfModulesOfCommRing.symmetricCategory (R := X.presheaf)
  let c := (BraidedCategory.braiding (C := PresheafOfModulesOfCommRing X.presheaf) A.val B.val).hom
  have h := (assocAdj X).unit.naturality c
  exact (congr($(h).app (op U) (a ⊗ₜ[Γ(X,U)] b))).symm

set_option backward.isDefEq.respectTransparency false in
private lemma tensorSymmetry_natural {A B C D : X.Modules} (f : A ⟶ C) (g : B ⟶ D) :
    tensorMap f g ≫ (LineBundles.tensorSymmetry C D).hom =
      (LineBundles.tensorSymmetry A B).hom ≫ tensorMap g f := by
  apply tensor_hom_ext
  intro U a b
  change (LineBundles.tensorSymmetry C D).hom.app U ((tensorMap f g).app U _) =
    (tensorMap g f).app U ((LineBundles.tensorSymmetry A B).hom.app U _)
  exact ((congrArg ((LineBundles.tensorSymmetry C D).hom.app U)
    (tensorMap_section f g U a b)).trans
      (tensorSymmetry_app C D U (f.app U a) (g.app U b))).trans
      (((congrArg ((tensorMap g f).app U) (tensorSymmetry_app A B U a b)).trans
        (tensorMap_section g f U b a)).symm)

set_option backward.isDefEq.respectTransparency false in
private def tensorDualFunctorIso (E : X.Modules) (hE : IsFiniteLocallyFree E) :
    tensorRight (dual E) ≅ internalHomFunctor E :=
  NatIso.ofComponents
    (fun W ↦ LineBundles.tensorSymmetry W (dual E) ≪≫ dualTensorIso E W hE) (by
      intro W W' g
      change tensorMap g (𝟙 _) ≫ (LineBundles.tensorSymmetry W' (dual E)).hom ≫ dualTensorHom E W' =
        ((LineBundles.tensorSymmetry W (dual E)).hom ≫ dualTensorHom E W) ≫ mapInternalHom (𝟙 E) g
      rw [← Category.assoc, tensorSymmetry_natural, Category.assoc, Category.assoc]
      have h := dualTensorHom_natural (𝟙 E) g
      rw [mapInternalHom_id] at h
      exact congrArg (fun v ↦ (LineBundles.tensorSymmetry W (dual E)).hom ≫ v) h)

theorem internalHom_exact : InternalHomExact := by
  intro X E hE
  haveI := ((tensorHomAdj (dual E)).ofNatIsoLeft (tensorDualFunctorIso E hE)).isLeftAdjoint
  haveI : PreservesFiniteLimits (internalHomFunctor E) := inferInstance
  exact ⟨CategoryTheory.Functor.additive_of_preserves_binary_products _, inferInstance, inferInstance⟩

set_option backward.isDefEq.respectTransparency false in
private lemma mono_of_restrict_mono {M N : X.Modules} (a : M ⟶ N)
    (h : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ Mono ((Scheme.Modules.restrictFunctor U.ι).map a)) :
    Mono a := by
  let G : X.Modules ⥤ TopCat.Sheaf Ab X := SheafOfModules.toSheaf _
  haveI : G.Faithful := inferInstanceAs (SheafOfModules.toSheaf X.ringCatSheaf).Faithful
  apply G.mono_of_mono_map
  rw [TopCat.Presheaf.mono_iff_stalk_mono]
  intro x
  obtain ⟨U, hx, hU⟩ := h x
  let y : U.toScheme := ⟨x, hx⟩
  let e := Scheme.Modules.restrictStalkNatIso U.ι y
  let a' := (Scheme.Modules.restrictFunctor U.ι).map a
  let F : U.toScheme.Modules ⥤ TopCat.Sheaf Ab U.toScheme := SheafOfModules.toSheaf _
  haveI : PreservesFiniteLimits F :=
    inferInstanceAs (PreservesFiniteLimits (SheafOfModules.toSheaf U.toScheme.ringCatSheaf))
  haveI : Mono (F.map a') := CategoryTheory.Functor.map_mono F a'
  haveI hi : Mono ((Scheme.Modules.restrictFunctor U.ι ⋙ Scheme.Modules.toPresheaf U.toScheme ⋙
      TopCat.Presheaf.stalkFunctor Ab.{u} y).map a) :=
    TopCat.Presheaf.stalk_mono_of_mono (F.map a') y
  change Mono ((Scheme.Modules.toPresheaf X ⋙
    TopCat.Presheaf.stalkFunctor Ab.{u} (U.ι y)).map a)
  have he := e.hom.naturality a
  have hh : (Scheme.Modules.toPresheaf X ⋙ TopCat.Presheaf.stalkFunctor Ab.{u} (U.ι y)).map a =
      e.inv.app M ≫ (Scheme.Modules.restrictFunctor U.ι ⋙ Scheme.Modules.toPresheaf U.toScheme ⋙
        TopCat.Presheaf.stalkFunctor Ab.{u} y).map a ≫ e.hom.app N := by
    rw [he, Iso.inv_hom_id_app_assoc]
  rw [hh]
  infer_instance

set_option backward.isDefEq.respectTransparency false in
private lemma tensorPresheaf_mono_of_frame {M N E : X.Modules} (a : M.val ⟶ N.val)
    (ha : ∀ U, Function.Injective (a.app U))
    {I : Type u} [Fintype I] (p : Frame I E) :
    Mono (MonoidalCategory.tensorHom (C := X.PresheafOfModules) a (𝟙 E.val)) := by
  apply PresheafOfModules.mono_of_injective
  intro U
  let R := Γ(X, U.unop)
  let l : Section M U.unop →ₗ[R] Section N U.unop := (a.app U).hom
  letI : Module.Free R (Section E U.unop) := Module.Free.of_basis (frameBasis p U.unop)
  change Function.Injective (l.rTensor (Section E U.unop))
  exact Module.Flat.rTensor_preserves_injective_linearMap l (ha U)

set_option backward.isDefEq.respectTransparency false in
private lemma restrictTensorPresheaf_mono (f : X ⟶ Y) [IsOpenImmersion f] {M N E : Y.Modules}
    (a : M ⟶ N) [Mono a] {I : Type u} [Fintype I] (p : Frame I (E.restrict f)) :
    Mono ((restrictPresheaf f).map
      (MonoidalCategory.tensorHom (C := Y.PresheafOfModules) a.val (𝟙 E.val))) := by
  let R := restrictPresheaf f
  let α := restrictPresheafTensorIso f M.val E.val
  let β := restrictPresheafTensorIso f N.val E.val
  let b : (M.restrict f).val ⟶ (N.restrict f).val := R.map a.val
  let v := MonoidalCategory.tensorHom (C := X.PresheafOfModules) b (𝟙 (E.restrict f).val)
  have ha (U : X.Opensᵒᵖ) : Function.Injective (b.app U) := by
    let a' := (Scheme.Modules.toPresheafOfModules Y).map a
    haveI : Mono a' := CategoryTheory.Functor.map_mono (Scheme.Modules.toPresheafOfModules Y) a
    exact PresheafOfModules.injective_of_mono a' (X := op (f ''ᵁ U.unop))
  haveI : Mono v := tensorPresheaf_mono_of_frame b ha p
  have h : α.hom ≫ R.map (MonoidalCategory.tensorHom (C := Y.PresheafOfModules) a.val (𝟙 E.val)) =
      v ≫ β.hom := by
    apply PresheafOfModules.hom_ext
    intro U
    exact ModuleCat.MonoidalCategory.tensor_ext (fun _ _ ↦ rfl)
  have h' : R.map (MonoidalCategory.tensorHom (C := Y.PresheafOfModules) a.val (𝟙 E.val)) =
      α.inv ≫ v ≫ β.hom := by rw [← h, Iso.inv_hom_id_assoc]
  change Mono (R.map _)
  rw [h']
  infer_instance

set_option backward.isDefEq.respectTransparency false in
private lemma restrictAssociated_map_mono (f : X ⟶ Y) [IsOpenImmersion f]
    {P Q : Y.PresheafOfModules} (a : P ⟶ Q) [Mono ((restrictPresheaf f).map a)] :
    Mono ((Scheme.Modules.restrictFunctor f).map ((assocSheaf Y).map a)) := by
  have h : ((Scheme.Modules.restrictFunctor f).map ((assocSheaf Y).map a)) =
      (restrictAssociatedIso f P).inv ≫ (assocSheaf X).map ((restrictPresheaf f).map a) ≫
        (restrictAssociatedIso f Q).hom := by
    rw [restrictAssociatedIso_naturality, Iso.inv_hom_id_assoc]
  rw [h]
  let F : X.PresheafOfModules ⥤ X.Modules := assocSheaf X
  haveI : PreservesFiniteLimits F := inferInstanceAs
    (PreservesFiniteLimits (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)))
  haveI : Mono ((assocSheaf X).map ((restrictPresheaf f).map a)) :=
    CategoryTheory.Functor.map_mono F _
  exact mono_comp _ _

set_option backward.isDefEq.respectTransparency false in
private lemma tensorRight_preservesMonomorphisms (E : X.Modules) (hE : IsFiniteLocallyFree E) :
    (tensorRight E).PreservesMonomorphisms where
  preserves {A B} a ha := by
    apply mono_of_restrict_mono
    intro x
    obtain ⟨U, hx, n, ⟨e⟩⟩ := hE x
    let p := (freeFrame U.toScheme (ULift.{u} (Fin n))).ofIso e
    have := restrictTensorPresheaf_mono U.ι a p
    exact ⟨U, hx, restrictAssociated_map_mono U.ι
      (MonoidalCategory.tensorHom (C := X.PresheafOfModules) a.val (𝟙 E.val))⟩

theorem internalHom_preservesInjectives : InternalHomPreservesInjectives.{u} := by
  intro X E hE
  have := tensorRight_preservesMonomorphisms E hE
  exact CategoryTheory.Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (tensorHomAdj E)

private abbrev overModules (U : X.Opens) := SheafOfModules.overFunctor X.ringCatSheaf U

set_option backward.isDefEq.respectTransparency false in
theorem finiteLocallyFree_isQuasicoherent : FiniteLocallyFreeIsQuasicoherent.{u} := by
  intro X E hE
  classical
  choose V hx n he using hE
  have hcov : TopologicalSpace.IsOpenCover V := by
    refine top_unique ?_
    intro x _
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hx x⟩
  haveI hlocal (x : X) : ((overModules (V x)).obj E).IsQuasicoherent := by
    obtain ⟨e⟩ := he x
    let O := V x
    let G := (Scheme.Modules.overEquiv O).inverse
    let η : SheafOfModules.unit (X.ringCatSheaf.over O) ≅
        G.obj (SheafOfModules.unit O.toScheme.ringCatSheaf) :=
      (O.sheafOfModulesEquivOverInverseUnit X.ringCatSheaf).symm
    let e₀ := ((Scheme.Modules.overEquiv O).unitIso.app ((overModules O).obj E)) ≪≫
      G.mapIso ((Scheme.Modules.overFunctorEquiv O).app E ≪≫ e) ≪≫
      (SheafOfModules.mapFreeIso G (ULift.{u} (Fin (n x))) η).symm
    exact (SheafOfModules.isQuasicoherent (X.ringCatSheaf.over O)).prop_of_iso e₀.symm inferInstance
  exact SheafOfModules.IsQuasicoherent.of_coversTop E V
    ((_root_.Opens.coversTop_iff X V).mpr hcov)

set_option backward.isDefEq.respectTransparency false in
private lemma exists_affine_frame (E : X.Modules) (hE : IsFiniteLocallyFree E) (x : X) :
    ∃ (U : X.Opens) (_ : x ∈ U) (_ : IsAffineOpen U) (n : ℕ),
      Nonempty (E.restrict U.ι ≅ freeSheaf U.toScheme (ULift.{u} (Fin n))) := by
  obtain ⟨V, hx, n, ⟨e⟩⟩ := hE x
  obtain ⟨(U : X.Opens), hU, hxU, hUV⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens hx
  let j := X.homOfLE hUV
  let H := Scheme.Modules.restrictFunctor j
  have hcomp : U.ι = j ≫ V.ι := by simp [j]
  let er : E.restrict U.ι ≅ H.obj (E.restrict V.ι) :=
    (Scheme.Modules.restrictFunctorCongr hcomp ≪≫ Scheme.Modules.restrictFunctorComp j V.ι).app E
  haveI : PreservesColimitsOfSize.{u, u} H := inferInstanceAs
    (PreservesColimitsOfSize.{u, u} (Scheme.Modules.restrictFunctor j))
  exact ⟨U, hxU, hU, n, ⟨er ≪≫ H.mapIso e ≪≫
    (SheafOfModules.mapFreeIso H (ULift.{u} (Fin n)) (Scheme.Modules.restrictUnitIso j).symm).symm⟩⟩

set_option backward.isDefEq.respectTransparency false in
private def finitePowerPresentationSpec {R : CommRingCat.{u}} {I : Type u} [Finite I]
    (M : (Spec R).Modules) [M.IsQuasicoherent] : (finitePower I M).Presentation := by
  let F := tilde.functor R
  let N := (moduleSpecΓFunctor (R := R)).obj M
  let P : ModuleCat R := ∏ᶜ (fun _ : I ↦ N)
  haveI : F.Additive := inferInstanceAs (tilde.functor R).Additive
  let η : F.obj P ≅ finitePower I M :=
    PreservesProduct.iso F (fun _ : I ↦ N) ≪≫
      Pi.mapIso (fun _ : I ↦ asIso M.fromTildeΓ)
  have p : (F.obj P).Presentation :=
    presentationTilde P Set.univ (by simp) _ (Submodule.span_eq _)
  exact p.ofIsIso η.hom

set_option backward.isDefEq.respectTransparency false in
private def presentationOfRestrictSpec {R : CommRingCat.{u}} (e : X ≅ Spec R)
    {M : X.Modules} (p : (M.restrict e.inv).Presentation) : M.Presentation :=
  let c : (M.restrict e.inv).restrict e.hom ≅ M :=
    ((Scheme.Modules.restrictFunctorComp e.hom e.inv).symm ≪≫
      Scheme.Modules.restrictFunctorCongr e.hom_inv_id ≪≫ Scheme.Modules.restrictFunctorId).app M
  (Scheme.Modules.presentationRestrict e.hom p).ofIsIso c.hom

set_option backward.isDefEq.respectTransparency false in
private def internalHomPresentationOnAffine (U : X.Opens) (hU : IsAffineOpen U)
    (E W : X.Modules) [W.IsQuasicoherent] (n : ℕ)
    (e : E.restrict U.ι ≅ freeSheaf U.toScheme (ULift.{u} (Fin n))) :
    ((internalHom E W).restrict U.ι).Presentation := by
  let I := ULift.{u} (Fin n)
  let j := hU.isoSpec.inv
  let G := Scheme.Modules.restrictFunctor j
  haveI : G.Additive := ⟨by intros; rfl⟩
  let p := (freeFrame U.toScheme I).ofIso e
  let η : (internalHom E W).restrict U.ι ≅ finitePower I (W.restrict U.ι) :=
    LineBundles.homRestrictIso U.ι E W ≪≫ frameProductIso p (W.restrict U.ι)
  let φ : G.obj ((internalHom E W).restrict U.ι) ≅ finitePower I ((W.restrict U.ι).restrict j) :=
    G.mapIso η ≪≫ PreservesProduct.iso G (fun _ : I ↦ W.restrict U.ι)
  haveI : ((W.restrict U.ι).restrict j).IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_restrictFunctor j (W.restrict U.ι)
  exact presentationOfRestrictSpec hU.isoSpec
    ((finitePowerPresentationSpec (I := I) ((W.restrict U.ι).restrict j)).ofIsIso φ.inv)

set_option backward.isDefEq.respectTransparency false in
theorem internalHom_isQuasicoherent : InternalHomIsQuasicoherent.{u} := by
  intro X E W hE hW
  classical
  choose V hx hV n he using exists_affine_frame E hE
  let M := internalHom E W
  have hcov : TopologicalSpace.IsOpenCover V := by
    refine top_unique ?_
    intro x _
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hx x⟩
  haveI hlocal (x : X) : ((overModules (V x)).obj M).IsQuasicoherent := by
    obtain ⟨e⟩ := he x
    let O := V x
    let G := (Scheme.Modules.overEquiv O).inverse
    let η := (O.sheafOfModulesEquivOverInverseUnit X.ringCatSheaf).symm
    let p := internalHomPresentationOnAffine O (hV x) E W (n x) e
    let e₀ := ((Scheme.Modules.overEquiv O).unitIso.app ((overModules O).obj M)) ≪≫
      G.mapIso ((Scheme.Modules.overFunctorEquiv O).app M)
    exact ((p.map G η).ofIsIso e₀.inv).isQuasicoherent
  exact SheafOfModules.IsQuasicoherent.of_coversTop M V
    ((_root_.Opens.coversTop_iff X V).mpr hcov)

end

end SchemeFoundations.FiniteLocallyFreeDualTensor
