import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ProperCechTensorNaturality

noncomputable section

open AlgebraicGeometry CategoryTheory HomologicalComplex Opposite
open scoped AlgebraicGeometry TensorProduct ChangeOfRings
open TopologicalSpace
open LinearAlgebraicGroups.Specs.OrderedCechComparison
open Specs.SchemeFoundations.AffineCoverCohomology (cechModel orderedCechValue)
open Specs.SchemeFoundations.ProperCechTensorABI

universe u

namespace SchemeFoundations.ProperCechTensorNaturality

set_option backward.isDefEq.respectTransparency false

variable {A B D : CommRingCat.{u}} {X Y Z : Scheme.{u}}

private theorem coefficientUnit_comp (a : Y ⟶ X) (b : Z ⟶ Y) (F : X.Modules)
    (W : X.Opens) (x : Γ(F, W)) :
    let β := (Scheme.Modules.pullbackPushforwardAdjunction b).homEquiv _ _
      ((Scheme.Modules.pullbackComp b a).hom.app F)
    ((Scheme.Modules.pullbackPushforwardAdjunction (b ≫ a)).unit.app F).app W x =
      β.app (a ⁻¹ᵁ W) (((Scheme.Modules.pullbackPushforwardAdjunction a).unit.app F).app W x) := by
  let adj₁ := Scheme.Modules.pullbackPushforwardAdjunction a
  let adj₂ := Scheme.Modules.pullbackPushforwardAdjunction b
  let adj₃ := Scheme.Modules.pullbackPushforwardAdjunction (b ≫ a)
  let e := Scheme.Modules.pullbackComp b a
  let G := Scheme.Modules.pushforward (b ≫ a)
  have h := unit_conjugateEquiv (adj₁.comp adj₂) adj₃ e.inv F
  rw [show conjugateEquiv (adj₁.comp adj₂) adj₃ e.inv =
      (Scheme.Modules.pushforwardComp b a).hom from
        Scheme.Modules.conjugateEquiv_pullbackComp_inv b a] at h
  have hc := congrArg (fun f => f ≫ G.map (e.hom.app F)) h
  let H := (Scheme.Modules.pullback (b ≫ a)).obj F
  let α := adj₁.unit.app F
  let β : (Scheme.Modules.pullback a).obj F ⟶ (Scheme.Modules.pushforward b).obj H :=
    adj₂.homEquiv _ _ (e.hom.app F)
  have hs : (adj₁.comp adj₂).unit.app F ≫
      (Scheme.Modules.pushforwardComp b a).hom.app
        ((Scheme.Modules.pullback a ⋙ Scheme.Modules.pullback b).obj F) ≫
      G.map (e.hom.app F) = adj₃.unit.app F := by
    change _ = adj₃.unit.app F ≫ G.map (e.inv.app F) ≫ G.map (e.hom.app F) at hc
    simp only [Category.assoc, ← G.map_comp, Iso.inv_hom_id_app, G.map_id] at hc
    exact hc.trans (Category.comp_id _)
  rw [← (Scheme.Modules.pushforwardComp b a).hom.naturality (e.hom.app F)] at hs
  have hu : α ≫ (Scheme.Modules.pushforward a).map β ≫
      (Scheme.Modules.pushforwardComp b a).hom.app H = adj₃.unit.app F := by
    simpa only [α, β, Adjunction.comp_unit_app, Adjunction.homEquiv_unit,
      Functor.comp_map, Functor.map_comp, Category.assoc] using hs
  exact congrArg (fun (f : F ⟶ G.obj H) => f.app W x) hu.symm

private theorem cechPullback_comp_apply
    (φ : A ⟶ B) (ψ : B ⟶ D) (p : X ⟶ Spec A) (q : Y ⟶ Spec B) (r : Z ⟶ Spec D)
    (a : Y ⟶ X) (b : Z ⟶ Y)
    (wa : a ≫ p = q ≫ Spec.map φ) (wb : b ≫ q = r ≫ Spec.map ψ)
    (wab : (b ≫ a) ≫ p = r ≫ Spec.map (φ ≫ ψ))
    {J : Type u} [LinearOrder J] (U : J → X.Opens) (F : X.Modules)
    (n : ℕ) (x : ((orderedCechValue p U).obj F).X n) :
    let α := (Scheme.Modules.pullbackPushforwardAdjunction a).unit.app F
    let β := (Scheme.Modules.pullbackPushforwardAdjunction b).homEquiv _ _
      ((Scheme.Modules.pullbackComp b a).hom.app F)
    let γ := (Scheme.Modules.pullbackPushforwardAdjunction (b ≫ a)).unit.app F
    (cechPullback (X := Over.mk q) (Y := Over.mk r) ψ.hom b wb (pullCover a U) β).f n
        ((cechPullback (X := Over.mk p) (Y := Over.mk q) φ.hom a wa U α).f n x) =
      (cechPullback (X := Over.mk p) (Y := Over.mk r) (φ ≫ ψ).hom (b ≫ a) wab U γ).f n x := by
  dsimp only
  let G := (Scheme.Modules.pullback a).obj F
  let H := (Scheme.Modules.pullback (b ≫ a)).obj F
  let α := (Scheme.Modules.pullbackPushforwardAdjunction a).unit.app F
  let β : G ⟶ (Scheme.Modules.pushforward b).obj H :=
    (Scheme.Modules.pullbackPushforwardAdjunction b).homEquiv _ _
      ((Scheme.Modules.pullbackComp b a).hom.app F)
  let γ := (Scheme.Modules.pullbackPushforwardAdjunction (b ≫ a)).unit.app F
  change (cechPullback (X := Over.mk q) (Y := Over.mk r) ψ.hom b wb (pullCover a U) β).f n
      ((cechPullback (X := Over.mk p) (Y := Over.mk q) φ.hom a wa U α).f n x) =
    (cechPullback (X := Over.mk p) (Y := Over.mk r) (φ ≫ ψ).hom (b ≫ a) wab U γ).f n x
  funext e
  rw [cechPullback_apply, cechPullback_apply, cechPullback_apply]
  let i := pullbackToIntersection (X := Over.mk p) (Y := Over.mk q) a U e
  let j := pullbackToIntersection (X := Over.mk q) (Y := Over.mk r) b (pullCover a U) e
  let k := pullbackToIntersection (X := Over.mk p) (Y := Over.mk r) (b ≫ a) U e
  let W := tupleOpen U e
  have hβ := PresheafOfModules.naturality_apply β.val i.op (α.app W (x e))
  change β.app (tupleOpen (pullCover a U) e)
      (G.presheaf.map i.op (α.app W (x e))) =
    H.presheaf.map ((Opens.map b.base).map i).op (β.app (a ⁻¹ᵁ W) (α.app W (x e))) at hβ
  have hγ := coefficientUnit_comp a b F W (x e)
  let z := γ.app W (x e)
  calc
    _ = H.presheaf.map j.op
        (H.presheaf.map ((Opens.map b.base).map i).op (β.app (a ⁻¹ᵁ W) (α.app W (x e)))) :=
      congrArg (fun v => H.presheaf.map j.op v) hβ
    _ = H.presheaf.map j.op (H.presheaf.map ((Opens.map b.base).map i).op z) :=
      congrArg (fun v => H.presheaf.map j.op (H.presheaf.map ((Opens.map b.base).map i).op v)) hγ.symm
    _ = H.presheaf.map k.op z := by
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
      exact congrArg (fun f => H.presheaf.map f z) (Subsingleton.elim _ _)

private theorem scalarAdjoint_comp (φ : A ⟶ B) (ψ : B ⟶ D)
    {M : ModuleCat.{u} A} {N : ModuleCat.{u} B} {P : ModuleCat.{u} D}
    (e₁ : (extension φ).obj M ≅ N) (e₃ : (extension (φ ≫ ψ)).obj M ⟶ P)
    (t : N ⟶ (ModuleCat.restrictScalars ψ.hom).obj P)
    (h : ∀ x : M,
      t ((ModuleCat.extendRestrictScalarsAdj φ.hom).homEquiv M N e₁.hom x) =
        (ModuleCat.extendRestrictScalarsAdj (φ ≫ ψ).hom).homEquiv M P e₃ x) :
    (ModuleCat.extendRestrictScalarsAdj ψ.hom).homEquiv N P
      ((extension ψ).map e₁.inv ≫ (ModuleCat.extendScalarsComp φ.hom ψ.hom).inv.app M ≫ e₃) =
      t := by
  let c := (ModuleCat.extendScalarsComp φ.hom ψ.hom).app M
  let d := (ModuleCat.extendRestrictScalarsAdj ψ.hom).homEquiv N P
  have hd : c.hom ≫ (extension ψ).map e₁.hom ≫ d.symm t = e₃ := by
    apply ModuleCat.ExtendScalars.hom_ext (f := (φ ≫ ψ).hom)
    intro x
    let y := (ModuleCat.extendRestrictScalarsAdj φ.hom).homEquiv M N e₁.hom x
    have hcomp := ModuleCat.extendScalarsComp_hom_app_one_tmul φ.hom ψ.hom M x
    have hmap := ModuleCat.ExtendScalars.map_tmul ψ.hom e₁.hom 1 ((1 : B) ⊗ₜ[A,φ.hom] x)
    calc
      _ = (d.symm t) ((extension ψ).map e₁.hom ((1 : D) ⊗ₜ[B,ψ.hom] ((1 : B) ⊗ₜ[A,φ.hom] x))) :=
        congrArg (fun v => (d.symm t) ((extension ψ).map e₁.hom v)) hcomp
      _ = (d.symm t) ((1 : D) ⊗ₜ[B,ψ.hom] y) := congrArg (fun v => (d.symm t) v) hmap
      _ = t y :=
        congrArg (fun f : N ⟶ (ModuleCat.restrictScalars ψ.hom).obj P => f y) (d.apply_symm_apply t)
      _ = _ := h x
  change d ((extension ψ).map e₁.inv ≫ c.inv ≫ e₃) = t
  rw [← d.apply_symm_apply t, d.apply_eq_iff_eq, ← hd]
  simp only [Iso.inv_hom_id_assoc, ← Functor.map_comp_assoc, Iso.inv_hom_id]
  rw [(extension ψ).map_id, Category.id_comp]

private theorem scalarComparison_changeObjects
    (φ : A ⟶ B) (ψ : B ⟶ D)
    {M M' : ModuleCat.{u} A} {N N' : ModuleCat.{u} B} {P P' : ModuleCat.{u} D}
    (iM : M' ≅ M) (iN : N' ≅ N) (iP : P' ≅ P)
    (e₁ : (extension φ).obj M' ≅ N') (e₃ : (extension (φ ≫ ψ)).obj M' ⟶ P') :
    (extension ψ).map ((extension φ).mapIso iM.symm ≪≫ e₁ ≪≫ iN).inv ≫
        (ModuleCat.extendScalarsComp φ.hom ψ.hom).inv.app M ≫
        (extension (φ ≫ ψ)).map iM.inv ≫ e₃ ≫ iP.hom =
      (extension ψ).map iN.inv ≫ (extension ψ).map e₁.inv ≫
        (ModuleCat.extendScalarsComp φ.hom ψ.hom).inv.app M' ≫ e₃ ≫ iP.hom := by
  have h : (extension ψ).map ((extension φ).map iM.hom) ≫
      (ModuleCat.extendScalarsComp φ.hom ψ.hom).inv.app M =
        (ModuleCat.extendScalarsComp φ.hom ψ.hom).inv.app M' ≫
          (extension (φ ≫ ψ)).map iM.hom :=
    (ModuleCat.extendScalarsComp φ.hom ψ.hom).inv.naturality iM.hom
  change (extension ψ).map (iN.inv ≫ e₁.inv ≫ (extension φ).map iM.hom) ≫ _ = _
  simp only [Functor.map_comp, Category.assoc, reassoc_of% h]
  rw [← (extension (φ ≫ ψ)).map_comp_assoc, Iso.hom_inv_id,
    (extension (φ ≫ ψ)).map_id, Category.id_comp]

private theorem extendComplexComp_inv_f
    (φ : A ⟶ B) (ψ : B ⟶ D) (K : CochainComplex (ModuleCat.{u} A) ℤ) (n : ℤ) :
    ((extendComplexComp φ ψ).inv.app K).f n =
      (ModuleCat.extendScalarsComp φ.hom ψ.hom).inv.app (K.X n) := by
  change 𝟙 _ ≫ _ = _
  exact Category.id_comp _

/-- The normalized Čech comparisons for two successive extensions give the
comparison along the second map with the canonical pullback-composition map. -/
theorem cechTensorComparison_transitive : transitivityType.{u} := by
  intro A B D X Y Z φ ψ p q r a b wa wb wab J _ U F G H c₁ c₃ h₁ h₃ hU v β n
  let K := (orderedCechValue p U).obj F
  let L := (orderedCechValue q (pullCover a U)).obj G
  let M := (orderedCechValue r (pullCover (b ≫ a) U)).obj H
  let h : intEmbedding.f n = (n : ℤ) := by simp [intEmbedding]
  let iK := K.extendXIso intEmbedding h
  let iL := L.extendXIso intEmbedding h
  let iM := M.extendXIso intEmbedding h
  let d₁ := (HomologicalComplex.eval (ModuleCat.{u} B) (.up ℤ) (n : ℤ)).mapIso c₁
  let d₃ := c₃.hom.f (n : ℤ)
  let e₁ := (extension φ).mapIso iK.symm ≪≫ d₁ ≪≫ iL
  let e₃ := (extension (φ ≫ ψ)).map iK.inv ≫ d₃ ≫ iM.hom
  let t := (cechPullback (X := Over.mk q) (Y := Over.mk r) ψ.hom b wb (pullCover a U) β).f n
  have hs := scalarAdjoint_comp φ ψ e₁ e₃ t (by
    intro x
    have hn₁ : (ModuleCat.extendRestrictScalarsAdj φ.hom).homEquiv (K.X n) (L.X n) e₁.hom =
        (cechPullback (X := Over.mk p) (Y := Over.mk q) φ.hom a wa U
          ((Scheme.Modules.pullbackPushforwardAdjunction a).unit.app F)).f n := h₁ n
    have hn₃ : (ModuleCat.extendRestrictScalarsAdj (φ ≫ ψ).hom).homEquiv (K.X n) (M.X n) e₃ =
        (cechPullback (X := Over.mk p) (Y := Over.mk r) (φ ≫ ψ).hom (b ≫ a) wab U
          ((Scheme.Modules.pullbackPushforwardAdjunction (b ≫ a)).unit.app F)).f n := h₃ n
    rw [hn₁, hn₃]
    exact cechPullback_comp_apply φ ψ p q r a b wa wb wab U F n x)
  have hc := scalarComparison_changeObjects φ ψ iK iL iM d₁ d₃
  -- Preimages along the actual composite are definitionally iterated preimages.
  change (ModuleCat.extendRestrictScalarsAdj ψ.hom).homEquiv (L.X n) (M.X n)
    ((extension ψ).map iL.inv ≫ (extension ψ).map d₁.inv ≫
      ((extendComplexComp φ ψ).inv.app (cechModel p U F)).f (n : ℤ) ≫
      d₃ ≫ 𝟙 _ ≫ iM.hom) = t
  rw [Category.id_comp, extendComplexComp_inv_f]
  exact (congrArg ((ModuleCat.extendRestrictScalarsAdj ψ.hom).homEquiv (L.X n) (M.X n)) hc).symm.trans hs

end SchemeFoundations.ProperCechTensorNaturality
