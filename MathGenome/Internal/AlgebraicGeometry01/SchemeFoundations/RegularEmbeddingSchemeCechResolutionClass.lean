import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.RegularEmbeddingSchemeCechResolutionClass

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Functor CategoryTheory.Limits
open HomologicalComplex
open scoped AlgebraicGeometry

universe u

namespace SchemeFoundations.RegularEmbeddingSchemeCechResolutionClass

open Specs.SchemeFoundations.RegularEmbeddingSchemeCechResolutionClass
open _root_.SchemeFoundations.DerivedSchemeSections (sections baseScalars)
open _root_.SchemeFoundations.LineBundleSpecs (HomOn)
open Specs.SchemeFoundations.DerivedSchemeSections
  (baseCohomologyValue rightDerivedPostcompose rightDerivedIso)
open Specs.SchemeFoundations.AffineCoverCohomology
  (sectionCohomologyIso sectionsFunctor_eq groundRingHomOpen_eq)
open Specs.SchemeFoundations.OrderedCechSource (single restrictMap)
open Specs.SchemeFoundations.OrderedCechRoofComparison
  (Cech LocalCoefficients IsCanonicalComparison inDerived sectionComplex)
open LinearAlgebraicGroups.Specs.OrderedCechComparison
  (sectionsFunctor intEmbedding groundRingHom groundRingHomOpen_top)
open AdvancedHomologicalAlgebra.CechToCohomology
  (natResolutionPlus natResolutionPlusι mapExtendIso mapExtendIso_hom_f
    natRightDerivedIso_computation natComputationIso intComputationIso
    intComputationDerivedIso natRightDerivedIso)

attribute [local instance] HasDerivedCategory.standard
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

private theorem restrictMap_top_injective {X : Scheme.{u}} {E W : X.Modules} :
    Function.Injective (fun f : E ⟶ W ↦ restrictMap f (⊤ : X.Opens)) := by
  intro f g h
  ext U x
  exact congrArg (fun a : HomOn E W (⊤ : X.Opens) ↦ a.val.apply (Over.mk U.leTop) x) h

private theorem embeddingUpNat_eq_intEmbedding :
    ComplexShape.embeddingUpNat = intEmbedding := by
  have h : ComplexShape.embeddingUpNat.f = intEmbedding.f := by
    funext n
    simp [intEmbedding]
  generalize ComplexShape.embeddingUpNat = a at h ⊢
  generalize intEmbedding = b at h ⊢
  cases a
  cases b
  dsimp at h
  cases h
  rfl

/-- A chain map into the injective resolution with the prescribed local
component realizes the normalized Čech class. -/
private theorem beta_onResolution {R : CommRingCat.{u}} {X : Scheme.{u}} (p : X ⟶ Spec R)
    {J : Type u} [LinearOrder J] {U : J → X.Opens}
    {E W F₀ : X.Modules} (I : InjectiveResolution W) (B : InjectiveResolution F₀)
    (L : ∀ n : ℕ, LocalCoefficients E (I.cocomplex.X n) (B.cocomplex.X n))
    (e : ∀ n : ℕ, (baseCohomologyValue p ⊤ n).obj F₀ ≅
      (Cech p U F₀).homology n)
    (β : ∀ n : ℕ, (Cech p U F₀).homology n ≃+
      (inDerived E ⟶ (inDerived W)⟦(n : ℤ)⟧))
    (hc : IsCanonicalComparison p U I B L e β)
    (j : (ComplexShape.up ℕ).Embedding (.up ℤ)) (hj : j = intEmbedding)
    (hj' : ∀ m : ℕ, j.f m = (m : ℤ))
    (n : ℕ) (z : (sectionComplex p B).cycles n)
    (f : single E ⟶ (I.cocomplex.extend j)⟦(n : ℤ)⟧)
    (hf : restrictMap ((HomologicalComplex.singleObjXSelf (.up ℤ) 0 E).inv ≫ f.f 0 ≫
      (CochainComplex.shiftFunctorObjXIso (I.cocomplex.extend j) (n : ℤ) 0 (n : ℤ) (zero_add _).symm).hom ≫
      (I.cocomplex.extendXIso j (hj' n)).hom) ⊤ =
      (L n).toLocal ⊤ ((sectionComplex p B).iCycles n z)) :
    β n ((e n).hom ((sectionCohomologyIso p n).hom.app F₀
      ((InjectiveResolution.isoRightDerivedObj (C := (Over.mk p).left.Modules) B (sectionsFunctor (Over.mk p)) n).inv ((sectionComplex p B).homologyπ n z)))) ≫
      (shiftFunctor _ (n : ℤ)).map (DerivedCategory.Q.map
        ((extendSingleIso j W 0 0 (hj' 0)).inv ≫ extendMap I.ι j)) =
    DerivedCategory.Q.map f ≫ (DerivedCategory.Q.commShiftIso (n : ℤ)).hom.app (I.cocomplex.extend j) := by
  subst j
  obtain ⟨g, hg, hb⟩ := hc n z
  have h : f = g := by
    apply HomologicalComplex.from_single_hom_ext
    have hh := restrictMap_top_injective (hf.trans hg.symm)
    simp only [← Category.assoc] at hh
    exact (cancel_mono _).mp ((cancel_mono _).mp ((cancel_epi _).mp (by
      simpa only [Category.assoc] using hh)))
  rw [h]
  exact hb

variable {k : Type u} [Field k]

private abbrev globalSections {X : Scheme.{u}} (q : X ⟶ Spec (CommRingCat.of k)) :=
  sections (⊤ : X.Opens) ⋙ baseScalars q ⊤

local instance {X : Scheme.{u}} (q : X ⟶ Spec (CommRingCat.of k)) :
    (globalSections q).Additive := by
  unfold globalSections
  letI : (baseScalars q (⊤ : X.Opens)).Additive := by unfold baseScalars; infer_instance
  letI : (sections (⊤ : X.Opens)).Additive :=
    inferInstanceAs ((sections (⊤ : X.Opens)).Additive)
  infer_instance

private def sectionCohomology {X : Scheme.{u}} (q : X ⟶ Spec (CommRingCat.of k)) (b : ℕ) :
    Specs.AdvancedHomologicalAlgebra.ClassicalDerivedValues.rightValue (globalSections q) b ≅
      baseCohomologyValue q ⊤ b :=
  by
    let T := baseScalars q (⊤ : X.Opens)
    letI : T.Additive := by unfold T baseScalars; infer_instance
    letI : PreservesFiniteLimits T := by unfold T baseScalars; infer_instance
    letI : PreservesFiniteColimits T := by unfold T baseScalars; infer_instance
    exact natRightDerivedIso (sections (⊤ : X.Opens) ⋙ T) b ≪≫
      rightDerivedPostcompose (sections (⊤ : X.Opens)) T b

/-- Unit from cohomology of an ordinary section complex into derived sections. -/
private def sectionHomologyUnit {V W : Type*} [Category* V] [Abelian V] [EnoughInjectives V]
    [Category* W] [Abelian W] (F : V ⥤ W) [F.Additive] (K : CochainComplex.Plus V) (r : ℤ) :
    ((F.mapHomologicalComplex (.up ℤ)).obj K.obj).homology r ⟶
      (DerivedCategory.Plus.homologyFunctor W r).obj (F.rightDerivedFunctorPlus.obj
        (DerivedCategory.Plus.Q.obj K)) :=
  (DerivedCategory.homologyFunctorFactors W r).inv.app ((F.mapHomologicalComplex (.up ℤ)).obj K.obj) ≫
    (DerivedCategory.Plus.homologyFunctor W r).map (F.rightDerivedFunctorPlusUnit.app K)


/-- The inverse of the cohomology comparison from the chosen injective
resolution is the section unit followed by the inverse augmentation. -/
private theorem natComputationIso_inv_onUnit {V W : Type*}
    [Category* V] [Abelian V] [EnoughInjectives V] [Category* W] [Abelian W]
    (F : V ⥤ W) [F.Additive] {M : V} (I : InjectiveResolution M) (b : ℕ) :
    let K := natResolutionPlus I
    let N := (F.mapHomologicalComplex (.up ℕ)).obj I.cocomplex
    let B := DerivedCategory.Plus.homologyFunctor W (b : ℤ)
    let e := (N.extendHomologyIso ComplexShape.embeddingUpNat (j := b) (j' := (b : ℤ)) rfl).symm ≪≫
      (HomologicalComplex.homologyFunctor W (.up ℤ) (b : ℤ)).mapIso
        (mapExtendIso F I.cocomplex ComplexShape.embeddingUpNat).symm
    let a := DerivedCategory.Plus.Q.map (natResolutionPlusι I)
    letI : IsIso a := Localization.inverts _ (CochainComplex.Plus.quasiIso V)
      (natResolutionPlusι I) (by exact inferInstanceAs (QuasiIso I.ι'))
    (I.isoRightDerivedObj F b).inv ≫ (natRightDerivedIso F b).inv.app M =
      e.hom ≫ sectionHomologyUnit F K (b : ℤ) ≫
        B.map (F.rightDerivedFunctorPlus.map (inv a)) := by
  let K := natResolutionPlus I
  let q := DerivedCategory.Plus.Q (C := V)
  let a := q.map (natResolutionPlusι I)
  letI : IsIso a := Localization.inverts _ (CochainComplex.Plus.quasiIso V)
    (natResolutionPlusι I) (by exact inferInstanceAs (QuasiIso I.ι'))
  let B := DerivedCategory.Plus.homologyFunctor W (b : ℤ)
  let N := (F.mapHomologicalComplex (.up ℕ)).obj I.cocomplex
  let e := (N.extendHomologyIso ComplexShape.embeddingUpNat (j := b) (j' := (b : ℤ)) rfl).symm ≪≫
      (HomologicalComplex.homologyFunctor W (.up ℤ) (b : ℤ)).mapIso
        (mapExtendIso F I.cocomplex ComplexShape.embeddingUpNat).symm
  have hc : (natRightDerivedIso F b).app M ≪≫ I.isoRightDerivedObj F b =
      natComputationIso F M I b :=
    Iso.ext (natRightDerivedIso_computation F M I b)
  change _ = e.hom ≫ sectionHomologyUnit F K (b : ℤ) ≫ B.map (F.rightDerivedFunctorPlus.map (inv a))
  have hc' := congrArg Iso.inv hc
  change _ = (natComputationIso F M I b).inv at hc'
  change (I.isoRightDerivedObj F b).inv ≫ (natRightDerivedIso F b).inv.app M =
    (natComputationIso F M I b).inv at hc'
  rw [hc']
  simp only [natComputationIso, intComputationIso, intComputationDerivedIso, Iso.trans_inv,
    Functor.mapIso_inv, Iso.symm_inv, Iso.app_inv, Functor.map_comp,
    asIso_hom, asIso_inv, Category.assoc, e, sectionHomologyUnit, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_hom]
  rfl

private theorem resolutionSectionCycle {V : Type*} [Category* V] [Abelian V]
    {R : Type u} [Ring R] (F : V ⥤ ModuleCat.{u} R) [F.Additive] {M : V}
    (I : InjectiveResolution M) (b : ℕ)
    (z : ((F.mapHomologicalComplex (.up ℤ)).obj I.cochainComplex).cycles (b : ℤ)) :
    let A := (F.mapHomologicalComplex (.up ℤ)).obj I.cochainComplex
    let B := (F.mapHomologicalComplex (.up ℕ)).obj I.cocomplex
    let e := ComplexShape.embeddingUpNat
    ∃ z' : B.cycles b,
      B.iCycles b z' = F.map (I.cochainComplexXIso b b rfl).hom (A.iCycles (b : ℤ) z) ∧
      (B.extendHomologyIso e (j := b) (j' := (b : ℤ)) rfl).inv (B.homologyπ b z') =
        HomologicalComplex.homologyMap (mapExtendIso F I.cocomplex e).hom (b : ℤ)
          (A.homologyπ (b : ℤ) z) := by
  let A := (F.mapHomologicalComplex (.up ℤ)).obj I.cochainComplex
  let B := (F.mapHomologicalComplex (.up ℕ)).obj I.cocomplex
  let e := ComplexShape.embeddingUpNat
  let h := (mapExtendIso F I.cocomplex e).hom
  let w := HomologicalComplex.cyclesMap h (b : ℤ) z
  let z' := (B.extendCyclesIso e (j := b) (j' := (b : ℤ)) rfl).hom w
  refine ⟨z', ?_, ?_⟩
  · have hi := B.extendCyclesIso_hom_iCycles e (j := b) (j' := (b : ℤ)) rfl
    have hj := HomologicalComplex.cyclesMap_i h (b : ℤ)
    have hk := mapExtendIso_hom_f F I.cocomplex e (show e.f b = (b : ℤ) from rfl)
    change B.iCycles b z' = _
    calc
      B.iCycles b z' =
          (B.extendXIso e (show e.f b = (b : ℤ) from rfl)).hom ((B.extend e).iCycles (b : ℤ) w) :=
        congr($hi w)
      _ = (h.f (b : ℤ) ≫ (B.extendXIso e (show e.f b = (b : ℤ) from rfl)).hom)
          (A.iCycles (b : ℤ) z) := by rw [show (B.extend e).iCycles (b : ℤ) w = _ from congr($hj z)]; rfl
      _ = _ := congr($hk (A.iCycles (b : ℤ) z))
  · have hp := B.homologyπ_extendHomologyIso_hom e (j := b) (j' := (b : ℤ)) rfl
    have hq := HomologicalComplex.homologyπ_naturality h (b : ℤ)
    apply (ConcreteCategory.bijective_of_isIso (B.extendHomologyIso e (j := b) (j' := (b : ℤ)) rfl).hom).injective
    have hi := (B.extendHomologyIso e (j := b) (j' := (b : ℤ)) rfl).inv_hom_id
    exact congr($hi (B.homologyπ b z')).trans
      ((congr($hp w)).symm.trans (congrArg
        (fun a => (B.extendHomologyIso e (j := b) (j' := (b : ℤ)) rfl).hom a)
        (congr($hq z)).symm))


private def resolutionAugmentationPlus {V : Type*} [Category* V] [Abelian V]
    {M : V} (I : InjectiveResolution M) :
    (DerivedCategory.Plus.singleFunctor V 0).obj M ⟶
      DerivedCategory.Plus.Q.obj (natResolutionPlus I) :=
  DerivedCategory.Plus.Q.map (natResolutionPlusι I)

private instance resolutionAugmentationPlus_isIso {V : Type*} [Category* V] [Abelian V]
    {M : V} (I : InjectiveResolution M) : IsIso (resolutionAugmentationPlus I) :=
  Localization.inverts _ (CochainComplex.Plus.quasiIso V)
    (natResolutionPlusι I) (by exact inferInstanceAs (QuasiIso I.ι'))

private theorem resolutionCycle_restrictScalars {V : Type*} [Category* V] [Abelian V]
    [EnoughInjectives V] {R P : Type u} [CommRing R] [CommRing P]
    (D : V ⥤ ModuleCat.{u} P) [D.Additive] (f g : R →+* P) (h : f = g)
    {M : V} (I : InjectiveResolution M) (b : ℕ) :
    let F := D ⋙ ModuleCat.restrictScalars f
    let G := D ⋙ ModuleCat.restrictScalars g
    let A := (G.mapHomologicalComplex (.up ℤ)).obj I.cochainComplex
    let B := (F.mapHomologicalComplex (.up ℕ)).obj I.cocomplex
    let e : F = G := congrArg (fun x => D ⋙ ModuleCat.restrictScalars x) h
    let U := DerivedCategory.Plus.homologyFunctor (ModuleCat.{u} R) (b : ℤ)
    let Rg := G.rightDerivedFunctorPlus
    ∀ z : A.cycles (b : ℤ), ∃ z' : B.cycles b,
      B.iCycles b z' =
        G.map (I.cochainComplexXIso b b rfl).hom (A.iCycles (b : ℤ) z) ∧
      (natRightDerivedIso G b).inv.app M ((rightDerivedIso (eqToIso e) b).hom.app M
          ((I.isoRightDerivedObj F b).inv (B.homologyπ b z'))) =
        U.map (Rg.map (inv (resolutionAugmentationPlus I)))
          (sectionHomologyUnit G (natResolutionPlus I) (b : ℤ) (A.homologyπ (b : ℤ) z)) := by
  subst f
  intro F G A B e U Rg z
  obtain ⟨z', h₁, h₂⟩ := resolutionSectionCycle G I b z
  refine ⟨z', h₁, ?_⟩
  have he : rightDerivedIso (eqToIso e) b = Iso.refl _ := by
    apply Iso.ext
    exact NatTrans.rightDerived_id G b
  let w := B.homologyπ b z'
  have hN := natComputationIso_inv_onUnit G I b
  have hπ := congr($hN w)
  have h₂' := congrArg (fun x => (HomologicalComplex.homologyFunctor _ (.up ℤ) (b : ℤ)).map
    (mapExtendIso G I.cocomplex ComplexShape.embeddingUpNat).inv x) h₂
  dsimp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, ConcreteCategory.comp_apply] at hπ
  have hcan : ((HomologicalComplex.homologyFunctor _ (.up ℤ) (b : ℤ)).map
        (mapExtendIso G I.cocomplex ComplexShape.embeddingUpNat).inv)
      ((HomologicalComplex.homologyFunctor _ (.up ℤ) (b : ℤ)).map
        (mapExtendIso G I.cocomplex ComplexShape.embeddingUpNat).hom
        (A.homologyπ (b : ℤ) z)) = A.homologyπ (b : ℤ) z := by
    have hm := ((HomologicalComplex.homologyFunctor _ (.up ℤ) (b : ℤ)).mapIso
      (mapExtendIso G I.cocomplex ComplexShape.embeddingUpNat)).hom_inv_id
    exact congr($hm (A.homologyπ (b : ℤ) z))
  erw [hcan] at h₂'
  erw [he]
  change (natRightDerivedIso G b).inv.app M ((I.isoRightDerivedObj G b).inv w) = _
  simp only [ConcreteCategory.comp_apply] at hπ
  refine hπ.trans ?_
  exact congrArg (fun x => U.map (Rg.map (inv (resolutionAugmentationPlus I)))
    (sectionHomologyUnit G (natResolutionPlus I) (b : ℤ) x)) h₂'

private theorem resolutionCycle_at_base {k : Type u} [Field k] {X : Scheme.{u}}
    (q : X ⟶ Spec (CommRingCat.of k)) {M : X.Modules} (I : InjectiveResolution M) (b : ℕ) :
    let F := sectionsFunctor (Over.mk q)
    letI : F.Additive := inferInstanceAs ((sectionsFunctor (Over.mk q)).Additive)
    let G := globalSections q
    let A := (G.mapHomologicalComplex (.up ℤ)).obj I.cochainComplex
    let B := sectionComplex q I
    let U := DerivedCategory.Plus.homologyFunctor (ModuleCat.{u} (CommRingCat.of k)) (b : ℤ)
    let R := G.rightDerivedFunctorPlus
    ∀ z : A.cycles (b : ℤ), ∃ z' : B.cycles b,
      B.iCycles b z' =
        G.map (I.cochainComplexXIso b b rfl).hom (A.iCycles (b : ℤ) z) ∧
      (sectionCohomology q b).inv.app M
        ((sectionCohomologyIso q b).hom.app M
          ((I.isoRightDerivedObj F b).inv (B.homologyπ b z'))) =
        U.map (R.map (inv (resolutionAugmentationPlus I)))
          (sectionHomologyUnit G (natResolutionPlus I) (b : ℤ) (A.homologyπ (b : ℤ) z)) := by
  intro F G A B U R z
  letI : F.Additive := inferInstanceAs ((sectionsFunctor (Over.mk q)).Additive)
  letI : G.Additive := inferInstanceAs ((globalSections q).Additive)
  let f := groundRingHom (Over.mk q)
  let g := ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ q.appLE ⊤ ⊤ le_top).hom
  have hr : f = g := (groundRingHomOpen_top (Over.mk q)).symm.trans (groundRingHomOpen_eq q ⊤)
  have hx := resolutionCycle_restrictScalars (sections (⊤ : X.Opens)) f g hr I b z
  obtain ⟨z', hz', he⟩ := hx
  refine ⟨z', hz', ?_⟩
  let T := baseScalars q (⊤ : X.Opens)
  letI : T.Additive := by unfold T baseScalars; infer_instance
  letI : PreservesFiniteLimits T := by unfold T baseScalars; infer_instance
  letI : PreservesFiniteColimits T := by unfold T baseScalars; infer_instance
  let p := rightDerivedPostcompose (sections (⊤ : X.Opens)) T b
  let v := (I.isoRightDerivedObj F b).inv (B.homologyπ b z')
  let e : F = G := sectionsFunctor_eq q
  have hsec : sectionCohomology q b = natRightDerivedIso G b ≪≫ p := rfl
  have hcech : sectionCohomologyIso q b = rightDerivedIso (eqToIso e) b ≪≫ p := rfl
  change (sectionCohomology q b).inv.app M ((sectionCohomologyIso q b).hom.app M v) = _
  rw [hsec, hcech]
  simp only [Iso.trans_inv, Iso.trans_hom, NatTrans.comp_app, ConcreteCategory.comp_apply]
  have hc := congr($(p.hom_inv_id_app M) ((rightDerivedIso (eqToIso e) b).hom.app M v))
  erw [show p.inv.app M (p.hom.app M ((rightDerivedIso (eqToIso e) b).hom.app M v)) = _ from hc]
  exact he

set_option maxHeartbeats 800000 in
theorem betaFromResolutionCycle : betaFromResolutionCycleType := by
  intro k _ X q J _ U E W M I B L e β hc b T F R K a H A χ η z y f hy hf
  obtain ⟨z', hz', hcoh⟩ := resolutionCycle_at_base q B b z
  let y' := (sectionCohomologyIso q b).hom.app M
    ((InjectiveResolution.isoRightDerivedObj (C := (Over.mk q).left.Modules)
      B (sectionsFunctor (Over.mk q)) b).inv ((sectionComplex q B).homologyπ b z'))
  letI : IsIso a := inferInstanceAs (IsIso (resolutionAugmentationPlus B))
  have hcoh' : χ.inv.app M y' =
      H.map (R.map (inv a)) (η (A.homologyπ (b : ℤ) z)) := hcoh
  have hcancel := (H.mapIso (R.mapIso (asIso a))).hom_inv_id
  have hcancel' : H.map (R.map (inv a)) (H.map (R.map a) (χ.inv.app M y)) =
      χ.inv.app M y := congr($hcancel (χ.inv.app M y))
  have heq : y' = y := by
    apply (ConcreteCategory.bijective_of_isIso (χ.inv.app M)).injective
    exact hcoh'.trans ((congrArg (fun x => H.map (R.map (inv a)) x) hy).trans hcancel')
  have hlocal : restrictMap ((singleObjXSelf (.up ℤ) 0 E).inv ≫ f.f 0 ≫
      (I.cochainComplex.shiftFunctorObjXIso (b : ℤ) 0 (b : ℤ) (zero_add _).symm).hom ≫
      (I.cochainComplexXIso (b : ℤ) b rfl).hom) ⊤ =
      (L b).toLocal ⊤ ((sectionComplex q B).iCycles b z') :=
    hf.symm.trans (congrArg ((L b).toLocal ⊤) hz'.symm)
  have hβ := beta_onResolution q I B L e β hc ComplexShape.embeddingUpNat
    embeddingUpNat_eq_intEmbedding (fun _ => rfl) b z' f hlocal
  change β b ((e b).hom y') ≫ (shiftFunctor _ (b : ℤ)).map (DerivedCategory.Q.map I.ι') =
    f.map DerivedCategory.Q at hβ
  rw [heq] at hβ
  exact hβ

end SchemeFoundations.RegularEmbeddingSchemeCechResolutionClass
