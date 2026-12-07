import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ResiduePointModuleComparison
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DerivedSchemeSections
import Mathlib.AlgebraicGeometry.Modules.Tilde
import Mathlib.Algebra.Homology.DerivedCategory.KInjective

noncomputable section

set_option linter.style.haveILetI false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open _root_.SchemeFoundations.DerivedSchemeSections
open Specs.SchemeFoundations.ResiduePointModuleComparison
open AdvancedHomologicalAlgebra.CechToCohomology
  (intComputationDerivedIso intComputationIso intUnit_isIso natResolutionPlus natResolutionPlusι)

universe u

namespace SchemeFoundations.ResiduePointModuleComparison

attribute [local instance] HasDerivedCategory.standard

private lemma bottomSectionsSubsingleton {X : Scheme.{u}} (M : X.Modules) :
    Subsingleton (M.val.obj (op (⊥ : X.Opens))) :=
  by
  letI : Module Γ(X, ⊥) (M.val.obj (op (⊥ : X.Opens))) :=
    (M.val.obj (op (⊥ : X.Opens))).isModule
  exact MulActionWithZero.subsingleton Γ(X, ⊥) (M.val.obj (op (⊥ : X.Opens)))

private lemma spectrumSectionsReflectsIso (k : CommRingCat.{u}) [Subsingleton (Spec k)] :
    (moduleSpecΓFunctor (R := k)).ReflectsIsomorphisms where
  reflects {M N} f hf := by
    apply Scheme.Modules.Hom.isIso_iff_isIso_app.mpr
    intro U
    haveI : Subsingleton (Spec k).carrier := inferInstanceAs (Subsingleton (Spec k))
    rcases Opens.eq_bot_or_top U with h | h
    · subst U
      letI : Subsingleton Γ(M, ⊥) := bottomSectionsSubsingleton M
      letI : Subsingleton Γ(N, ⊥) := bottomSectionsSubsingleton N
      apply (ConcreteCategory.isIso_iff_bijective _).mpr
      exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun y => ⟨0, Subsingleton.elim _ y⟩⟩
    · subst U
      apply (ConcreteCategory.isIso_iff_bijective _).mpr
      exact (ConcreteCategory.isIso_iff_bijective (moduleSpecΓFunctor.map f)).mp hf

private lemma spectrumSectionsEquivalence (k : CommRingCat.{u}) [Subsingleton (Spec k)] :
    (moduleSpecΓFunctor (R := k)).IsEquivalence := by
  let G := moduleSpecΓFunctor (R := k)
  let a := tilde.adjunction (R := k)
  letI : G.ReflectsIsomorphisms := spectrumSectionsReflectsIso k
  letI : IsIso a.unit := inferInstanceAs (IsIso (tilde.adjunction (R := k)).unit)
  letI (M : (Spec k).Modules) : IsIso (a.counit.app M) := by
    have he : G.map (a.counit.app M) = inv (a.unit.app (G.obj M)) :=
      IsIso.eq_inv_of_hom_inv_id (a.right_triangle_components M)
    haveI : IsIso (G.map (a.counit.app M)) := by rw [he]; infer_instance
    exact isIso_of_reflects_iso (a.counit.app M) G
  letI : IsIso a.counit := NatIso.isIso_of_isIso_app _
  exact a.toEquivalence.isEquivalence_inverse

theorem spectrumSectionsExact : spectrumSectionsExactType.{u} := by
  intro k _
  let E := sections (⊤ : (Spec k).Opens)
  let V := ModuleCat.restrictScalars.{u} (Scheme.ΓSpecIso k).inv.hom
  letI : V.IsEquivalence := inferInstanceAs
    (ModuleCat.restrictScalars.{u}
      ((Scheme.ΓSpecIso k).symm.commRingCatIsoToRingEquiv.toRingHom)).IsEquivalence
  letI : PreservesFiniteColimits (E ⋙ V) := by
    change PreservesFiniteColimits (moduleSpecΓFunctor (R := k))
    letI := spectrumSectionsEquivalence k
    infer_instance
  exact ⟨inferInstance, preservesFiniteColimits_of_reflects_of_preserves E V⟩

/-- The section comparison for a raw complex is the canonical homology isomorphism. -/
def sectionClassComparison (k : CommRingCat.{u}) [Subsingleton (Spec k)]
    (K : CochainComplex (Spec k).Modules ℤ) (n : ℤ) :
    (((sections ⊤).mapHomologicalComplex (.up ℤ)).obj K).homology n ≅
      (sections ⊤).obj (K.homology n) := by
  letI := (spectrumSectionsExact k).2
  exact ((ShortComplex.LeftHomologyData.canonical (K.sc n)).map (sections ⊤)).homologyIso

lemma sectionClassComparison_hom (k : CommRingCat.{u}) [Subsingleton (Spec k)]
    (K : CochainComplex (Spec k).Modules ℤ) (n : ℤ) :
    (sectionClassComparison k K n).hom = sectionClassMap ⊤ K n := by
  let S := K.sc n
  let E := sections (⊤ : (Spec k).Opens)
  letI : PreservesFiniteColimits E := (spectrumSectionsExact k).2
  let m := (ShortComplex.LeftHomologyData.canonical S).map E
  change m.homologyIso.hom = sectionClassMap ⊤ K n
  have hc : m.cyclesIso.hom = sectionCyclesMap ⊤ K n := by
    apply (cancel_mono m.i).mp
    exact m.cyclesIso_hom_comp_i.trans (sectionCyclesMap_i ⊤ K n).symm
  apply (cancel_epi (S.map E).homologyπ).mp
  have h := m.homologyπ_comp_homologyIso_hom
  change (S.map E).homologyπ ≫ m.homologyIso.hom = m.cyclesIso.hom ≫ E.map S.homologyπ at h
  rw [h, hc]
  exact ((S.map E).π_descHomology _ _).symm

theorem sectionClassIso : sectionClassIsoType.{u} := by
  intro k _ K n
  refine ⟨sectionClassComparison k K n, sectionClassComparison_hom k K n, ?_⟩
  rw [sectionClassComparison_hom]
  exact ((K.sc n).map (sections ⊤)).π_descHomology _ _

/-- Global sections of the ordinary pushforward use exactly the global ring map. -/
def globalSectionsPushforwardIso {k : CommRingCat.{u}} {Y : Scheme.{u}} (b : Y ⟶ Spec k) :
    Scheme.Modules.pushforward b ⋙ sections ⊤ ≅
      sections ⊤ ⋙ ModuleCat.restrictScalars b.appTop.hom :=
  Iso.refl _

section ResolutionIndependence

set_option backward.isDefEq.respectTransparency false

open CategoryTheory.Functor
open Specs.SchemeFoundations.DerivedSchemeSections (stalkComplex)

private lemma exists_model_map {C : Type*} [Category* C] [Abelian C] {M : C}
    (I J : CochainComplex.Plus C)
    (ι : (stalkComplex C).obj M ⟶ I) (κ : (stalkComplex C).obj M ⟶ J)
    (hι : QuasiIso ι.hom) (hJ : ∀ i, Injective (J.obj.X i)) :
    ∃ φ : I ⟶ J, DerivedCategory.Plus.Q.map ι ≫ DerivedCategory.Plus.Q.map φ =
      DerivedCategory.Plus.Q.map κ := by
  obtain ⟨d, hd⟩ := J.property
  letI := hd
  letI := hJ
  letI : J.obj.IsKInjective := CochainComplex.isKInjective_of_injective J.obj d
  let Q := DerivedCategory.Q (C := C)
  let e := DerivedCategory.quotientCompQhIso C
  letI : IsIso (Q.map ι.hom) :=
    Localization.inverts Q (HomologicalComplex.quasiIso C (.up ℤ)) ι.hom hι
  let a := inv (Q.map ι.hom) ≫ Q.map κ.hom
  let H := HomotopyCategory.quotient C (.up ℤ)
  obtain ⟨h, hh⟩ := (CochainComplex.IsKInjective.Qh_map_bijective (H.obj I.obj) J.obj).surjective
    ((e.app I.obj).hom ≫ a ≫ (e.app J.obj).inv)
  obtain ⟨f, hf⟩ := H.map_surjective h
  have hfa : Q.map f = a := by
    apply (cancel_mono (e.inv.app J.obj)).mp
    have hnat := e.inv.naturality f
    change Q.map f ≫ e.inv.app J.obj = e.inv.app I.obj ≫ DerivedCategory.Qh.map (H.map f) at hnat
    rw [hnat, hf, hh]
    exact (e.app I.obj).inv_hom_id_assoc _
  refine ⟨(CochainComplex.plus C).homMk f, ?_⟩
  apply (DerivedCategory.Plus.ι (C := C)).map_injective
  change Q.map ι.hom ≫ Q.map f = Q.map κ.hom
  simp [hfa, a]

private lemma resolutionModelIso_comp {C D : Type*} [Category* C] [Abelian C] [EnoughInjectives C]
    [Category* D] [Abelian D] (F : C ⥤ D) [F.Additive] {M : C}
    (I J : CochainComplex.Plus C)
    (ι : (stalkComplex C).obj M ⟶ I) (κ : (stalkComplex C).obj M ⟶ J)
    (hι : QuasiIso ι.hom) (hκ : QuasiIso κ.hom)
    (hI : ∀ i, Injective (I.obj.X i)) (hJ : ∀ i, Injective (J.obj.X i))
    (φ : I ⟶ J) (hφ : DerivedCategory.Plus.Q.map ι ≫ DerivedCategory.Plus.Q.map φ =
      DerivedCategory.Plus.Q.map κ) (q : ℕ) :
    (resolutionModelIso F I ι hι hI q).hom ≫
        HomologicalComplex.homologyMap ((F.mapHomologicalComplex (.up ℤ)).map φ.hom) (q : ℤ) =
      (resolutionModelIso F J κ hκ hJ q).hom := by
  let Q := DerivedCategory.Plus.Q (C := D)
  let P := F.mapCochainComplexPlus
  let H := DerivedCategory.Plus.homologyFunctor D (q : ℤ)
  let a := intComputationDerivedIso F M I ι hι hI
  let b := intComputationDerivedIso F M J κ hκ hJ
  have hab : a.hom ≫ Q.map (P.map φ) = b.hom := by
    letI := intUnit_isIso F I hI
    letI := intUnit_isIso F J hJ
    apply (cancel_mono (F.rightDerivedFunctorPlusUnit.app J)).mp
    have hu := F.rightDerivedFunctorPlusUnit.naturality φ
    dsimp only [Functor.comp_map] at hu
    dsimp [a, b, intComputationDerivedIso]
    simp only [Category.assoc]
    change _ ≫ _ ≫ (Q.map (P.map φ) ≫ F.rightDerivedFunctorPlusUnit.app J) = _
    rw [hu]
    simp only [IsIso.inv_hom_id_assoc, IsIso.inv_hom_id, Category.comp_id]
    erw [← F.rightDerivedFunctorPlus.map_comp, hφ]
  have hn := (DerivedCategory.homologyFunctorFactors D (q : ℤ)).hom.naturality
    ((F.mapHomologicalComplex (.up ℤ)).map φ.hom)
  change H.map (Q.map (P.map φ)) ≫
      (DerivedCategory.homologyFunctorFactors D (q : ℤ)).hom.app
        ((CochainComplex.Plus.ι D).obj (P.obj J)) =
    (DerivedCategory.homologyFunctorFactors D (q : ℤ)).hom.app
        ((CochainComplex.Plus.ι D).obj (P.obj I)) ≫
      HomologicalComplex.homologyMap ((F.mapHomologicalComplex (.up ℤ)).map φ.hom) (q : ℤ) at hn
  change (_ ≫ H.map a.hom ≫ (DerivedCategory.homologyFunctorFactors D (q : ℤ)).hom.app _) ≫ _ =
    _ ≫ H.map b.hom ≫ (DerivedCategory.homologyFunctorFactors D (q : ℤ)).hom.app _
  simp only [Category.assoc]
  erw [← hn, ← Category.assoc (H.map a.hom), ← H.map_comp, hab]

private lemma sectionClassComparison_eq_mapHomologyIso (k : CommRingCat.{u})
    [Subsingleton (Spec k)] (K : CochainComplex (Spec k).Modules ℤ) (n : ℤ) :
    letI := (spectrumSectionsExact k).2
    sectionClassComparison k K n = (K.sc n).mapHomologyIso (sections ⊤) := by
  letI := (spectrumSectionsExact k).2
  let E := sections (⊤ : (Spec k).Opens)
  let S := K.sc n
  let h := ShortComplex.LeftHomologyData.canonical S
  have hc : h.cyclesIso.hom = 𝟙 S.cycles := by
    apply (cancel_mono S.iCycles).mp
    exact h.cyclesIso_hom_comp_i.trans (Category.id_comp _).symm
  have hh : h.homologyIso = Iso.refl S.homology := by
    apply Iso.ext
    apply (cancel_epi S.homologyπ).mp
    rw [h.homologyπ_comp_homologyIso_hom, hc]
    change 𝟙 _ ≫ S.homologyπ = S.homologyπ ≫ 𝟙 _
    simp
  rw [h.mapHomologyIso_eq E, hh]
  exact (Iso.trans_refl _).symm

private def modelComparison {k : CommRingCat.{u}} [Subsingleton (Spec k)]
    {Y : Scheme.{u}} (b : Y ⟶ Spec k) (K : CochainComplex Y.Modules ℤ) (n : ℤ) :
    (baseScalars b ⊤).obj (((sections ⊤).mapHomologicalComplex (.up ℤ)).obj K |>.homology n) ≅
      (spectrumSections k).obj
        (((Scheme.Modules.pushforward b).mapHomologicalComplex (.up ℤ)).obj K |>.homology n) :=
  let W := ModuleCat.restrictScalars.{u} b.appTop.hom
  let V := ModuleCat.restrictScalars.{u} (Scheme.ΓSpecIso k).inv.hom
  let J := ((sections ⊤).mapHomologicalComplex (.up ℤ)).obj K
  let H := ((Scheme.Modules.pushforward b).mapHomologicalComplex (.up ℤ)).obj K
  (globalScalarsIso b).app _ ≪≫
    V.mapIso (((J.sc n).mapHomologyIso W).symm ≪≫ sectionClassComparison k H n)

set_option maxHeartbeats 1000000 in
private lemma modelComparison_naturality {k : CommRingCat.{u}} [Subsingleton (Spec k)]
    {Y : Scheme.{u}} (b : Y ⟶ Spec k) {K K' : CochainComplex Y.Modules ℤ} (f : K ⟶ K') (n : ℤ) :
    (baseScalars b ⊤).map (HomologicalComplex.homologyMap
      (((sections ⊤).mapHomologicalComplex (.up ℤ)).map f) n) ≫ (modelComparison b K' n).hom =
    (modelComparison b K n).hom ≫ (spectrumSections k).map
      (HomologicalComplex.homologyMap
        (((Scheme.Modules.pushforward b).mapHomologicalComplex (.up ℤ)).map f) n) := by
  let E := sections (⊤ : (Spec k).Opens)
  letI : PreservesFiniteColimits E := (spectrumSectionsExact k).2
  let G := sections (⊤ : Y.Opens)
  let P := Scheme.Modules.pushforward b
  let W := ModuleCat.restrictScalars.{u} b.appTop.hom
  let V := ModuleCat.restrictScalars.{u} (Scheme.ΓSpecIso k).inv.hom
  let g := (G.mapHomologicalComplex (.up ℤ)).map f
  let p := (P.mapHomologicalComplex (.up ℤ)).map f
  let i := (HomologicalComplex.shortComplexFunctor _ (.up ℤ) n).map g
  let j := (HomologicalComplex.shortComplexFunctor _ (.up ℤ) n).map p
  let SG := ((G.mapHomologicalComplex (.up ℤ)).obj K).sc n
  let SG' := ((G.mapHomologicalComplex (.up ℤ)).obj K').sc n
  let SP := ((P.mapHomologicalComplex (.up ℤ)).obj K).sc n
  let SP' := ((P.mapHomologicalComplex (.up ℤ)).obj K').sc n
  let w := SG.mapHomologyIso W
  let w' := SG'.mapHomologyIso W
  let e := SP.mapHomologyIso E
  let e' := SP'.mapHomologyIso E
  let hG := ShortComplex.homologyMap i
  let hP := ShortComplex.homologyMap j
  let B := baseScalars b ⊤
  let c := (globalScalarsIso b).hom.app SG.homology
  let c' := (globalScalarsIso b).hom.app SG'.homology
  have hw : W.map hG ≫ w'.inv = w.inv ≫ ShortComplex.homologyMap (E.mapShortComplex.map j) :=
    ShortComplex.mapHomologyIso_inv_naturality i W
  have he : ShortComplex.homologyMap (E.mapShortComplex.map j) ≫ e'.hom = e.hom ≫ E.map hP :=
    ShortComplex.mapHomologyIso_hom_naturality j E
  have hs : B.map hG ≫ c' = c ≫ V.map (W.map hG) :=
    (globalScalarsIso b).hom.naturality hG
  have hm : W.map hG ≫ (w'.inv ≫ e'.hom) = (w.inv ≫ e.hom) ≫ E.map hP := by
    rw [← Category.assoc, hw, Category.assoc, he, ← Category.assoc]
  have hv : V.map (W.map hG) ≫ V.map (w'.inv ≫ e'.hom) =
      V.map (w.inv ≫ e.hom) ≫ V.map (E.map hP) :=
    (V.map_comp _ _).symm.trans ((congrArg V.map hm).trans (V.map_comp _ _))
  change B.map hG ≫ c' ≫
        V.map (w'.inv ≫ (sectionClassComparison k ((P.mapHomologicalComplex (.up ℤ)).obj K') n).hom) =
    (c ≫ V.map (w.inv ≫ (sectionClassComparison k ((P.mapHomologicalComplex (.up ℤ)).obj K) n).hom)) ≫
      V.map (E.map hP)
  erw [sectionClassComparison_eq_mapHomologyIso k ((P.mapHomologicalComplex (.up ℤ)).obj K') n,
    sectionClassComparison_eq_mapHomologyIso k ((P.mapHomologicalComplex (.up ℤ)).obj K) n]
  change B.map hG ≫ c' ≫ V.map (w'.inv ≫ e'.hom) =
    (c ≫ V.map (w.inv ≫ e.hom)) ≫ V.map (E.map hP)
  calc
    _ = (B.map hG ≫ c') ≫ V.map (w'.inv ≫ e'.hom) := (Category.assoc _ _ _).symm
    _ = (c ≫ V.map (W.map hG)) ≫ V.map (w'.inv ≫ e'.hom) :=
      congrArg (· ≫ V.map (w'.inv ≫ e'.hom)) hs
    _ = c ≫ (V.map (W.map hG) ≫ V.map (w'.inv ≫ e'.hom)) := Category.assoc _ _ _
    _ = c ≫ (V.map (w.inv ≫ e.hom) ≫ V.map (E.map hP)) := congrArg (c ≫ ·) hv
    _ = _ := (Category.assoc _ _ _).symm

private def comparisonOnModel {k : CommRingCat.{u}} [Subsingleton (Spec k)] {Y : Scheme.{u}}
    (b : Y ⟶ Spec k) (N : Y.Modules) (q : ℕ) (I : CochainComplex.Plus Y.Modules)
    (ι : (stalkComplex Y.Modules).obj N ⟶ I) (hι : QuasiIso ι.hom)
    (hI : ∀ i, Injective (I.obj.X i)) :
    (baseCohomology b ⊤ q).obj N ≅ (spectrumSections k).obj ((higherDirectImage b q).obj N) :=
  (baseScalars b ⊤).mapIso (resolutionModelIso (sections ⊤) I ι hι hI q) ≪≫
    modelComparison b I.obj (q : ℤ) ≪≫
    (spectrumSections k).mapIso (resolutionModelIso (Scheme.Modules.pushforward b) I ι hι hI q).symm

private lemma comparisonOnModel_eq {k : CommRingCat.{u}} [Subsingleton (Spec k)]
    {Y : Scheme.{u}} (b : Y ⟶ Spec k) (N : Y.Modules) (q : ℕ) (I J : CochainComplex.Plus Y.Modules)
    (ι : (stalkComplex Y.Modules).obj N ⟶ I) (κ : (stalkComplex Y.Modules).obj N ⟶ J)
    (hι : QuasiIso ι.hom) (hκ : QuasiIso κ.hom)
    (hI : ∀ i, Injective (I.obj.X i)) (hJ : ∀ i, Injective (J.obj.X i)) :
    comparisonOnModel b N q I ι hι hI = comparisonOnModel b N q J κ hκ hJ := by
  let G := sections (⊤ : Y.Opens)
  let P := Scheme.Modules.pushforward b
  let E := spectrumSections k
  let B := baseScalars b ⊤
  let ei := resolutionModelIso P I ι hι hI q
  let ej := resolutionModelIso P J κ hκ hJ q
  let gi := resolutionModelIso G I ι hι hI q
  let gj := resolutionModelIso G J κ hκ hJ q
  obtain ⟨f, hf⟩ := exists_model_map I J ι κ hι hJ
  have hg := resolutionModelIso_comp G I J ι κ hι hκ hI hJ f hf q
  have hp := resolutionModelIso_comp P I J ι κ hι hκ hI hJ f hf q
  have hp' : ei.inv ≫ ej.hom =
      HomologicalComplex.homologyMap ((P.mapHomologicalComplex (.up ℤ)).map f.hom) (q : ℤ) := by
    change ei.hom ≫ _ = ej.hom at hp
    rw [← hp, Iso.inv_hom_id_assoc]
  apply Iso.ext
  apply (cancel_mono (E.map ej.hom)).mp
  change (B.map gi.hom ≫ (modelComparison b I.obj (q : ℤ)).hom ≫ E.map ei.inv) ≫ E.map ej.hom =
    (B.map gj.hom ≫ (modelComparison b J.obj (q : ℤ)).hom ≫ E.map ej.inv) ≫ E.map ej.hom
  simp only [Category.assoc, ← Functor.map_comp, hp', Iso.inv_hom_id]
  rw [← modelComparison_naturality b f.hom (q : ℤ), ← Category.assoc, ← B.map_comp, hg]
  erw [E.map_id, Category.comp_id]

/-- The global section identification, independent of the choice of injective model. -/
def derivedGlobalSectionsIso {k : CommRingCat.{u}} [Subsingleton (Spec k)] {Y : Scheme.{u}}
    (b : Y ⟶ Spec k) (N : Y.Modules) (q : ℕ) :
    (baseCohomology b ⊤ q).obj N ≅ (spectrumSections k).obj ((higherDirectImage b q).obj N) :=
  let J := InjectiveResolution.of N
  comparisonOnModel b N q (natResolutionPlus J) (natResolutionPlusι J)
    (inferInstanceAs (QuasiIso J.ι')) (fun i => inferInstanceAs (Injective (J.cochainComplex.X i)))


theorem derivedGlobalSections : derivedGlobalSectionsType.{u} := by
  intro k _ Y b N q
  refine ⟨derivedGlobalSectionsIso b N q, ?_⟩
  intro I ι hι hI
  let J := InjectiveResolution.of N
  have hd := comparisonOnModel_eq b N q (natResolutionPlus J) I (natResolutionPlusι J) ι
    (inferInstanceAs (QuasiIso J.ι'))
      hι (fun i => inferInstanceAs (Injective (J.cochainComplex.X i))) hI
  change (comparisonOnModel b N q (natResolutionPlus J) (natResolutionPlusι J) _ _).hom = _
  rw [hd]
  let P := Scheme.Modules.pushforward b
  let G := sections (⊤ : Y.Opens)
  let W := ModuleCat.restrictScalars.{u} b.appTop.hom
  let V := ModuleCat.restrictScalars.{u} (Scheme.ΓSpecIso k).inv.hom
  let K := (G.mapHomologicalComplex (.up ℤ)).obj I.obj
  let H := (P.mapHomologicalComplex (.up ℤ)).obj I.obj
  let e₀ := resolutionModelIso G I ι hι hI q
  let e₁ := resolutionModelIso P I ι hι hI q
  let c := ((K.sc (q : ℤ)).mapHomologyIso W).symm
  change (baseScalars b ⊤).map e₀.hom ≫ ((globalScalarsIso b).hom.app _ ≫
      V.map (c.hom ≫ (sectionClassComparison k H (q : ℤ)).hom)) ≫
        V.map ((sections ⊤).map e₁.inv) =
    (baseScalars b ⊤).map e₀.hom ≫ (globalScalarsIso b).hom.app _ ≫
      V.map (c.hom ≫ sectionClassMap ⊤ H (q : ℤ) ≫ (sections ⊤).map e₁.inv)
  rw [sectionClassComparison_hom]
  simp only [Category.assoc, Functor.map_comp]

end ResolutionIndependence


section Residue

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

variable {S : Scheme.{u}} (s : S)

local notation "kₛ" => S.residueField s
local notation "gₛ" => S.fromSpecResidueField s
local notation "Pₛ" => Scheme.Modules.pushforward gₛ
local notation "Lₛ" => Scheme.Modules.pullback gₛ
local notation "Eₛ" => spectrumSections kₛ
private abbrev residueRestrict :
    ModuleCat.{u} kₛ ⥤ ModuleCat.{u} (S.presheaf.stalk s) :=
  ModuleCat.restrictScalars (S.residue s).hom

local notation "Vₛ" => residueRestrict s

private lemma residue_appLE (U : S.Opens) (hs : s ∈ U) :
    (gₛ).appLE U ⊤ (top_le_residue_preimage s U hs) =
      S.presheaf.germ U s hs ≫ S.residue s ≫ (Scheme.ΓSpecIso kₛ).inv := by
  let j := Spec.map (S.residue s)
  let f := S.fromSpecStalk s
  let W := f ⁻¹ᵁ U
  let h : ⊤ ≤ j ⁻¹ᵁ W := top_le_residue_preimage s U hs
  have h₁ : (Spec (S.presheaf.stalk s)).presheaf.map (homOfLE (le_top : W ≤ ⊤)).op ≫
      j.appLE W ⊤ h = j.appTop :=
    (j.map_appLE h (homOfLE (le_top : W ≤ ⊤)).op).trans
      (j.app_eq_appLE (U := ⊤)).symm
  calc
    _ = f.app U ≫ j.appLE W ⊤ h := Scheme.Hom.comp_appLE j f U ⊤ _
    _ = _ := by
      have hf : f.app U = S.presheaf.germ U s hs ≫
          (Scheme.ΓSpecIso (S.presheaf.stalk s)).inv ≫
            (Spec (S.presheaf.stalk s)).presheaf.map (homOfLE (le_top : W ≤ ⊤)).op :=
        S.fromSpecStalk_app hs
      rw [hf]
      simp only [Category.assoc]
      rw [h₁]
      exact congrArg (S.presheaf.germ U s hs ≫ ·)
        (Scheme.ΓSpecIso_inv_naturality (S.residue s)).symm

private lemma residue_preimage_eq_bot (U : S.Opens) (hs : s ∉ U) :
    gₛ ⁻¹ᵁ U = ⊥ := by
  apply bot_unique
  intro x hx
  change (gₛ) x ∈ U at hx
  exact (hs (by simpa only [Scheme.fromSpecResidueField_apply] using hx)).elim

/-- On a neighborhood of the image point restriction to the full spectrum is invertible. -/
private def pointValues (Q : (Spec kₛ).Modules) (U : S.Opens) (hs : s ∈ U) :
    (((Pₛ).obj Q).val.obj (op U)) ≃+ (Q.val.obj (op ⊤)) := by
  let h := top_le_residue_preimage s U hs
  letI : IsIso (homOfLE h) := homOfLE_isIso_of_eq h (top_unique h).symm
  exact (Q.val.presheaf.mapIso (asIso (homOfLE h).op)).addCommGroupIsoToAddEquiv

private lemma pointValues_apply (Q : (Spec kₛ).Modules) (U : S.Opens) (hs : s ∈ U)
    (x : ((Pₛ).obj Q).val.obj (op U)) :
    pointValues s Q U hs x = Q.val.map (homOfLE (top_le_residue_preimage s U hs)).op x :=
  rfl

private lemma pointValues_smul (Q : (Spec kₛ).Modules) (U : S.Opens) (hs : s ∈ U)
    (r : Γ(S, U)) (x : Γ((Pₛ).obj Q, U)) :
    pointValues s Q U hs (r • x) =
      ((Scheme.ΓSpecIso kₛ).inv
        ((S.residue s) (S.presheaf.germ U s hs r))) • (pointValues s Q U hs x : Γ(Q, ⊤)) := by
  let t := homOfLE (top_le_residue_preimage s U hs)
  let y : Γ(Q, (gₛ) ⁻¹ᵁ U) := x
  have h := Q.map_smul t ((gₛ).app U r) y
  change Q.presheaf.map t.op ((gₛ).app U r • y) =
    ((Scheme.ΓSpecIso kₛ).inv
      ((S.residue s) (S.presheaf.germ U s hs r))) • Q.presheaf.map t.op y
  refine h.trans (congrArg (fun a : Γ(Spec kₛ, ⊤) => a • Q.presheaf.map t.op y) ?_)
  exact congr($(residue_appLE s U hs) r)

private lemma pointValues_res (Q : (Spec kₛ).Modules) {U V : S.Opens}
    (i : op U ⟶ op V) (hs : s ∈ V) (x : ((Pₛ).obj Q).val.obj (op U)) :
    pointValues s Q V hs (((Pₛ).obj Q).val.map i x) = pointValues s Q U (i.unop.le hs) x := by
  let α := ((Opens.map (gₛ).base).map i.unop).op
  let β := (homOfLE (top_le_residue_preimage s V hs)).op
  let γ := (homOfLE (top_le_residue_preimage s U (i.unop.le hs))).op
  change Q.val.map β (Q.val.map α x) = Q.val.map γ x
  exact (Q.val.map_comp_apply α β x).symm.trans
    (Q.val.congr_map_apply (Subsingleton.elim (α ≫ β) γ) x)

private lemma pointValues_naturality {Q Q' : (Spec kₛ).Modules} (a : Q ⟶ Q')
    (U : S.Opens) (hs : s ∈ U) (x : ((Pₛ).obj Q).val.obj (op U)) :
    pointValues s Q' U hs (((Pₛ).map a).app U x) =
      (Eₛ).map a (pointValues s Q U hs x) :=
  (PresheafOfModules.naturality_apply a.val (homOfLE (top_le_residue_preimage s U hs)).op x).symm

private lemma pointValues_empty (Q : (Spec kₛ).Modules) (U : S.Opens) (hs : s ∉ U) :
    Subsingleton (((Pₛ).obj Q).val.obj (op U)) := by
  change Subsingleton (Q.val.obj (op (gₛ ⁻¹ᵁ U)))
  rw [residue_preimage_eq_bot s U hs]
  exact bottomSectionsSubsingleton Q

/-- Restricting the image of each section to the residue point descends to the additive stalk. -/
private def pointGermAdd {R : S.Modules} {Q : (Spec kₛ).Modules} (a : R ⟶ (Pₛ).obj Q) :
    TopCat.Presheaf.stalk R.val.presheaf s ⟶ Q.val.presheaf.obj (op ⊤) :=
  colimit.desc ((OpenNhds.inclusion s).op ⋙ R.val.presheaf)
    { pt := Q.val.presheaf.obj (op ⊤)
      ι :=
        { app U := AddCommGrpCat.ofHom
            ((pointValues s Q U.unop.1 U.unop.2).toAddMonoidHom.comp
              (a.app U.unop.1).hom)
          naturality := by
            intro U V i
            ext x
            let m := (OpenNhds.inclusion s).op.map i
            change pointValues s Q V.unop.1 V.unop.2
                (a.app V.unop.1 (R.val.map m x)) =
              pointValues s Q U.unop.1 U.unop.2 (a.app U.unop.1 x)
            rw [show a.app V.unop.1 (R.val.map m x) = ((Pₛ).obj Q).val.map m (a.app U.unop.1 x)
              from PresheafOfModules.naturality_apply a.val m x]
            exact pointValues_res s Q m V.unop.2 _ } }

private lemma pointGermAdd_germ {R : S.Modules} {Q : (Spec kₛ).Modules} (a : R ⟶ (Pₛ).obj Q)
    (U : S.Opens) (hs : s ∈ U) (x : R.val.obj (op U)) :
    pointGermAdd s a (TopCat.Presheaf.germ R.val.presheaf U s hs x) = pointValues s Q U hs (a.app U x) := by
  change ((colimit.ι ((OpenNhds.inclusion s).op ⋙ R.val.presheaf) (op (⟨U, hs⟩ : OpenNhds s))) ≫
    colimit.desc _ _) x = _
  rw [colimit.ι_desc]
  rfl

private def pointGermMap {R : S.Modules} {Q : (Spec kₛ).Modules} (a : R ⟶ (Pₛ).obj Q) :
    moduleAtPoint s R ⟶ (Vₛ).obj ((Eₛ).obj Q) :=
  ModuleCat.ofHom (X := moduleAtPoint s R) (Y := (Vₛ).obj ((Eₛ).obj Q))
    { toFun := pointGermAdd s a
      map_add' := map_add _
      map_smul' := by
        intro r x
        obtain ⟨U, hU, r₀, hr⟩ := S.presheaf.exists_germ_eq r
        obtain ⟨V, hVU, hV, x₀, hx⟩ := TopCat.Presheaf.exists_le_germ_eq R.val.presheaf x hU
        let r₁ := S.presheaf.map (homOfLE hVU).op r₀
        have hr₁ : S.presheaf.germ V s hV r₁ = r :=
          (TopCat.Presheaf.germ_res_apply S.presheaf (homOfLE hVU) s hV r₀).trans hr
        rw [← hr₁, ← hx]
        have hg := PresheafOfModules.germ_smul (R := S.presheaf) R.val s V hV r₁ x₀
        change pointGermAdd s a (S.presheaf.germ V s hV r₁ •
            (TopCat.Presheaf.germ R.val.presheaf V s hV x₀ : moduleAtPoint s R)) =
          (Q.smul (U := ⊤)
            ((Scheme.ΓSpecIso kₛ).inv ((S.residue s) (S.presheaf.germ V s hV r₁)))).asHom.hom
            (pointGermAdd s a (TopCat.Presheaf.germ R.val.presheaf V s hV x₀))
        rw [← hg, pointGermAdd_germ, pointGermAdd_germ]
        exact (congrArg (pointValues s Q V hV) (a.app_smul r₁ x₀)).trans
          (pointValues_smul s Q V hV r₁ (a.app V x₀)) }

private lemma pointGermMap_germ {R : S.Modules} {Q : (Spec kₛ).Modules} (a : R ⟶ (Pₛ).obj Q)
    (U : S.Opens) (hs : s ∈ U) (x : R.val.obj (op U)) :
    pointGermMap s a (TopCat.Presheaf.germ R.val.presheaf U s hs x) = pointValues s Q U hs (a.app U x) :=
  pointGermAdd_germ s a U hs x

private def pointLiftApp {R : S.Modules} {Q : (Spec kₛ).Modules}
    (a : moduleAtPoint s R ⟶ (Vₛ).obj ((Eₛ).obj Q)) (U : S.Opens) :
    R.val.obj (op U) ⟶ ((Pₛ).obj Q).val.obj (op U) := by
  classical
  by_cases hs : s ∈ U
  · let e := pointValues s Q U hs
    refine ModuleCat.ofHom (X := R.val.obj (op U)) (Y := ((Pₛ).obj Q).val.obj (op U))
      { toFun := fun x => e.symm (a (TopCat.Presheaf.germ R.val.presheaf U s hs x))
        map_add' := fun x y => by simp only [map_add]
        map_smul' := ?_ }
    intro r x
    apply e.injective
    change e (e.symm (a (TopCat.Presheaf.germ R.val.presheaf U s hs (r • x)))) =
      e (r • e.symm (a (TopCat.Presheaf.germ R.val.presheaf U s hs x)))
    rw [AddEquiv.apply_symm_apply, show e = pointValues s Q U hs from rfl,
      pointValues_smul, AddEquiv.apply_symm_apply]
    rw [R.val.germ_smul]
    exact a.hom.map_smul _ _
  · exact 0

private lemma pointLiftApp_value {R : S.Modules} {Q : (Spec kₛ).Modules}
    (a : moduleAtPoint s R ⟶ (Vₛ).obj ((Eₛ).obj Q)) (U : S.Opens) (hs : s ∈ U)
    (x : R.val.obj (op U)) :
    pointValues s Q U hs (pointLiftApp s a U x) = a (TopCat.Presheaf.germ R.val.presheaf U s hs x) := by
  classical
  unfold pointLiftApp
  rw [dite_eq_left hs]
  exact (pointValues s Q U hs).apply_symm_apply _

/-- A linear map out of the stalk defines a morphism to the actual point pushforward. -/
private def pointLift {R : S.Modules} {Q : (Spec kₛ).Modules}
    (a : moduleAtPoint s R ⟶ (Vₛ).obj ((Eₛ).obj Q)) : R ⟶ (Pₛ).obj Q :=
  ⟨{ app U := pointLiftApp s a U.unop
     naturality := by
       intro U V i
       ext x
       change pointLiftApp s a V.unop (R.val.map i x) =
         ((Pₛ).obj Q).val.map i (pointLiftApp s a U.unop x)
       by_cases hs : s ∈ V.unop
       · let hU := i.unop.le hs
         apply (pointValues s Q V.unop hs).injective
         have h₁ := pointLiftApp_value s a V.unop hs (R.val.map i x)
         have h₂ := (pointValues_res s Q i hs (pointLiftApp s a U.unop x)).trans
           (pointLiftApp_value s a U.unop hU x)
         exact h₁.trans ((congrArg a
           (TopCat.Presheaf.germ_res_apply R.val.presheaf i.unop s hs x)).trans h₂.symm)
       · exact (pointValues_empty s Q V.unop hs).elim _ _ }⟩

private def pointHomEquiv (R : S.Modules) (Q : (Spec kₛ).Modules) :
    (R ⟶ (Pₛ).obj Q) ≃ (moduleAtPoint s R ⟶ (Vₛ).obj ((Eₛ).obj Q)) where
  toFun := pointGermMap s
  invFun := pointLift s
  left_inv a := by
    apply Scheme.Modules.hom_ext
    intro U
    ext x
    change pointLiftApp s (pointGermMap s a) U x = a.app U x
    by_cases hs : s ∈ U
    · apply (pointValues s Q U hs).injective
      exact (pointLiftApp_value s (pointGermMap s a) U hs x).trans
        (pointGermMap_germ s a U hs x)
    · exact (pointValues_empty s Q U hs).elim _ _
  right_inv a := by
    ext x
    obtain ⟨U, hs, y, rfl⟩ := TopCat.Presheaf.exists_germ_eq R.val.presheaf x
    exact (pointGermMap_germ s (pointLift s a) U hs y).trans (pointLiftApp_value s a U hs y)

private abbrev residueExtend :
    ModuleCat.{u} (S.presheaf.stalk s) ⥤ ModuleCat.{u} kₛ :=
  ModuleCat.extendScalars (S.residue s).hom

private abbrev residueAdjunction : residueExtend s ⊣ residueRestrict s :=
  ModuleCat.extendRestrictScalarsAdj (S.residue s).hom

local notation "Tₛ" => residueExtend s
local notation "Aₛ" => residueAdjunction s
local notation "Bₛ" => Scheme.Modules.pullbackPushforwardAdjunction gₛ

private def residueHomEquiv (R : S.Modules) (Q : (Spec kₛ).Modules) :
    ((Lₛ).obj R ⟶ Q) ≃ ((Tₛ).obj (moduleAtPoint s R) ⟶ (Eₛ).obj Q) :=
  ((Bₛ).homEquiv R Q).trans ((pointHomEquiv s R Q).trans ((Aₛ).homEquiv _ _).symm)

private def residuePullbackHom (R : S.Modules) :
    (Tₛ).obj (moduleAtPoint s R) ⟶ (Eₛ).obj ((Lₛ).obj R) :=
  residueHomEquiv s R ((Lₛ).obj R) (𝟙 _)

private lemma residueHomEquiv_germ {R : S.Modules} {Q : (Spec kₛ).Modules} (a : (Lₛ).obj R ⟶ Q)
    (U : S.Opens) (hs : s ∈ U) (x : R.val.obj (op U)) :
    ((Aₛ).homEquiv _ _ (residueHomEquiv s R Q a)) (TopCat.Presheaf.germ R.val.presheaf U s hs x) =
      pointValues s Q U hs (((Bₛ).homEquiv _ _ a).app U x) := by
  change (Aₛ).homEquiv _ _ (((Aₛ).homEquiv _ _).symm
    (pointGermMap s ((Bₛ).homEquiv _ _ a))) _ = _
  rw [Equiv.apply_symm_apply]
  exact pointGermMap_germ s _ _ _ _

private lemma residueHomEquiv_apply {R : S.Modules} {Q : (Spec kₛ).Modules} (a : (Lₛ).obj R ⟶ Q) :
    residueHomEquiv s R Q a = residuePullbackHom s R ≫ (Eₛ).map a := by
  apply ((Aₛ).homEquiv _ _).injective
  rw [(Aₛ).homEquiv_naturality_right]
  ext x
  obtain ⟨U, hs, y, rfl⟩ := TopCat.Presheaf.exists_germ_eq R.val.presheaf x
  change ((Aₛ).homEquiv _ _ (residueHomEquiv s R Q a)) (TopCat.Presheaf.germ R.val.presheaf U s hs y) =
    (Eₛ).map a (((Aₛ).homEquiv _ _ (residueHomEquiv s R ((Lₛ).obj R) (𝟙 _)))
      (TopCat.Presheaf.germ R.val.presheaf U s hs y))
  erw [residueHomEquiv_germ, residueHomEquiv_germ, (Bₛ).homEquiv_unit, (Bₛ).homEquiv_unit]
  simp only [CategoryTheory.Functor.map_id, Scheme.Modules.Hom.comp_app,
    ConcreteCategory.comp_apply]
  exact pointValues_naturality s a U hs _

private lemma residuePullbackHom_isIso (R : S.Modules) : IsIso (residuePullbackHom s R) := by
  let E := Eₛ
  letI : E.IsEquivalence := by
    change (moduleSpecΓFunctor (R := kₛ)).IsEquivalence
    exact spectrumSectionsEquivalence kₛ
  let F := Functor.FullyFaithful.ofFullyFaithful E
  let m := residuePullbackHom s R
  have hQ (Q : (Spec kₛ).Modules) :
      Function.Bijective (fun a : E.obj ((Lₛ).obj R) ⟶ E.obj Q => m ≫ a) := by
    have h := (F.homEquiv.symm.trans (residueHomEquiv s R Q)).bijective
    have he (a : E.obj ((Lₛ).obj R) ⟶ E.obj Q) :
        (residueHomEquiv s R Q) (F.homEquiv.symm a) = m ≫ a :=
      (residueHomEquiv_apply s (F.homEquiv.symm a)).trans
        (congrArg (m ≫ ·) (F.homEquiv.apply_symm_apply a))
    exact (funext he) ▸ h
  let Q := E.objPreimage ((Tₛ).obj (moduleAtPoint s R))
  let e := E.objObjPreimageIso ((Tₛ).obj (moduleAtPoint s R))
  obtain ⟨a, ha⟩ := (hQ Q).surjective e.inv
  change m ≫ a = e.inv at ha
  have hleft : m ≫ (a ≫ e.hom) = 𝟙 _ := by
    rw [← Category.assoc, ha, Iso.inv_hom_id]
  refine ⟨a ≫ e.hom, hleft, (hQ ((Lₛ).obj R)).injective ?_⟩
  change m ≫ ((a ≫ e.hom) ≫ m) = m ≫ 𝟙 _
  rw [← Category.assoc, hleft, Category.id_comp, Category.comp_id]

/-- The canonical scalar extension of the module stalk to the residue field. -/
def residuePullbackIso (R : S.Modules) :
    (Tₛ).obj (moduleAtPoint s R) ≅ (Eₛ).obj ((Lₛ).obj R) :=
  letI := residuePullbackHom_isIso s R
  asIso (residuePullbackHom s R)

lemma residuePullbackIso_germ (R : S.Modules) (U : S.Opens) (hs : s ∈ U)
    (x : R.val.obj (op U)) :
    ((Aₛ).homEquiv _ _ (residuePullbackIso s R).hom) (TopCat.Presheaf.germ R.val.presheaf U s hs x) =
      ((Lₛ).obj R).val.map (homOfLE (top_le_residue_preimage s U hs)).op
        (((Bₛ).unit.app R).app U x) := by
  change ((Aₛ).homEquiv _ _ (residueHomEquiv s R ((Lₛ).obj R) (𝟙 _)))
    (TopCat.Presheaf.germ R.val.presheaf U s hs x) = _
  erw [residueHomEquiv_germ, (Bₛ).homEquiv_unit, CategoryTheory.Functor.map_id, Category.comp_id]
  exact pointValues_apply s _ U hs _

theorem residuePullback : residuePullbackType.{u} :=
  fun s R => ⟨residuePullbackIso s R, residuePullbackIso_germ s R⟩

end Residue

end SchemeFoundations.ResiduePointModuleComparison
