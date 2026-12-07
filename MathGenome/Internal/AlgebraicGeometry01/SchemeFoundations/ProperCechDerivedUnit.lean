import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ProperCechDerivedUnit
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AffineCoverCohomology
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.HigherImageBaseChangeMap
import MathGenome.Internal.AdvancedHomologicalAlgebra.AdvancedHomologicalAlgebra.DerivedSectionsComposition
import Batteries.Tactic.OpenPrivate

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomologicalComplex
open LinearAlgebraicGroups.Specs.OrderedCechComparison
open LinearAlgebraicGroups.OrderedCechComparison
open Specs.SchemeFoundations.AffineCoverCohomology
open Specs.SchemeFoundations.ProperCechDerivedUnit
open Specs.AdvancedHomologicalAlgebra.RightDerivedComposition (comparisonValue)
open AdvancedHomologicalAlgebra.CechToCohomology (mapExtendIso intUnit_isIso)
open AdvancedHomologicalAlgebra.LieHochschildSerre (composition_unit_on_complex)

universe u

namespace SchemeFoundations.ProperCechDerivedUnit

attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false

open private intersectionAcyclic from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AffineCoverCohomology
open private ResolutionAugmentations resolutionAugmentations
  ResolutionAugmentations.a ResolutionAugmentations.b
  ResolutionAugmentations.quasiIso_a ResolutionAugmentations.quasiIso_b
  ResolutionAugmentations.row_components ResolutionAugmentations.column_components
  columnAxis_f columnAxis_f_assoc rowAxis columnAxis
  intEmbedding_at intEmbedding_not_negative iso_inv_hom_f_assoc
  columnIso columnIso_hom_f columnIso_hom_f_assoc rowIso rowIso_hom_f
  extendDouble_firstQuadrant
  IsSingleResolution IsSingleResolution.closed IsSingleResolution.quasiIso
  singleResolution_of_isZero singleResolution_extend singleQuasiIso
  cechZeroCycleAugmentation resolutionRow_exact_succ
  extendDoubleMap extendDoubleMap_f extendDoubleMap_f_assoc
  from MathGenome.Internal.LinearAlgebraicGroups.LinearAlgebraicGroups.Cohomology.OrderedCechComparison

open LinearAlgebraicGroups.CechFirstQuadrantTotalization
open LinearAlgebraicGroups.CechFirstQuadrantTotalization.Specs
  (RowComponents ColumnComponents TotalMapComponents mapBicomplex)

private abbrev extendPlus {C : Type*} [Category* C] [Abelian C]
    (K : CochainComplex C ℕ) : CochainComplex.Plus C :=
  ⟨K.extend intEmbedding, 0, inferInstance⟩

private def extendPlusMap {C : Type*} [Category* C] [Abelian C]
    {K L : CochainComplex C ℕ} (a : K ⟶ L) :
    extendPlus K ⟶ extendPlus L :=
  (CochainComplex.plus C).homMk (extendMap a intEmbedding)

private def extendTo {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] (R : C ⥤ D) [R.Additive]
    {K : CochainComplex D ℕ} {L : CochainComplex C ℕ}
    (d : K ⟶ (R.mapHomologicalComplex (.up ℕ)).obj L) :
    K.extend intEmbedding ⟶ (R.mapHomologicalComplex (.up ℤ)).obj (L.extend intEmbedding) :=
  extendMap d intEmbedding ≫ (mapExtendIso R L intEmbedding).inv

set_option maxHeartbeats 500000 in
@[reassoc]
private lemma extendTo_f {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] (R : C ⥤ D) [R.Additive]
    {K : CochainComplex D ℕ} {L : CochainComplex C ℕ}
    (d : K ⟶ (R.mapHomologicalComplex (.up ℕ)).obj L) (n : ℕ) :
    (extendTo R d).f (n : ℤ) ≫ R.map (L.extendXIso intEmbedding (intEmbedding_at n)).hom =
      (K.extendXIso intEmbedding (intEmbedding_at n)).hom ≫ d.f n := by
  have hh := AdvancedHomologicalAlgebra.CechToCohomology.mapExtendIso_hom_f
      R L intEmbedding (intEmbedding_at n)
  rw [← hh, extendTo, comp_f, Category.assoc, iso_inv_hom_f_assoc,
    extendMap_f d _ (intEmbedding_at n)]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

private abbrev double {A : CommRingCat.{u}} {X : Scheme.{u}} (p : X ⟶ Spec A)
    {J : Type u} [LinearOrder J] (U : J → X.Opens) (K : CochainComplex X.Modules ℕ) :=
  extendDouble (resolutionDouble (X := Over.mk p) U K)

private abbrev global {A : CommRingCat.{u}} {X : Scheme.{u}} (p : X ⟶ Spec A)
    (K : CochainComplex X.Modules ℕ) :=
  ((sectionsFunctor (Over.mk p)).mapHomologicalComplex (.up ℕ)).obj K

private lemma total_strictlyGE {A : CommRingCat.{u}}
    (T : HomologicalComplex₂ (ModuleCat.{u} A) (.up ℤ) (.up ℤ))
    (hT : LinearAlgebraicGroups.CechFirstQuadrantTotalization.Specs.FirstQuadrant T) :
    CochainComplex.IsStrictlyGE (T.total (.up ℤ)) 0 := by
  rw [CochainComplex.isStrictlyGE_iff]
  intro n hn
  rw [IsZero.iff_id_eq_zero]
  apply HomologicalComplex₂.total.hom_ext
  intro i j hij
  have h : i + j = n := hij
  have hzero := hT i j (by omega : i < 0 ∨ j < 0)
  exact hzero.eq_of_src _ _

private abbrev totalPlus {A : CommRingCat.{u}} {X : Scheme.{u}} (p : X ⟶ Spec A)
    {J : Type u} [LinearOrder J] (U : J → X.Opens) (K : CochainComplex X.Modules ℕ) :
    CochainComplex.Plus (ModuleCat.{u} A) :=
  ⟨(double p U K).total (.up ℤ), 0,
    total_strictlyGE _ (extendDouble_firstQuadrant _)⟩

section Rows

variable {A : CommRingCat.{u}} {X : Scheme.{u}} (p : X ⟶ Spec A)
  {J : Type u} [LinearOrder J] (U : J → X.Opens) (K : CochainComplex X.Modules ℕ)

private def rowAxisOfComplex :
    (global p K).extend intEmbedding ⟶ (double p U K).X 0 :=
  extendMap (sectionComplexAugmentation (X := Over.mk p) U K) intEmbedding ≫
    (columnIso (resolutionDouble (X := Over.mk p) U K) 0).inv

@[reassoc]
private lemma rowAxisOfComplex_f (q : ℕ) :
    (rowAxisOfComplex p U K).f (q : ℤ) ≫
        (doubleComponentIso (resolutionDouble (X := Over.mk p) U K) 0 q).hom =
      ((global p K).extendXIso intEmbedding (intEmbedding_at q)).hom ≫
        sectionAugmentation (X := Over.mk p) U (K.X q) := by
  rw [← columnIso_hom_f, rowAxisOfComplex, comp_f, Category.assoc, iso_inv_hom_f_assoc,
    extendMap_f _ _ (intEmbedding_at q)]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rfl

set_option maxHeartbeats 600000 in
private lemma rowAxisOfComplex_resolves [Finite J] (hU : (⨆ i, U i) = ⊤)
    (hK : ∀ n, Injective (K.X n)) (q : ℤ) :
    IsSingleResolution ((double p U K).flip.X q) ((rowAxisOfComplex p U K).f q) := by
  by_cases hq : q < 0
  · exact singleResolution_of_isZero _
      ((global p K).isZero_extend_X intEmbedding q (intEmbedding_not_negative q hq))
      (fun i => extendDouble_firstQuadrant _ i q (Or.inr hq))
  · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ q)
    let M := K.X j
    have h : ∀ i, (ComplexShape.up ℕ).Rel 0 i →
        sectionAugmentation (X := Over.mk p) U M ≫
          (SheafCech (X := Over.mk p) U M).d 0 i = 0 := by
      intro i hi
      change 0 + 1 = i at hi
      subst i
      exact cechZeroAugmentation_closed (Over.mk p) U M
    have := cechZeroCycleAugmentation_isIso (Over.mk p) U hU M
    let T := SheafCech (X := Over.mk p) U M
    let a := sectionAugmentation (X := Over.mk p) U M
    have ha : cechZeroCycleAugmentation (Over.mk p) U M ≫ T.iCycles 0 = a := by
      rw [cechZeroCycleAugmentation, liftCycles_i]
    have hq := singleQuasiIso a h (cechZeroCycleAugmentation (Over.mk p) U M) ha
      (resolutionRow_exact_succ (X := Over.mk p) U hU M (hK j))
    apply singleResolution_extend h hq (rowIso (resolutionDouble (X := Over.mk p) U K) j)
      ((global p K).extendXIso intEmbedding (intEmbedding_at j))
    exact (congrArg ((rowAxisOfComplex p U K).f (j : ℤ) ≫ ·)
      (rowIso_hom_f _ 0 j)).trans (rowAxisOfComplex_f p U K j)

private def rowAugmentation [Finite J] (hU : (⨆ i, U i) = ⊤)
    (hK : ∀ n, Injective (K.X n)) :
    { a : (extendPlus (global p K)) ⟶ totalPlus p U K //
      QuasiIso a.hom ∧ RowComponents (double p U K) (rowAxisOfComplex p U K) a.hom } := by
  have hr := rowAxisOfComplex_resolves p U K hU hK
  have h := rowAssembly (double p U K) (extendDouble_firstQuadrant _)
    _ (rowAxisOfComplex p U K) (fun q => IsSingleResolution.closed (hr q))
    (fun q => IsSingleResolution.quasiIso (hr q))
  exact ⟨(CochainComplex.plus _).homMk h.choose, h.choose_spec⟩

end Rows


section Localization

private lemma isIso_Q {C : Type*} [Category* C] [Abelian C]
    {K L : CochainComplex.Plus C} (f : K ⟶ L) (h : QuasiIso f.hom) :
    IsIso (DerivedCategory.Plus.Q.map f) :=
  Localization.inverts _ (CochainComplex.Plus.quasiIso C) _ h

private lemma exactUnitOnComplex {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] [EnoughInjectives C] (R : C ⥤ D) [R.Additive]
    [PreservesFiniteLimits R] [PreservesFiniteColimits R] (K : CochainComplex.Plus C) :
    IsIso (R.rightDerivedFunctorPlusUnit.app K) := by
  haveI := AdvancedHomologicalAlgebra.DerivedSectionsComposition.exactUnitIso R
    ((HomotopyCategory.Plus.quotient C).obj K)
  simp only [Functor.rightDerivedFunctorPlusUnit_app]
  infer_instance

set_option maxHeartbeats 650000 in
private lemma exactPostcomposition {C D E : Type*}
    [Category* C] [Category* D] [Category* E] [Abelian C] [Abelian D] [Abelian E]
    [EnoughInjectives C] [EnoughInjectives D] (H : C ⥤ D) (R : D ⥤ E)
    [H.Additive] [R.Additive] [PreservesFiniteLimits R] [PreservesFiniteColimits R]
    {M : DerivedCategory.Plus C} (K : CochainComplex.Plus C) (e : M ≅ DerivedCategory.Plus.Q.obj K)
    (hK : ∀ n, Injective (K.obj.X n)) :
    IsIso ((comparisonValue H R).app M) := by
  apply (NatTrans.isIso_app_iff_of_iso (comparisonValue H R) e).mpr
  haveI := intUnit_isIso (H ⋙ R) K hK
  haveI := intUnit_isIso H K hK
  haveI := exactUnitOnComplex R (H.mapCochainComplexPlus.obj K)
  apply (isIso_comp_left_iff ((H ⋙ R).rightDerivedFunctorPlusUnit.app K) _).mp
  rw [composition_unit_on_complex]
  infer_instance

end Localization


section Models

open Specs.SchemeFoundations.HigherImageBaseChangeMap (Model)

private def extendMappedIso {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] (F : C ⥤ D) [F.Additive] (K : CochainComplex C ℕ) :
    F.mapCochainComplexPlus.obj (extendPlus K) ≅
      extendPlus ((F.mapHomologicalComplex (.up ℕ)).obj K) :=
  ObjectProperty.isoMk _ (mapExtendIso F K intEmbedding)

private def resolutionModel {C : Type*} [Category* C] [Abelian C] {M : C}
    (I : InjectiveResolution M) : Model M where
  complex := extendPlus I.cocomplex
  augmentation := (CochainComplex.plus C).homMk
    ((extendSingleIso intEmbedding M 0 0 (intEmbedding_at 0)).inv ≫
      extendMap I.ι intEmbedding)
  quasiIso := by dsimp; infer_instance
  injective n := by
    by_cases hn : n < 0
    · exact (I.cocomplex.isZero_extend_X intEmbedding n
        (intEmbedding_not_negative n hn)).injective
    · obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ n)
      exact Injective.of_iso (I.cocomplex.extendXIso intEmbedding (intEmbedding_at i)).symm
        (I.injective i)

/-- A map of a stalk complex into a nonnegative injective complex can be
recovered from its localization. The two terms in a cochain homotopy at
degree zero have zero source in degree one and zero target in degree minus one. -/
private lemma stalkMap_eq_of_Q_map_eq {C : Type*} [Category* C] [Abelian C]
    {F : C} {L : CochainComplex.Plus C} [L.obj.IsStrictlyGE 0]
    (hL : ∀ n, Injective (L.obj.X n))
    {a b : (Specs.SchemeFoundations.DerivedSchemeSections.stalkComplex C).obj F ⟶ L}
    (h : DerivedCategory.Plus.Q.map a = DerivedCategory.Plus.Q.map b) : a = b := by
  let Qh := DerivedCategory.Plus.Qh (C := C)
  let π := HomotopyCategory.Plus.quotient C
  let e := DerivedCategory.Plus.quotientCompQhIso C
  have hK := CochainComplex.isKInjective_of_injective L.obj 0
  have hq : Qh.map (π.map a) = Qh.map (π.map b) := by
    rw [← cancel_epi (e.hom.app _)]
    exact (e.hom.naturality a).symm.trans
      ((congrArg (· ≫ e.hom.app L) h).trans (e.hom.naturality b))
  have hap := (DerivedCategory.Plus.Qh_map_bijective_of_isKInjective
    (π.obj _) (π.obj L) hK).injective hq
  have hh := HomotopyCategory.homotopyOfEq a.hom b.hom
    ((HomotopyCategory.Plus.ι C).congr_map hap)
  apply (CochainComplex.plus C).ι.map_injective
  apply from_single_hom_ext
  have hd := hh.comm 0
  have hz := CochainComplex.isZero_of_isStrictlyGE L.obj 0 (-1) (by decide)
  have hneg : hh.hom 0 (-1) = 0 := hz.eq_of_tgt _ _
  have hdNext : dNext 0 hh.hom = 0 := by
    rw [dNext_eq hh.hom (show (ComplexShape.up ℤ).Rel 0 1 by decide)]
    change ((single C (.up ℤ) 0).obj F).d 0 1 ≫ hh.hom 1 0 = 0
    rw [single_obj_d, zero_comp]
  have hprev : prevD 0 hh.hom = 0 := by
    rw [prevD_eq hh.hom (show (ComplexShape.up ℤ).Rel (-1) 0 by decide)]
    rw [hneg, zero_comp]
  change a.hom.f 0 = b.hom.f 0
  simpa only [hdNext, hprev, zero_add] using hd

private def restrictExtendIso {C : Type*} [Category* C] [Abelian C]
    (K : CochainComplex.Plus C) [K.obj.IsStrictlyGE 0] :
    extendPlus (K.obj.restriction intEmbedding) ≅ K := by
  let L := K.obj.restriction intEmbedding
  have h : intEmbedding.HasLift (𝟙 L) := by
    intro i hi j hj
    have hj₀ : i = 0 := ((ComplexShape.boundaryGE_embeddingUpIntGE_iff 0 i).mp hi)
    subst i
    have hj' : j + 1 = 0 := hj
    exact (CochainComplex.isZero_of_isStrictlyGE K.obj 0 j (by omega)).eq_of_src _ _
  let f := intEmbedding.liftExtend (𝟙 L) h
  haveI (n : ℤ) : IsIso (f.f n) := by
    by_cases hn : n < 0
    · exact IsZero.isIso
        (CochainComplex.isZero_of_isStrictlyGE K.obj 0 n hn)
        (L.isZero_extend_X intEmbedding n (intEmbedding_not_negative n hn)) _
    · obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ n)
      dsimp only [f]
      rw [intEmbedding.liftExtend_f (𝟙 L) h (intEmbedding_at i)]
      infer_instance
  haveI := Hom.isIso_of_components f
  exact (ObjectProperty.isoMk _ (asIso f)).symm

end Models

section TotalMaps

open private totalMap totalMap_components
  from MathGenome.Internal.LinearAlgebraicGroups.LinearAlgebraicGroups.Cohomology.CechFirstQuadrantTotalization

variable {A B : CommRingCat.{u}} (R : ModuleCat.{u} B ⥤ ModuleCat.{u} A) [R.Additive]
  {K : HomologicalComplex₂ (ModuleCat.{u} A) (.up ℕ) (.up ℕ)}
  {L : HomologicalComplex₂ (ModuleCat.{u} B) (.up ℕ) (.up ℕ)}
  (m : K ⟶ ((R.mapHomologicalComplex (.up ℕ)).mapHomologicalComplex (.up ℕ)).obj L)

private abbrev totalMapOfDouble := totalMap R (extendDoubleMap R m)

set_option maxHeartbeats 600000 in
private lemma totalMapOfDouble_isIso
    (h : ∀ i j, IsIso ((m.f i).f j))
    (hc : ∀ n : ℤ, PreservesColimit
      (Discrete.functor ((extendDouble L).toGradedObject.mapObjFun
        (ComplexShape.π (.up ℤ) (.up ℤ) (.up ℤ)) n)) R) :
    IsIso (totalMapOfDouble R m) := by
  let T := extendDouble K
  let S := extendDouble L
  let π := ComplexShape.π (.up ℤ) (.up ℤ) (.up ℤ)
  let d := extendDoubleMap R m
  have hi (i j : ℤ) : IsIso ((d.f i).f j) := by
    by_cases hh : i < 0 ∨ j < 0
    · exact (extendDouble_firstQuadrant K i j hh).isIso
        (R.map_isZero (extendDouble_firstQuadrant L i j hh)) _
    · push_neg at hh
      obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le hh.1
      obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hh.2
      haveI := h i j
      dsimp only [d]
      apply (isIso_comp_right_iff _
        (R.map (doubleComponentIso L i j).hom)).mp
      rw [extendDoubleMap_f]
      infer_instance
  haveI (n : ℤ) : IsIso ((totalMapOfDouble R m).f n) := by
    letI := hc n
    let f := S.toGradedObject.mapObjFun π n
    let ιS (i : { x // π x = n }) :=
      S.ιTotal (.up ℤ) i.1.1 i.1.2 n i.2
    have hcop : IsColimit (Cofan.mk ((S.total (.up ℤ)).X n) ιS) :=
      S.toGradedObject.isColimitCofanMapObj π n
    let hcol := isColimitCofanMkObjOfIsColimit R f ιS hcop
    let v : R.obj ((S.total (.up ℤ)).X n) ⟶ (T.total (.up ℤ)).X n :=
      Cofan.IsColimit.desc hcol
        (fun i => inv ((d.f i.1.1).f i.1.2) ≫
          T.ιTotal (.up ℤ) i.1.1 i.1.2 n i.2)
    have hv (i j : ℤ) (hij : i + j = n) :
        R.map (S.ιTotal (.up ℤ) i j n hij) ≫ v =
          inv ((d.f i).f j) ≫ T.ιTotal (.up ℤ) i j n hij := by
      exact Cofan.IsColimit.fac hcol
        (fun k => inv ((d.f k.1.1).f k.1.2) ≫ T.ιTotal (.up ℤ) k.1.1 k.1.2 n k.2)
        (⟨(i,j), hij⟩ : { x // π x = n })
    have ht (i j : ℤ) (hij : i + j = n) :
        T.ιTotal (.up ℤ) i j n hij ≫ (totalMapOfDouble R m).f n =
          (d.f i).f j ≫ R.map (S.ιTotal (.up ℤ) i j n hij) :=
      totalMap_components R d i j n hij
    refine ⟨⟨v, ?_, ?_⟩⟩
    · apply HomologicalComplex₂.total.hom_ext
      intro i j hij
      rw [← Category.assoc, ht, Category.assoc, hv]
      simp
      rfl
    · apply Cofan.IsColimit.hom_ext hcol
      rintro ⟨⟨i,j⟩, hij⟩
      change R.map (S.ιTotal (.up ℤ) i j n hij) ≫
        v ≫ (totalMapOfDouble R m).f n =
          R.map (S.ιTotal (.up ℤ) i j n hij) ≫ 𝟙 _
      rw [reassoc_of% (hv i j hij), ht]
      simp
  exact Hom.isIso_of_components _

end TotalMaps

section Normalization

open CategoryTheory.Category

variable {C D E H : Type*} [Category* C] [Category* D] [Category* E] [Category* H]
  [Abelian C] [Abelian D] [Abelian E] [Abelian H]
  [EnoughInjectives C] [EnoughInjectives D] [EnoughInjectives E]
  (P : C ⥤ D) (S : D ⥤ H) (T : C ⥤ E) (R : E ⥤ H)
  [P.Additive] [S.Additive] [T.Additive] [R.Additive]

/-- The two derived composition comparisons, on one cochain model, carry
the underived natural isomorphism with its specified direction. -/
private lemma targetNormalization (e : P ⋙ S ≅ T ⋙ R)
    (J : CochainComplex.Plus C) [IsIso ((comparisonValue T R).app (DerivedCategory.Plus.Q.obj J))] :
    R.rightDerivedFunctorPlusUnit.app (T.mapCochainComplexPlus.obj J) ≫
        R.rightDerivedFunctorPlus.map (T.rightDerivedFunctorPlusUnit.app J) ≫
        inv ((comparisonValue T R).app (DerivedCategory.Plus.Q.obj J)) ≫
        e.inv.rightDerivedFunctorPlus.app (DerivedCategory.Plus.Q.obj J) ≫
        (comparisonValue P S).app (DerivedCategory.Plus.Q.obj J) =
      DerivedCategory.Plus.Q.map (e.inv.mapCochainComplexPlus.app J) ≫
        S.rightDerivedFunctorPlusUnit.app (P.mapCochainComplexPlus.obj J) ≫
        S.rightDerivedFunctorPlus.map (P.rightDerivedFunctorPlusUnit.app J) := by
  rw [← reassoc_of% (composition_unit_on_complex T R J), IsIso.hom_inv_id_assoc,
    e.inv.rightDerivedFunctorPlus_fac_app_assoc, composition_unit_on_complex]


private lemma targetNormalization_naturality (e : P ⋙ S ≅ T ⋙ R)
    {M N : DerivedCategory.Plus C} (f : M ⟶ N)
    [IsIso ((comparisonValue T R).app M)] [IsIso ((comparisonValue T R).app N)] :
    inv ((comparisonValue T R).app M) ≫ e.inv.rightDerivedFunctorPlus.app M ≫
        (comparisonValue P S).app M ≫
        S.rightDerivedFunctorPlus.map (P.rightDerivedFunctorPlus.map f) =
      R.rightDerivedFunctorPlus.map (T.rightDerivedFunctorPlus.map f) ≫
        inv ((comparisonValue T R).app N) ≫ e.inv.rightDerivedFunctorPlus.app N ≫
        (comparisonValue P S).app N := by
  have h := (comparisonValue T R).naturality f
  apply (cancel_epi ((comparisonValue T R).app M)).mp
  rw [IsIso.hom_inv_id_assoc]
  change _ ≫ (comparisonValue T R).app N =
    (comparisonValue T R).app M ≫ R.rightDerivedFunctorPlus.map (T.rightDerivedFunctorPlus.map f)
    at h
  rw [← reassoc_of% h, IsIso.hom_inv_id_assoc]
  erw [← (comparisonValue P S).naturality f,
    ← e.inv.rightDerivedFunctorPlus.naturality_assoc]

end Normalization

section CechComparison

open Specs.SchemeFoundations.HigherImageBaseChangeMap (Model)
open SchemeFoundations.HigherImageBaseChangeMap (derivedModelIso)

variable {A : CommRingCat.{u}} {X : Scheme.{u}} (p : X ⟶ Spec A)
  {J : Type u} [LinearOrder J] [Fintype J] (U : J → X.Opens)
  {F : X.Modules} (I : InjectiveResolution F)

private abbrev rowMap (M : ResolutionAugmentations (X := Over.mk p) U I) :
    extendPlus (global p I.cocomplex) ⟶ totalPlus p U I.cocomplex :=
  (CochainComplex.plus _).homMk (ResolutionAugmentations.a M)

private abbrev columnMap (M : ResolutionAugmentations (X := Over.mk p) U I) :
    groundCech p U F ⟶ totalPlus p U I.cocomplex :=
  (CochainComplex.plus _).homMk (ResolutionAugmentations.b M)

/-- Computation of derived sections in structural-ring coordinates using the
canonical normalization on the injective resolution. -/
private def cechComparison (M : ResolutionAugmentations (X := Over.mk p) U I) :
    CechModelIso p U F := by
  let E := sectionsFunctor (Over.mk p)
  let Q := DerivedCategory.Plus.Q (C := ModuleCat.{u} A)
  haveI : IsIso (Q.map (rowMap p U I M)) :=
    isIso_Q _ (ResolutionAugmentations.quasiIso_a M)
  haveI : IsIso (Q.map (columnMap p U I M)) :=
    isIso_Q _ (ResolutionAugmentations.quasiIso_b M)
  exact asIso (Q.map (columnMap p U I M)) ≪≫
    (asIso (Q.map (rowMap p U I M))).symm ≪≫
    Q.mapIso (extendMappedIso E I.cocomplex).symm ≪≫
    (derivedModelIso E (resolutionModel I)).symm

end CechComparison

section RowsNaturality

open private totalMap_components
  from MathGenome.Internal.LinearAlgebraicGroups.LinearAlgebraicGroups.Cohomology.CechFirstQuadrantTotalization

variable {A B : CommRingCat.{u}} {X Y : Scheme.{u}}
    (p : X ⟶ Spec A) (q : Y ⟶ Spec B)
    {J : Type u} [LinearOrder J] (U : J → X.Opens) (V : J → Y.Opens)
    (K : CochainComplex X.Modules ℕ) (L : CochainComplex Y.Modules ℕ)
    (R : ModuleCat.{u} B ⥤ ModuleCat.{u} A) [R.Additive]

private lemma rowAxisOfComplex_naturality
    (m : resolutionDouble (X := Over.mk p) U K ⟶
      ((R.mapHomologicalComplex (.up ℕ)).mapHomologicalComplex (.up ℕ)).obj
        (resolutionDouble (X := Over.mk q) V L))
    (g : global p K ⟶ (R.mapHomologicalComplex (.up ℕ)).obj (global q L))
    (h : ∀ j : ℕ, sectionAugmentation (X := Over.mk p) U (K.X j) ≫ (m.f 0).f j =
      g.f j ≫ R.map (sectionAugmentation (X := Over.mk q) V (L.X j))) :
    rowAxisOfComplex p U K ≫ (extendDoubleMap R m).f 0 =
      extendTo R g ≫ (R.mapHomologicalComplex (.up ℤ)).map (rowAxisOfComplex q V L) := by
  apply HomologicalComplex.hom_ext
  intro n
  by_cases hn : n < 0
  · exact ((global p K).isZero_extend_X intEmbedding n
      (intEmbedding_not_negative n hn)).eq_of_src _ _
  · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ n)
    let α := doubleComponentIso (resolutionDouble (X := Over.mk q) V L) 0 j
    apply (cancel_mono (R.map α.hom)).mp
    simp only [comp_f, Functor.mapHomologicalComplex_map_f, Category.assoc]
    have he : ((extendDoubleMap R m).f 0).f (j : ℤ) ≫ R.map α.hom =
        (doubleComponentIso (resolutionDouble (X := Over.mk p) U K) 0 j).hom ≫ (m.f 0).f j :=
      extendDoubleMap_f R m 0 j
    rw [he, rowAxisOfComplex_f_assoc p U K j, ← R.map_comp]
    change _ = (extendTo R g).f (j : ℤ) ≫
      R.map ((rowAxisOfComplex q V L).f (j : ℤ) ≫ α.hom)
    dsimp only [α]
    rw [rowAxisOfComplex_f q V L j, R.map_comp, extendTo_f_assoc, h j]

private lemma rowAugmentation_naturality
    (m : resolutionDouble (X := Over.mk p) U K ⟶
      ((R.mapHomologicalComplex (.up ℕ)).mapHomologicalComplex (.up ℕ)).obj
        (resolutionDouble (X := Over.mk q) V L))
    (g : global p K ⟶ (R.mapHomologicalComplex (.up ℕ)).obj (global q L))
    (a : extendPlus (global p K) ⟶ totalPlus p U K)
    (a' : extendPlus (global q L) ⟶ totalPlus q V L)
    (ha : RowComponents (double p U K) (rowAxisOfComplex p U K) a.hom)
    (ha' : RowComponents (double q V L) (rowAxisOfComplex q V L) a'.hom)
    (h : ∀ j : ℕ, sectionAugmentation (X := Over.mk p) U (K.X j) ≫ (m.f 0).f j =
      g.f j ≫ R.map (sectionAugmentation (X := Over.mk q) V (L.X j))) :
    a.hom ≫ totalMapOfDouble R m =
      extendTo R g ≫ (R.mapHomologicalComplex (.up ℤ)).map a'.hom :=
  rowNaturality R (double p U K) (double q V L) (extendDoubleMap R m)
    (extendTo R g) (rowAxisOfComplex p U K) (rowAxisOfComplex q V L)
    a.hom a'.hom (totalMapOfDouble R m) ha ha' (totalMap_components R _)
    (rowAxisOfComplex_naturality p q U V K L R m g h)

end RowsNaturality

section ComparisonObjects

open Specs.SchemeFoundations.DerivedSchemeSections (stalkLocalization)

private def localizedAugmentation {C : Type*} [Category* C] [Abelian C] {M : C}
    (I : Specs.SchemeFoundations.HigherImageBaseChangeMap.Model M) :
    (DerivedCategory.Plus.singleFunctor C 0).obj M ≅ DerivedCategory.Plus.Q.obj I.complex := by
  haveI := isIso_Q I.augmentation I.quasiIso
  exact (stalkLocalization C).app M ≪≫ asIso (DerivedCategory.Plus.Q.map I.augmentation)

end ComparisonObjects

section Pushforward

variable {A B : CommRingCat.{u}} {X Y : Scheme.{u}}
    (φ : A ⟶ B) (p : X ⟶ Spec A) (q : Y ⟶ Spec B)
    (g : Y ⟶ X) (w : g ≫ p = q ≫ Spec.map φ)
    {J : Type u} [LinearOrder J] (U : J → X.Opens)

private lemma cechPushforward_isIso_f (G : Y.Modules) (n : ℕ) :
    IsIso ((cechPullback (X := Over.mk p) (Y := Over.mk q) φ.hom g w U
      (𝟙 ((Scheme.Modules.pushforward g).obj G))).f n) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  let t (e : Fin (n + 1) ↪o J) :=
    pullbackToIntersection (X := Over.mk p) (Y := Over.mk q) g U e
  let r (e : Fin (n + 1) ↪o J) := G.presheaf.map (t e).op
  have hr (e : Fin (n + 1) ↪o J) : Function.Bijective (r e) := by
    letI : IsIso (t e).op := by
      dsimp [t, pullbackToIntersection]
      infer_instance
    exact ConcreteCategory.bijective_of_isIso (r e)
  have heq : (fun x => ((cechPullback (X := Over.mk p) (Y := Over.mk q) φ.hom g w U
      (𝟙 ((Scheme.Modules.pushforward g).obj G))).f n) x) =
        Pi.map (fun e x => r e x) := by
    funext x e
    rw [cechPullback_apply]
    rfl
  exact (congrArg (fun f => Function.Bijective f) heq).mpr (Function.Bijective.piMap hr)

private def pushforwardDoubleMap (K : CochainComplex Y.Modules ℕ) :=
  resolutionDoublePullback (X := Over.mk p) (Y := Over.mk q) φ.hom g w U
    (((Scheme.Modules.pushforward g).mapHomologicalComplex (.up ℕ)).obj K) K (𝟙 _)

private lemma pushforwardDoubleMap_isIso_f (K : CochainComplex Y.Modules ℕ) (i j : ℕ) :
    IsIso (((pushforwardDoubleMap φ p q g w U K).f i).f j) := by
  exact cechPushforward_isIso_f φ p q g w U (K.X j) i

end Pushforward

section UnitRoof

open Specs.SchemeFoundations.DerivedSchemeSections (mappedStalk stalkComplex)
open Specs.SchemeFoundations.HigherImageBaseChangeMap (Model UnitModel)
open SchemeFoundations.HigherImageBaseChangeMap (liftToInjectiveModel)

/-- The replacement can be chosen strictly nonnegative. The augmentation
square then commutes already on cochains. -/
private lemma nonnegativeUnitRoof {X Y : Scheme.{u}} (g : Y ⟶ X) (F : X.Modules)
    (I : Model F) (J : Model ((Scheme.Modules.pullback g).obj F))
    [J.complex.obj.IsStrictlyGE 0] :
    ∃ L : UnitModel g F I J, L.replacement.obj.IsStrictlyGE 0 ∧
      I.augmentation ≫ L.lift =
        (stalkComplex X.Modules).map ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app F) ≫
          (mappedStalk (Scheme.Modules.pushforward g)).hom.app _ ≫
          (Scheme.Modules.pushforward g).mapCochainComplexPlus.map J.augmentation ≫ L.resolution := by
  let P := Scheme.Modules.pushforward g
  let K := P.mapCochainComplexPlus.obj J.complex
  haveI : K.obj.IsStrictlyGE 0 := inferInstanceAs
    (CochainComplex.IsStrictlyGE ((P.mapHomologicalComplex (.up ℤ)).obj J.complex.obj) 0)
  obtain ⟨L, hL, ρ, hρ⟩ := CochainComplex.Plus.exists_quasiIso_injective K 0
  let K' := (InjectiveObject.ι X.Modules).mapCochainComplexPlus.obj L
  haveI : K'.obj.IsStrictlyGE 0 := by
    letI := hL
    exact inferInstanceAs (CochainComplex.IsStrictlyGE
      (((InjectiveObject.ι X.Modules).mapHomologicalComplex (.up ℤ)).obj L.obj) 0)
  let m :=
    (stalkComplex X.Modules).map ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app F) ≫
      (mappedStalk P).hom.app _ ≫ P.mapCochainComplexPlus.map J.augmentation ≫ ρ
  have hK' (n : ℤ) : Injective (K'.obj.X n) :=
    inferInstanceAs (Injective ((L.obj.X n).obj))
  let Q := DerivedCategory.Plus.Q (C := X.Modules)
  haveI := isIso_Q I.augmentation I.quasiIso
  obtain ⟨ℓ, hℓ⟩ := liftToInjectiveModel hK'
    (inv (Q.map I.augmentation) ≫ Q.map m)
  have h : Q.map (I.augmentation ≫ ℓ) = Q.map m := by
    rw [Functor.map_comp, hℓ, IsIso.hom_inv_id_assoc]
  exact ⟨⟨K', hK', ρ, hρ, ℓ, h⟩, inferInstance, stalkMap_eq_of_Q_map_eq hK' h⟩

end UnitRoof

section SameBase

open CategoryTheory.Category
open private totalMap_components
  from MathGenome.Internal.LinearAlgebraicGroups.LinearAlgebraicGroups.Cohomology.CechFirstQuadrantTotalization

private lemma extendTo_id {C : Type*} [Category* C] [Abelian C]
    {K L : CochainComplex C ℕ} (d : K ⟶ L) :
    extendTo (𝟭 C) d = extendMap d intEmbedding := by
  apply HomologicalComplex.hom_ext
  intro n
  by_cases hn : n < 0
  · exact (K.isZero_extend_X intEmbedding n (intEmbedding_not_negative n hn)).eq_of_src _ _
  · obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ n)
    apply (cancel_mono (L.extendXIso intEmbedding (intEmbedding_at i)).hom).mp
    have hh := extendTo_f (𝟭 C) d i
    change (extendTo (𝟭 C) d).f (i : ℤ) ≫
      (L.extendXIso intEmbedding (intEmbedding_at i)).hom = _ at hh
    rw [hh, extendMap_f _ _ (intEmbedding_at i)]
    simp only [assoc, Iso.inv_hom_id, comp_id, Functor.id_map]

variable {A : CommRingCat.{u}} {X : Scheme.{u}} (p : X ⟶ Spec A)
    {J : Type u} [LinearOrder J] (U : J → X.Opens)
    {K L : CochainComplex X.Modules ℕ} (v : K ⟶ L)

private def resolutionDoubleMap :
    resolutionDouble (X := Over.mk p) U K ⟶ resolutionDouble (X := Over.mk p) U L :=
  (HomologicalComplex₂.flipFunctor _ (.up ℕ) (.up ℕ)).map
    (((sheafCechFunctor (X := Over.mk p) U).mapHomologicalComplex (.up ℕ)).map v)

private abbrev resolutionTotalMap : totalPlus p U K ⟶ totalPlus p U L :=
  (CochainComplex.plus _).homMk
    (totalMapOfDouble (𝟭 _) (K := resolutionDouble (X := Over.mk p) U K)
      (L := resolutionDouble (X := Over.mk p) U L) (resolutionDoubleMap p U v))

private lemma resolutionTotalMap_ι (i j : ℤ) (n : ℤ) (h : i + j = n) :
    (double p U K).ιTotal (.up ℤ) i j n h ≫ (resolutionTotalMap p U v).hom.f n =
      ((extendDoubleMap (𝟭 _) (K := resolutionDouble (X := Over.mk p) U K)
        (L := resolutionDouble (X := Over.mk p) U L) (resolutionDoubleMap p U v)).f i).f j ≫
          (double p U L).ιTotal (.up ℤ) i j n h :=
  totalMap_components (𝟭 (ModuleCat.{u} A))
    (extendDoubleMap (𝟭 (ModuleCat.{u} A)) (K := resolutionDouble (X := Over.mk p) U K)
      (L := resolutionDouble (X := Over.mk p) U L) (resolutionDoubleMap p U v))
    i j n h

set_option maxHeartbeats 650000 in
private lemma resolutionTotalMap_row
    {a : extendPlus (global p K) ⟶ totalPlus p U K}
    {a' : extendPlus (global p L) ⟶ totalPlus p U L}
    (ha : RowComponents (double p U K) (rowAxisOfComplex p U K) a.hom)
    (ha' : RowComponents (double p U L) (rowAxisOfComplex p U L) a'.hom) :
    a ≫ resolutionTotalMap p U v =
      extendPlusMap (((sectionsFunctor (Over.mk p)).mapHomologicalComplex (.up ℕ)).map v) ≫ a' := by
  apply (CochainComplex.plus _).ι.map_injective
  let S := sectionsFunctor (Over.mk p)
  have h := rowAugmentation_naturality p p U U K L (𝟭 _) (resolutionDoubleMap p U v)
    ((S.mapHomologicalComplex (.up ℕ)).map v) a a' ha ha'
    (fun j => (sectionAugmentation_naturality (X := Over.mk p) U (v.f j)).symm)
  rw [extendTo_id] at h
  exact h

private abbrev columnAxisOfCoefficient {F : X.Modules} (v₀ : F ⟶ K.X 0) :
    cechModel p U F ⟶ (double p U K).flip.X 0 :=
  extendMap ((sheafCechFunctor (X := Over.mk p) U).map v₀) intEmbedding ≫
    (rowIso (resolutionDouble (X := Over.mk p) U K) 0).inv

@[reassoc]
private lemma columnAxisOfCoefficient_f {F : X.Modules} (v₀ : F ⟶ K.X 0) (i : ℕ) :
    (columnAxisOfCoefficient p U v₀).f (i : ℤ) ≫
        (doubleComponentIso (resolutionDouble (X := Over.mk p) U K) i 0).hom =
      ((SheafCech (X := Over.mk p) U F).extendXIso intEmbedding (intEmbedding_at i)).hom ≫
        ((sheafCechFunctor (X := Over.mk p) U).map v₀).f i := by
  rw [← rowIso_hom_f, columnAxisOfCoefficient, comp_f, assoc, iso_inv_hom_f_assoc,
    extendMap_f _ _ (intEmbedding_at i)]
  let C := (sheafCechFunctor (X := Over.mk p) U).obj (K.X 0)
  change _ ≫ _ ≫ (C.extendXIso intEmbedding (intEmbedding_at i)).inv ≫
    (C.extendXIso intEmbedding (intEmbedding_at i)).hom = _
  simp only [Iso.inv_hom_id, comp_id]
  rfl

set_option maxHeartbeats 1300000 in
private lemma resolutionTotalMap_column_compare {F G : X.Modules}
    {K' : CochainComplex X.Modules ℕ} (v' : K' ⟶ L)
    (β : F ⟶ K.X 0) (β' : G ⟶ K'.X 0) (α : F ⟶ G)
    (b : groundCech p U F ⟶ totalPlus p U K)
    (b' : groundCech p U G ⟶ totalPlus p U K')
    (hb : ColumnComponents (double p U K) (columnAxisOfCoefficient p U β) b.hom)
    (hb' : ColumnComponents (double p U K') (columnAxisOfCoefficient p U β') b'.hom)
    (h : β ≫ v.f 0 = α ≫ β' ≫ v'.f 0) :
    b ≫ resolutionTotalMap p U v =
      extendPlusMap ((sheafCechFunctor (X := Over.mk p) U).map α) ≫
        b' ≫ resolutionTotalMap p U v' := by
  apply (CochainComplex.plus _).ι.map_injective
  apply HomologicalComplex.hom_ext
  intro n
  by_cases hn : n < 0
  · exact ((SheafCech (X := Over.mk p) U F).isZero_extend_X intEmbedding n
      (intEmbedding_not_negative n hn)).eq_of_src _ _
  · obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ n)
    let S := sheafCechFunctor (X := Over.mk p) U
    have hc (Z : CochainComplex X.Modules ℕ) (f : Z ⟶ L) :
        ((extendDoubleMap (𝟭 _) (K := resolutionDouble (X := Over.mk p) U Z)
            (L := resolutionDouble (X := Over.mk p) U L)
            (resolutionDoubleMap p U f)).f (i : ℤ)).f 0 =
          (doubleComponentIso (resolutionDouble (X := Over.mk p) U Z) i 0).hom ≫
            (S.map (f.f 0)).f i ≫
              (doubleComponentIso (resolutionDouble (X := Over.mk p) U L) i 0).inv := by
      apply (cancel_mono (doubleComponentIso (resolutionDouble (X := Over.mk p) U L) i 0).hom).mp
      simpa only [assoc, Iso.inv_hom_id, comp_id, Int.natCast_zero, Functor.id_map] using!
        (extendDoubleMap_f (𝟭 _) (K := resolutionDouble (X := Over.mk p) U Z)
          (L := resolutionDouble (X := Over.mk p) U L) (resolutionDoubleMap p U f) i 0)
    change b.hom.f (i : ℤ) ≫ (resolutionTotalMap p U v).hom.f (i : ℤ) =
      (extendMap (S.map α) intEmbedding).f (i : ℤ) ≫ b'.hom.f (i : ℤ) ≫
        (resolutionTotalMap p U v').hom.f (i : ℤ)
    rw [hb, hb', extendMap_f _ _ (intEmbedding_at i)]
    simp only [assoc, resolutionTotalMap_ι, hc, columnAxisOfCoefficient_f_assoc, Iso.inv_hom_id_assoc]
    have hh := HomologicalComplex.congr_hom (S.congr_map h) i
    simp only [Functor.map_comp, comp_f] at hh
    rw [reassoc_of% hh]
    let CC := S.obj G
    change _ = _ ≫ _ ≫ (CC.extendXIso intEmbedding (intEmbedding_at i)).inv ≫
        (CC.extendXIso intEmbedding (intEmbedding_at i)).hom ≫ _
    rw [Iso.inv_hom_id_assoc]
    rfl

end SameBase

section Transfer

open CategoryTheory.Category
open private totalMap_components
  from MathGenome.Internal.LinearAlgebraicGroups.LinearAlgebraicGroups.Cohomology.CechFirstQuadrantTotalization

variable {A B : CommRingCat.{u}} {X Y : Scheme.{u}}
    (φ : A ⟶ B) (p : X ⟶ Spec A) (q : Y ⟶ Spec B)
    (g : Y ⟶ X) (w : g ≫ p = q ≫ Spec.map φ)
    {J : Type u} [LinearOrder J] (U : J → X.Opens)

private abbrev pushedComplex (K : CochainComplex Y.Modules ℕ) :=
  ((Scheme.Modules.pushforward g).mapHomologicalComplex (.up ℕ)).obj K

private abbrev pushedTotalMap (K : CochainComplex Y.Modules ℕ) :
    totalPlus p U (pushedComplex g K) ⟶
      (restriction φ).mapCochainComplexPlus.obj (totalPlus q (pullCover g U) K) :=
  (CochainComplex.plus _).homMk
    (totalMapOfDouble (restriction φ) (pushforwardDoubleMap φ p q g w U K))

private lemma pushedTotalMap_isIso (K : CochainComplex Y.Modules ℕ) :
    IsIso (pushedTotalMap φ p q g w U K) := by
  apply (ObjectProperty.isIso_hom_iff _).mp
  exact totalMapOfDouble_isIso _ _ (pushforwardDoubleMap_isIso_f φ p q g w U K)
    (fun n => inferInstance)

private abbrev pushedGlobalMap (K : CochainComplex Y.Modules ℕ) :
    global p (pushedComplex g K) ⟶
      ((restriction φ).mapHomologicalComplex (.up ℕ)).obj (global q K) :=
  ((pushforwardSectionsIso (X := Over.mk p) (Y := Over.mk q) φ.hom g w).hom
    |>.mapHomologicalComplex (.up ℕ)).app K

private abbrev pushedGlobalMapPlus (K : CochainComplex Y.Modules ℕ) :
    extendPlus (global p (pushedComplex g K)) ⟶
      (restriction φ).mapCochainComplexPlus.obj (extendPlus (global q K)) :=
  (CochainComplex.plus _).homMk (extendTo (restriction φ) (pushedGlobalMap φ p q g w K))

set_option maxHeartbeats 550000 in
private lemma pushedRowComponents (K : CochainComplex Y.Modules ℕ)
    (a : extendPlus (global q K) ⟶ totalPlus q (pullCover g U) K)
    (ha : RowComponents (double q (pullCover g U) K) (rowAxisOfComplex q (pullCover g U) K) a.hom) :
    letI := pushedTotalMap_isIso φ p q g w U K
    RowComponents (double p U (pushedComplex g K)) (rowAxisOfComplex p U (pushedComplex g K))
      ((pushedGlobalMapPlus φ p q g w K) ≫ (restriction φ).mapCochainComplexPlus.map a ≫
        inv (pushedTotalMap φ p q g w U K)).hom := by
  let R := restriction φ
  let m := pushforwardDoubleMap φ p q g w U K
  let t := pushedTotalMap φ p q g w U K
  letI := pushedTotalMap_isIso φ p q g w U K
  have hrow j : sectionAugmentation (X := Over.mk p) U ((pushedComplex g K).X j) ≫
      (m.f 0).f j = (pushedGlobalMap φ p q g w K).f j ≫
        R.map (sectionAugmentation (X := Over.mk q) (pullCover g U) (K.X j)) := by
    simpa only [sectionsPullback, id_f, Functor.map_id, id_comp] using!
      resolutionDoublePullback_comm_row (X := Over.mk p) (Y := Over.mk q)
        φ.hom g w U (pushedComplex g K) K (𝟙 _) j
  have hh := rowAxisOfComplex_naturality p q U (pullCover g U) (pushedComplex g K) K
    R m (pushedGlobalMap φ p q g w K) hrow
  intro n
  have he := congr_hom hh n
  simp only [comp_f, Functor.mapHomologicalComplex_map_f] at he
  letI ht : IsIso t.hom := (ObjectProperty.isIso_hom_iff t).2 inferInstance
  letI ht' : IsIso (t.hom.f n) := inferInstanceAs (IsIso ((eval _ _ n).map t.hom))
  apply (cancel_mono (t.hom.f n)).mp
  change ((pushedGlobalMapPlus φ p q g w K).hom.f n ≫
    R.map (a.hom.f n) ≫ (inv t).hom.f n) ≫ t.hom.f n = _
  have hInv : (inv t).hom ≫ t.hom = 𝟙 _ :=
    congrArg (CochainComplex.plus _).ι.map (IsIso.inv_hom_id t)
  have hInvf : (inv t).hom.f n ≫ t.hom.f n = 𝟙 _ := congr_hom hInv n
  have htcomp := totalMap_components R (extendDoubleMap R m) 0 n n (zero_add n)
  simp only [assoc]
  rw [hInvf]
  erw [comp_id, ha n, R.map_comp]
  change (extendTo R (pushedGlobalMap φ p q g w K)).f n ≫
      (R.map ((rowAxisOfComplex q (pullCover g U) K).f n) ≫ _) =
    _ ≫ ((double p U (pushedComplex g K)).ιTotal (.up ℤ) 0 n n (zero_add n) ≫ (totalMapOfDouble R m).f n)
  erw [htcomp, ← reassoc_of% he]

private abbrev pushedCechMap (G : Y.Modules) :
    groundCech p U ((Scheme.Modules.pushforward g).obj G) ⟶
      (restriction φ).mapCochainComplexPlus.obj (groundCech q (pullCover g U) G) :=
  cechRestrictionPlus φ p q g w U (𝟙 _)

set_option maxHeartbeats 700000 in
private lemma pushedColumnComponents {G : Y.Modules} (I : InjectiveResolution G)
    (b : groundCech q (pullCover g U) G ⟶ totalPlus q (pullCover g U) I.cocomplex)
    (hb : ColumnComponents (double q (pullCover g U) I.cocomplex)
      (columnAxis (X := Over.mk q) (pullCover g U) I) b.hom) :
    letI := pushedTotalMap_isIso φ p q g w U I.cocomplex
    ColumnComponents (double p U (pushedComplex g I.cocomplex))
      (columnAxisOfCoefficient p U (F := (Scheme.Modules.pushforward g).obj G)
        ((Scheme.Modules.pushforward g).map (show G ⟶ I.cocomplex.X 0 from I.ι.f 0)))
      ((pushedCechMap φ p q g w U G) ≫ (restriction φ).mapCochainComplexPlus.map b ≫
        inv (pushedTotalMap φ p q g w U I.cocomplex)).hom := by
  let R := restriction φ
  let P := Scheme.Modules.pushforward g
  let V := pullCover g U
  let K := I.cocomplex
  let m := pushforwardDoubleMap φ p q g w U K
  let t := pushedTotalMap φ p q g w U K
  let c := pushedCechMap φ p q g w U G
  let μ := extendDoubleMap R m
  letI := pushedTotalMap_isIso φ p q g w U K
  intro n
  by_cases hn : n < 0
  · exact ((SheafCech (X := Over.mk p) U (P.obj G)).isZero_extend_X intEmbedding n
      (intEmbedding_not_negative n hn)).eq_of_src _ _
  · obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ n)
    letI ht : IsIso t.hom := (ObjectProperty.isIso_hom_iff t).2 inferInstance
    letI ht' : IsIso (t.hom.f (i : ℤ)) := inferInstanceAs (IsIso ((eval _ _ (i : ℤ)).map t.hom))
    apply (cancel_mono (t.hom.f (i : ℤ))).mp
    change (c.hom.f (i : ℤ) ≫ R.map (b.hom.f (i : ℤ)) ≫ (inv t).hom.f (i : ℤ)) ≫
        t.hom.f (i : ℤ) = _
    have hInv : (inv t).hom ≫ t.hom = 𝟙 _ :=
      congrArg (CochainComplex.plus _).ι.map (IsIso.inv_hom_id t)
    have hInvf : (inv t).hom.f (i : ℤ) ≫ t.hom.f (i : ℤ) = 𝟙 _ := congr_hom hInv (i : ℤ)
    have htcomp := totalMap_components R μ (i : ℤ) 0 (i : ℤ) (add_zero _)
    simp only [assoc]
    rw [hInvf]
    erw [comp_id, hb (i : ℤ), R.map_comp]
    change c.hom.f (i : ℤ) ≫ (R.map ((columnAxis (X := Over.mk q) V I).f (i : ℤ)) ≫ _) =
      _ ≫ ((double p U (pushedComplex g K)).ιTotal (.up ℤ) (i : ℤ) 0 (i : ℤ) (add_zero _) ≫ (totalMapOfDouble R m).f (i : ℤ))
    erw [htcomp]
    rw [← assoc, ← assoc]
    apply congrArg (· ≫ R.map ((double q V K).ιTotal (.up ℤ) (i : ℤ) 0 (i : ℤ) (add_zero _)))
    let e := doubleComponentIso (resolutionDouble (X := Over.mk q) V K) i 0
    apply (cancel_mono (R.map e.hom)).mp
    have hm : ((μ.f (i : ℤ)).f 0) ≫ R.map e.hom =
        (doubleComponentIso (resolutionDouble (X := Over.mk p) U (pushedComplex g K)) i 0).hom ≫
          (m.f i).f 0 := extendDoubleMap_f R m i 0
    let β : G ⟶ K.X 0 := I.ι.f 0
    have hX := columnAxisOfCoefficient_f p U (K := pushedComplex g K) (F := P.obj G) (P.map β) i
    have hY := columnAxis_f (X := Over.mk q) V I i
    have hβ : P.map β ≫ 𝟙 (P.obj (K.X 0)) = 𝟙 (P.obj G) ≫ P.map β := by
      rw [comp_id, id_comp]
    have hh := HomologicalComplex.congr_hom
      (cechPullback_comm (X := Over.mk p) (Y := Over.mk q) φ.hom g w U (𝟙 (P.obj G))
        (𝟙 (P.obj (K.X 0))) (P.map β) β hβ) i
    change c.hom.f (i : ℤ) ≫ R.map ((columnAxis (X := Over.mk q) V I).f (i : ℤ)) ≫
      R.map e.hom =
      ((columnAxisOfCoefficient p U (P.map β)).f (i : ℤ) ≫ (μ.f (i : ℤ)).f 0) ≫ R.map e.hom
    simp only [assoc]
    rw [hm, reassoc_of% hX, ← R.map_comp]
    dsimp only [e]
    erw [hY, R.map_comp]
    change (extendTo R (cechPullback (X := Over.mk p) (Y := Over.mk q) φ.hom g w U
      (𝟙 (P.obj G)))).f (i : ℤ) ≫ _ = _
    rw [extendTo_f_assoc]
    exact congrArg (((SheafCech (X := Over.mk p) U (P.obj G)).extendXIso intEmbedding
      (intEmbedding_at i)).hom ≫ ·) hh.symm

end Transfer

section NatRoof

open CategoryTheory.Category
open Specs.SchemeFoundations.DerivedSchemeSections (mappedStalk stalkComplex)
open Specs.SchemeFoundations.HigherImageBaseChangeMap (Model UnitModel)

private def ofExtended {C : Type*} [Category* C] [Abelian C]
    {K L : CochainComplex C ℕ} (f : extendPlus K ⟶ extendPlus L) : K ⟶ L :=
  (intEmbedding.extendFunctor C).preimage f.hom

@[simp]
private lemma extendPlusMap_ofExtended {C : Type*} [Category* C] [Abelian C]
    {K L : CochainComplex C ℕ} (f : extendPlus K ⟶ extendPlus L) :
    extendPlusMap (ofExtended f) = f :=
  (CochainComplex.plus C).ι.map_injective ((intEmbedding.extendFunctor C).map_preimage f.hom)

@[reassoc]
private lemma resolutionModel_augmentation_f {C : Type*} [Category* C] [Abelian C]
    {F : C} (I : InjectiveResolution F) :
    (resolutionModel I).augmentation.hom.f 0 ≫
        (I.cocomplex.extendXIso intEmbedding (intEmbedding_at 0)).hom =
      (singleObjXSelf (.up ℤ) 0 F).hom ≫
        (singleObjXSelf (.up ℕ) 0 F).inv ≫ I.ι.f 0 := by
  change (((extendSingleIso intEmbedding F 0 0 (intEmbedding_at 0)).inv ≫
      extendMap I.ι intEmbedding).f 0) ≫ _ = _
  have hf := extendMap_f I.ι intEmbedding
    (show intEmbedding.f (0 : ℕ) = (0 : ℤ) from intEmbedding_at 0)
  rw [comp_f, extendSingleIso_inv_f, hf]
  simp only [assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, comp_id]

private lemma mappedStalk_f {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] (P : C ⥤ D) [P.Additive] (G : C) :
    ((mappedStalk P).hom.app G).hom.f 0 =
      (singleObjXSelf (.up ℤ) 0 (P.obj G)).hom ≫
        P.map (singleObjXSelf (.up ℤ) 0 G).inv :=
  by
    let full := (Functor.FullyFaithful.ofFullyFaithful
      (CochainComplex.Plus.ι D)).whiskeringRight C
    have h := full.map_preimage (X := P ⋙ stalkComplex D)
      (Y := stalkComplex C ⋙ P.mapCochainComplexPlus)
      ((P.mapCochainComplexSingleFunctor 0).symm.hom)
    have hh := congrArg (fun τ => (τ.app G).f (0 : ℤ)) h
    change ((mappedStalk P).hom.app G).hom.f 0 =
      ((singleMapHomologicalComplex P (.up ℤ) 0).inv.app G).f 0 at hh
    exact hh.trans (singleMapHomologicalComplex_inv_app_self P (.up ℤ) 0 G)

private lemma resolutionModel_injective {C : Type*} [Category* C] [Abelian C]
    (K : CochainComplex C ℕ) (hK : ∀ n, Injective (K.X n)) (n : ℤ) :
    Injective ((extendPlus K).obj.X n) := by
  by_cases hn : n < 0
  · exact (K.isZero_extend_X intEmbedding n (intEmbedding_not_negative n hn)).injective
  · obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ n)
    exact Injective.of_iso (K.extendXIso intEmbedding (intEmbedding_at i)).symm (hK i)

private abbrev roofReplacementPlus {X Y : Scheme.{u}} (g : Y ⟶ X)
    {J : CochainComplex Y.Modules ℕ} {K : CochainComplex X.Modules ℕ}
    (ρ : pushedComplex g J ⟶ K) :
    (Scheme.Modules.pushforward g).mapCochainComplexPlus.obj (extendPlus J) ⟶ extendPlus K :=
  (extendMappedIso (Scheme.Modules.pushforward g) J).hom ≫ extendPlusMap ρ

private lemma natUnitRoof {X Y : Scheme.{u}} (g : Y ⟶ X) (F : X.Modules)
    (I : InjectiveResolution F) (J : InjectiveResolution ((Scheme.Modules.pullback g).obj F)) :
    ∃ (K : CochainComplex X.Modules ℕ) (_ : ∀ n, Injective (K.X n))
      (ℓ : I.cocomplex ⟶ K) (ρ : pushedComplex g J.cocomplex ⟶ K),
      QuasiIso (roofReplacementPlus g ρ).hom ∧
        ((resolutionModel I).augmentation ≫ extendPlusMap ℓ =
          (stalkComplex X.Modules).map ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app F) ≫
            (mappedStalk (Scheme.Modules.pushforward g)).hom.app _ ≫
            (Scheme.Modules.pushforward g).mapCochainComplexPlus.map (resolutionModel J).augmentation ≫
            roofReplacementPlus g ρ) ∧
        ((singleObjXSelf (.up ℕ) 0 F).inv ≫ I.ι.f 0 ≫ ℓ.f 0 =
          (Scheme.Modules.pullbackPushforwardAdjunction g).unit.app F ≫
            (Scheme.Modules.pushforward g).map
              ((singleObjXSelf (.up ℕ) 0 ((Scheme.Modules.pullback g).obj F)).inv ≫ J.ι.f 0) ≫ ρ.f 0) := by
  let P := Scheme.Modules.pushforward g
  let I' := resolutionModel I
  let J' := resolutionModel J
  haveI : J'.complex.obj.IsStrictlyGE 0 :=
    inferInstanceAs (CochainComplex.IsStrictlyGE (J.cocomplex.extend intEmbedding) 0)
  obtain ⟨L, hL, hcomm⟩ := nonnegativeUnitRoof g F I' J'
  letI := hL
  let K := L.replacement.obj.restriction intEmbedding
  let e := restrictExtendIso L.replacement
  let ℓ := ofExtended (L.lift ≫ e.inv)
  let ρ := ofExtended ((extendMappedIso P J.cocomplex).inv ≫ L.resolution ≫ e.inv)
  have hl : extendPlusMap ℓ = L.lift ≫ e.inv := extendPlusMap_ofExtended _
  have hρ : roofReplacementPlus g ρ = L.resolution ≫ e.inv := by
    dsimp only [roofReplacementPlus, ρ]
    rw [extendPlusMap_ofExtended, Iso.hom_inv_id_assoc]
  have hcomm' : (resolutionModel I).augmentation ≫ extendPlusMap ℓ =
      (stalkComplex X.Modules).map ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app F) ≫
        (mappedStalk P).hom.app _ ≫ P.mapCochainComplexPlus.map (resolutionModel J).augmentation ≫
        roofReplacementPlus g ρ := by
    rw [hl, hρ, ← assoc, hcomm]
    simp only [assoc, P, J']
  refine ⟨K, (fun n => L.injective (intEmbedding.f n)), ℓ, ρ, ?_, hcomm', ?_⟩
  · rw [hρ]
    have := L.quasiIso
    change QuasiIso (L.resolution.hom ≫ e.inv.hom)
    infer_instance
  · let P0 := (Scheme.Modules.pullbackPushforwardAdjunction g).unit.app F
    let s := (singleObjXSelf (.up ℤ) 0 F)
    let x := (K.extendXIso intEmbedding (intEmbedding_at 0))
    have h := congr_hom (congrArg (CochainComplex.plus X.Modules).ι.map hcomm') 0
    have h' := congrArg (fun k => s.inv ≫ k ≫ x.hom) h
    change s.inv ≫ ((resolutionModel I).augmentation.hom ≫
      extendMap ℓ intEmbedding).f 0 ≫ x.hom =
        s.inv ≫ (((stalkComplex X.Modules).map P0).hom ≫
          ((mappedStalk P).hom.app _).hom ≫
          (P.mapCochainComplexPlus.map (resolutionModel J).augmentation).hom ≫
          (extendMappedIso P J.cocomplex).hom.hom ≫ extendMap ρ intEmbedding).f 0 ≫ x.hom at h'
    simp only [comp_f, assoc] at h'
    rw [extendMap_f ℓ _ (show intEmbedding.f (0 : ℕ) = (0 : ℤ) from intEmbedding_at 0),
      extendMap_f ρ _ (show intEmbedding.f (0 : ℕ) = (0 : ℤ) from intEmbedding_at 0)] at h'
    simp only [assoc, x, Iso.inv_hom_id_assoc, Iso.inv_hom_id, comp_id] at h'
    rw [resolutionModel_augmentation_f_assoc, mappedStalk_f] at h'
    change _ = s.inv ≫ (((single X.Modules (.up ℤ) 0).map P0).f 0) ≫ _ at h'
    rw [single_map_f_self] at h'
    simp only [s, K, P, Functor.id_obj, Functor.comp_obj, assoc, Iso.inv_hom_id_assoc,
      Iso.inv_hom_id, comp_id, id_comp] at h'
    have he := AdvancedHomologicalAlgebra.CechToCohomology.mapExtendIso_hom_f
      P J.cocomplex intEmbedding
        (show intEmbedding.f (0 : ℕ) = (0 : ℤ) from intEmbedding_at 0)
    change _ = P0 ≫ P.map (singleObjXSelf (.up ℤ) 0 _).inv ≫
      P.map ((resolutionModel J).augmentation.hom.f 0) ≫
      ((mapExtendIso P J.cocomplex intEmbedding).hom.f 0) ≫
      (((P.mapHomologicalComplex (.up ℕ)).obj J.cocomplex).extendXIso intEmbedding
        (intEmbedding_at 0)).hom ≫ ρ.f 0 at h'
    erw [reassoc_of% he, ← P.map_comp_assoc, ← P.map_comp_assoc] at h'
    have hn : (singleObjXSelf (.up ℤ) 0 ((Scheme.Modules.pullback g).obj F)).inv ≫
        (resolutionModel J).augmentation.hom.f 0 ≫
        (J.cocomplex.extendXIso intEmbedding (intEmbedding_at 0)).hom =
      (singleObjXSelf (.up ℕ) 0 ((Scheme.Modules.pullback g).obj F)).inv ≫ J.ι.f 0 := by
      rw [resolutionModel_augmentation_f, Iso.inv_hom_id_assoc]
    simp only [assoc] at h'
    erw [hn] at h'
    exact h'

end NatRoof

section DerivedRoof

open CategoryTheory.Category
open Specs.SchemeFoundations.DerivedSchemeSections (stalkLocalization unitOnStalk)
open Specs.SchemeFoundations.HigherImageBaseChangeMap (Model UnitModel pullbackUnit)
open SchemeFoundations.HigherImageBaseChangeMap (unitOnStalk_on_model)

private lemma unit_on_replacement {X Y : Scheme.{u}} (g : Y ⟶ X) (F : X.Modules)
    {I : Model F} {J : Model ((Scheme.Modules.pullback g).obj F)}
    (L : UnitModel g F I J) :
    let P := Scheme.Modules.pushforward g
    haveI := intUnit_isIso P J.complex J.injective
    pullbackUnit g F ≫ P.rightDerivedFunctorPlus.map (localizedAugmentation J).hom ≫
        inv (P.rightDerivedFunctorPlusUnit.app J.complex) ≫
        DerivedCategory.Plus.Q.map L.resolution =
      (localizedAugmentation I).hom ≫ DerivedCategory.Plus.Q.map L.lift := by
  dsimp only
  let P := Scheme.Modules.pushforward g
  let Q := DerivedCategory.Plus.Q (C := X.Modules)
  letI := intUnit_isIso P J.complex J.injective
  have h := unitOnStalk_on_model P ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app F) J
  have hc := L.commutes
  simp only [Functor.map_comp] at hc
  have h0 : pullbackUnit g F ≫ P.rightDerivedFunctorPlus.map (localizedAugmentation J).hom =
      (stalkLocalization X.Modules).hom.app F ≫ _ :=
    (assoc _ _ _).trans h
  change pullbackUnit g F ≫ P.rightDerivedFunctorPlus.map (localizedAugmentation J).hom ≫
    inv (P.rightDerivedFunctorPlusUnit.app J.complex) ≫ Q.map L.resolution = _
  rw [reassoc_of% h0, IsIso.hom_inv_id_assoc]
  dsimp only [localizedAugmentation, Iso.trans_hom, asIso_hom]
  simp only [Functor.map_comp, assoc]
  erw [hc]
  rfl

private lemma unit_on_sections_replacement {A : CommRingCat.{u}} {X Y : Scheme.{u}}
    (p : X ⟶ Spec A) (g : Y ⟶ X) (F : X.Modules)
    {I : Model F} {J : Model ((Scheme.Modules.pullback g).obj F)}
    (L : UnitModel g F I J) :
    let E := sectionsFunctor (Over.mk p)
    letI : E.Additive := inferInstanceAs ((sectionsFunctor (Over.mk p)).Additive)
    let P := Scheme.Modules.pushforward g
    let ER := E.rightDerivedFunctorPlus
    haveI := intUnit_isIso P J.complex J.injective
    haveI := intUnit_isIso E L.replacement L.injective
    E.rightDerivedFunctorPlusUnit.app I.complex ≫
      ER.map (localizedAugmentation I).inv ≫ ER.map (pullbackUnit g F) ≫
        ER.map (P.rightDerivedFunctorPlus.map (localizedAugmentation J).hom) ≫
        ER.map (inv (P.rightDerivedFunctorPlusUnit.app J.complex)) ≫
        ER.map (DerivedCategory.Plus.Q.map L.resolution) ≫
        inv (E.rightDerivedFunctorPlusUnit.app L.replacement) =
      DerivedCategory.Plus.Q.map (E.mapCochainComplexPlus.map L.lift) := by
  dsimp only
  let P := Scheme.Modules.pushforward g
  let E := sectionsFunctor (Over.mk p)
  letI : E.Additive := inferInstanceAs ((sectionsFunctor (Over.mk p)).Additive)
  let ER := E.rightDerivedFunctorPlus
  letI := intUnit_isIso E L.replacement L.injective
  have h := unit_on_replacement g F L
  simp only [← Functor.map_comp_assoc, h, Iso.inv_hom_id_assoc]
  change E.rightDerivedFunctorPlusUnit.app I.complex ≫
    ER.map (DerivedCategory.Plus.Q.map L.lift) ≫
      inv (E.rightDerivedFunctorPlusUnit.app L.replacement) = _
  have hn := E.rightDerivedFunctorPlusUnit.naturality L.lift
  change DerivedCategory.Plus.Q.map (E.mapCochainComplexPlus.map L.lift) ≫
      E.rightDerivedFunctorPlusUnit.app L.replacement =
    E.rightDerivedFunctorPlusUnit.app I.complex ≫ ER.map (DerivedCategory.Plus.Q.map L.lift) at hn
  rw [← reassoc_of% hn, IsIso.hom_inv_id, comp_id]

end DerivedRoof

section TargetRoof

open CategoryTheory.Category

variable {A B : CommRingCat.{u}} {X Y : Scheme.{u}}
    (φ : A ⟶ B) (p : X ⟶ Spec A) (q : Y ⟶ Spec B)
    (g : Y ⟶ X) (w : g ≫ p = q ≫ Spec.map φ)

private lemma target_on_sections_replacement
    {M : DerivedCategory.Plus Y.Modules} (J : CochainComplex.Plus Y.Modules)
    (j : M ≅ DerivedCategory.Plus.Q.obj J)
    (hJ : ∀ n, Injective (J.obj.X n))
    (K : CochainComplex.Plus X.Modules) (hK : ∀ n, Injective (K.obj.X n))
    (ρ : (Scheme.Modules.pushforward g).mapCochainComplexPlus.obj J ⟶ K) :
    let E := sectionsFunctor (Over.mk p)
    let H := sectionsFunctor (Over.mk q)
    letI : E.Additive := inferInstanceAs ((sectionsFunctor (Over.mk p)).Additive)
    letI : H.Additive := inferInstanceAs ((sectionsFunctor (Over.mk q)).Additive)
    let R := restriction φ
    let P := Scheme.Modules.pushforward g
    let e := pushforwardSectionsIso (X := Over.mk p) (Y := Over.mk q) φ.hom g w
    letI := exactPostcomposition H R J j hJ
    letI := intUnit_isIso P J hJ
    letI := intUnit_isIso E K hK
    R.rightDerivedFunctorPlusUnit.app (H.mapCochainComplexPlus.obj J) ≫
      R.rightDerivedFunctorPlus.map (H.rightDerivedFunctorPlusUnit.app J ≫
        H.rightDerivedFunctorPlus.map j.inv) ≫ inv ((comparisonValue H R).app M) ≫
      e.inv.rightDerivedFunctorPlus.app M ≫ (comparisonValue P E).app M ≫
      E.rightDerivedFunctorPlus.map (P.rightDerivedFunctorPlus.map j.hom) ≫
      E.rightDerivedFunctorPlus.map (inv (P.rightDerivedFunctorPlusUnit.app J)) ≫
      E.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map ρ) ≫
      inv (E.rightDerivedFunctorPlusUnit.app K) =
        DerivedCategory.Plus.Q.map (e.inv.mapCochainComplexPlus.app J) ≫
          DerivedCategory.Plus.Q.map (E.mapCochainComplexPlus.map ρ) := by
  dsimp only
  let E := sectionsFunctor (Over.mk p)
  let H := sectionsFunctor (Over.mk q)
  letI : E.Additive := inferInstanceAs ((sectionsFunctor (Over.mk p)).Additive)
  letI : H.Additive := inferInstanceAs ((sectionsFunctor (Over.mk q)).Additive)
  let R := restriction φ
  let P := Scheme.Modules.pushforward g
  let e := pushforwardSectionsIso (X := Over.mk p) (Y := Over.mk q) φ.hom g w
  letI := exactPostcomposition H R J (Iso.refl _) hJ
  letI := exactPostcomposition H R J j hJ
  letI := intUnit_isIso P J hJ
  letI := intUnit_isIso E K hK
  let RD := R.rightDerivedFunctorPlus
  let HD := H.rightDerivedFunctorPlus
  let ED := E.rightDerivedFunctorPlus
  let PD := P.rightDerivedFunctorPlus
  have h := targetNormalization_naturality P E H R e j.hom
  have h' := targetNormalization P E H R e J
  have hcancel : RD.map (HD.map j.inv) ≫ RD.map (HD.map j.hom) = 𝟙 _ := by
    rw [← RD.map_comp, ← HD.map_comp, j.inv_hom_id, HD.map_id, RD.map_id]
  change R.rightDerivedFunctorPlusUnit.app (H.mapCochainComplexPlus.obj J) ≫
    RD.map (H.rightDerivedFunctorPlusUnit.app J ≫ HD.map j.inv) ≫
      inv ((comparisonValue H R).app M) ≫ e.inv.rightDerivedFunctorPlus.app M ≫
        (comparisonValue P E).app M ≫ ED.map (PD.map j.hom) ≫
        ED.map (inv (P.rightDerivedFunctorPlusUnit.app J)) ≫
        ED.map (DerivedCategory.Plus.Q.map ρ) ≫
        inv (E.rightDerivedFunctorPlusUnit.app K) = _
  rw [RD.map_comp]
  simp only [assoc]
  rw [reassoc_of% h, reassoc_of% hcancel]
  erw [reassoc_of% h', ← ED.map_comp_assoc, IsIso.hom_inv_id, ED.map_id, id_comp,
    ← E.rightDerivedFunctorPlusUnit.naturality_assoc ρ, IsIso.hom_inv_id, comp_id]
  rfl

end TargetRoof

section TransportGlobal

open CategoryTheory.Category
open AdvancedHomologicalAlgebra.CechToCohomology (mapExtendIso_hom_f mapExtendIso_hom_naturality)

@[reassoc]
private lemma mapExtendIso_inv_f {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] (S : C ⥤ D) [S.Additive] (K : CochainComplex C ℕ) (i : ℕ) :
    (mapExtendIso S K intEmbedding).inv.f (i : ℤ) ≫
        S.map (K.extendXIso intEmbedding (intEmbedding_at i)).hom =
      (((S.mapHomologicalComplex (.up ℕ)).obj K).extendXIso intEmbedding (intEmbedding_at i)).hom := by
  rw [← mapExtendIso_hom_f S K intEmbedding (intEmbedding_at i), iso_inv_hom_f_assoc]

private lemma extendMappedIso_naturality {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] [EnoughInjectives C] (S : C ⥤ D) [S.Additive] {K L : CochainComplex C ℕ} (v : K ⟶ L) :
    S.mapCochainComplexPlus.map (extendPlusMap v) ≫ (extendMappedIso S L).hom =
      (extendMappedIso S K).hom ≫
        extendPlusMap ((S.mapHomologicalComplex (.up ℕ)).map v) :=
  (CochainComplex.plus _).ι.map_injective (mapExtendIso_hom_naturality S v intEmbedding)

variable {A B : CommRingCat.{u}} {X Y : Scheme.{u}}
    (φ : A ⟶ B) (p : X ⟶ Spec A) (q : Y ⟶ Spec B)
    (g : Y ⟶ X) (w : g ≫ p = q ≫ Spec.map φ)

set_option maxHeartbeats 900000 in
private lemma pushedGlobalMapPlus_eq (K : CochainComplex Y.Modules ℕ) :
    let E := sectionsFunctor (Over.mk p)
    let H := sectionsFunctor (Over.mk q)
    let R := restriction φ
    let P := Scheme.Modules.pushforward g
    let e := pushforwardSectionsIso (X := Over.mk p) (Y := Over.mk q) φ.hom g w
    pushedGlobalMapPlus φ p q g w K =
      (extendMappedIso E (pushedComplex g K)).inv ≫
        E.mapCochainComplexPlus.map (extendMappedIso P K).inv ≫
        e.hom.mapCochainComplexPlus.app (extendPlus K) ≫
        R.mapCochainComplexPlus.map (extendMappedIso H K).hom := by
  let E := sectionsFunctor (Over.mk p)
  let H := sectionsFunctor (Over.mk q)
  let R := restriction φ
  let P := Scheme.Modules.pushforward g
  let e := pushforwardSectionsIso (X := Over.mk p) (Y := Over.mk q) φ.hom g w
  apply (CochainComplex.plus _).ι.map_injective
  apply HomologicalComplex.hom_ext
  intro n
  by_cases hn : n < 0
  · exact ((global p (pushedComplex g K)).isZero_extend_X intEmbedding n
      (intEmbedding_not_negative n hn)).eq_of_src _ _
  · obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ n)
    let x := (K.extendXIso intEmbedding (intEmbedding_at i)).hom
    let y := ((global q K).extendXIso intEmbedding (intEmbedding_at i)).hom
    apply (cancel_mono (R.map y)).mp
    change (extendTo R (pushedGlobalMap φ p q g w K)).f (i : ℤ) ≫ R.map y =
      ((mapExtendIso E (pushedComplex g K) intEmbedding).inv.f (i : ℤ) ≫
        E.map ((mapExtendIso P K intEmbedding).inv.f (i : ℤ)) ≫
        e.hom.app ((K.extend intEmbedding).X (i : ℤ)) ≫
        R.map ((mapExtendIso H K intEmbedding).hom.f (i : ℤ))) ≫ R.map y
    simp only [assoc, ← R.map_comp]
    dsimp only [y]
    rw [extendTo_f, mapExtendIso_hom_f H K intEmbedding (intEmbedding_at i)]
    change _ = _ ≫ _ ≫ e.hom.app _ ≫ (H ⋙ R).map x
    rw [← e.hom.naturality]
    change _ = _ ≫ E.map ((mapExtendIso P K intEmbedding).inv.f (i : ℤ)) ≫
      E.map (P.map x) ≫ _
    rw [← E.map_comp_assoc]
    dsimp only [x]
    rw [mapExtendIso_inv_f P, mapExtendIso_inv_f_assoc E]
    rfl

private lemma pushedGlobalMapPlus_isIso (K : CochainComplex Y.Modules ℕ) :
    IsIso (pushedGlobalMapPlus φ p q g w K) := by
  let e := pushforwardSectionsIso (X := Over.mk p) (Y := Over.mk q) φ.hom g w
  haveI : IsIso (e.hom.mapCochainComplexPlus.app (extendPlus K)) := by
    apply (ObjectProperty.isIso_hom_iff _).mp
    letI (n : ℤ) : IsIso ((e.hom.mapCochainComplexPlus.app (extendPlus K)).hom.f n) :=
      inferInstanceAs (IsIso (e.hom.app ((K.extend intEmbedding).X n)))
    apply Hom.isIso_of_components
  rw [pushedGlobalMapPlus_eq]
  infer_instance

end TransportGlobal

section TotalRoof

open CategoryTheory.Category

variable {A B : CommRingCat.{u}} {X Y : Scheme.{u}}
    (φ : A ⟶ B) (p : X ⟶ Spec A) (q : Y ⟶ Spec B)
    (g : Y ⟶ X) (w : g ≫ p = q ≫ Spec.map φ)
    {J : Type u} [LinearOrder J] (U : J → X.Opens)

private lemma cechRestrictionPlus_factor {F : X.Modules} {G : Y.Modules}
    (α : F ⟶ (Scheme.Modules.pushforward g).obj G) :
    cechRestrictionPlus φ p q g w U α =
      extendPlusMap ((sheafCechFunctor (X := Over.mk p) U).map α) ≫
        pushedCechMap φ p q g w U G := by
  have h := cechPullback_comm (X := Over.mk p) (Y := Over.mk q) φ.hom g w U α
    (𝟙 ((Scheme.Modules.pushforward g).obj G)) α (𝟙 G) (by simp)
  have hid := ((restriction φ).mapHomologicalComplex (.up ℕ)).map_id
    ((sheafCechFunctor (X := Over.mk q) (pullCover g U)).obj G)
  simp only [CategoryTheory.Functor.map_id] at h
  erw [hid, comp_id] at h
  apply (CochainComplex.plus _).ι.map_injective
  change extendMap (cechPullback (X := Over.mk p) (Y := Over.mk q) φ.hom g w U α) intEmbedding ≫
      (mapExtendIso (restriction φ) _ intEmbedding).inv =
    extendMap ((sheafCechFunctor (X := Over.mk p) U).map α) intEmbedding ≫
      extendMap (cechPullback (X := Over.mk p) (Y := Over.mk q) φ.hom g w U (𝟙 _)) intEmbedding ≫
        (mapExtendIso (restriction φ) _ intEmbedding).inv
  rw [← assoc]
  erw [← extendMap_comp, h]

private abbrev globalPlusMap {K L : CochainComplex X.Modules ℕ} (f : K ⟶ L) :
    extendPlus (global p K) ⟶ extendPlus (global p L) :=
  extendPlusMap (((sectionsFunctor (Over.mk p)).mapHomologicalComplex (.up ℕ)).map f)

set_option maxHeartbeats 1000000 in
private lemma totalRoof [Finite J] (hU : (⨆ j, U j) = ⊤)
    {F : X.Modules} {G : Y.Modules} (α : F ⟶ (Scheme.Modules.pushforward g).obj G)
    (I : InjectiveResolution F) (I' : InjectiveResolution G)
    (M : ResolutionAugmentations (X := Over.mk p) U I)
    (M' : ResolutionAugmentations (X := Over.mk q) (pullCover g U) I')
    (L : CochainComplex X.Modules ℕ) (hL : ∀ n, Injective (L.X n))
    (ℓ : I.cocomplex ⟶ L) (ρ : pushedComplex g I'.cocomplex ⟶ L)
    (h : I.ι.f 0 ≫ ℓ.f 0 = α ≫ (Scheme.Modules.pushforward g).map
      (show G ⟶ I'.cocomplex.X 0 from I'.ι.f 0) ≫ ρ.f 0) :
    let Q := DerivedCategory.Plus.Q (C := ModuleCat.{u} A)
    let R := (restriction φ).mapCochainComplexPlus
    let a := rowMap p U I M
    let a' := R.map (rowMap q (pullCover g U) I' M')
    let b := columnMap p U I M
    let b' := R.map (columnMap q (pullCover g U) I' M')
    let γ := pushedGlobalMapPlus φ p q g w I'.cocomplex
    letI := pushedGlobalMapPlus_isIso φ p q g w I'.cocomplex
    letI := isIso_Q a (ResolutionAugmentations.quasiIso_a M)
    haveI : QuasiIso a'.hom := by
      have := ResolutionAugmentations.quasiIso_a M'
      change QuasiIso (((restriction φ).mapHomologicalComplex (.up ℤ)).map
        (ResolutionAugmentations.a M'))
      infer_instance
    letI := isIso_Q a' ‹QuasiIso a'.hom›
    Q.map (cechRestrictionPlus φ p q g w U α) ≫ Q.map b' ≫ inv (Q.map a') ≫
        inv (Q.map γ) ≫ Q.map (globalPlusMap p ρ) =
      Q.map b ≫ inv (Q.map a) ≫ Q.map (globalPlusMap p ℓ) := by
  let Q := DerivedCategory.Plus.Q (C := ModuleCat.{u} A)
  let R := (restriction φ).mapCochainComplexPlus
  let V := pullCover g U
  let K := I'.cocomplex
  let a := rowMap p U I M
  let a' := R.map (rowMap q V I' M')
  let b := columnMap p U I M
  let b' := R.map (columnMap q V I' M')
  let γ := pushedGlobalMapPlus φ p q g w K
  let t := pushedTotalMap φ p q g w U K
  let c := pushedCechMap φ p q g w U G
  let d := cechRestrictionPlus φ p q g w U α
  letI := pushedTotalMap_isIso φ p q g w U K
  letI := pushedGlobalMapPlus_isIso φ p q g w K
  let a0 := γ ≫ a' ≫ inv t
  let b0 := c ≫ b' ≫ inv t
  let tℓ := resolutionTotalMap p U ℓ
  let tρ := resolutionTotalMap p U ρ
  let aL := rowAugmentation p U L hU hL
  haveI := isIso_Q aL.val aL.property.1
  haveI := isIso_Q a (ResolutionAugmentations.quasiIso_a M)
  haveI hqa' : QuasiIso a'.hom := by
    have := ResolutionAugmentations.quasiIso_a M'
    change QuasiIso (((restriction φ).mapHomologicalComplex (.up ℤ)).map
      (ResolutionAugmentations.a M'))
    infer_instance
  haveI := isIso_Q a' hqa'
  have hI : a ≫ tℓ = globalPlusMap p ℓ ≫ aL.val :=
    resolutionTotalMap_row p U ℓ (ResolutionAugmentations.row_components M) aL.property.2
  have hP : a0 ≫ tρ = globalPlusMap p ρ ≫ aL.val :=
    resolutionTotalMap_row p U ρ (pushedRowComponents φ p q g w U K _ 
      (ResolutionAugmentations.row_components M')) aL.property.2
  have hc : b ≫ tℓ = extendPlusMap ((sheafCechFunctor (X := Over.mk p) U).map α) ≫ b0 ≫ tρ :=
    resolutionTotalMap_column_compare p U ℓ ρ (show F ⟶ I.cocomplex.X 0 from I.ι.f 0)
      ((Scheme.Modules.pushforward g).map (show G ⟶ I'.cocomplex.X 0 from I'.ι.f 0)) α b b0
      (ResolutionAugmentations.column_components M) (pushedColumnComponents φ p q g w U I' _
        (ResolutionAugmentations.column_components M')) h
  change Q.map d ≫ Q.map b' ≫ inv (Q.map a') ≫ inv (Q.map γ) ≫ Q.map (globalPlusMap p ρ) =
    Q.map b ≫ inv (Q.map a) ≫ Q.map (globalPlusMap p ℓ)
  apply (cancel_mono (Q.map aL.val)).mp
  have hIq := Q.congr_map hI
  have hPq := Q.congr_map hP
  have hcq := Q.congr_map hc
  simp only [Functor.map_comp] at hIq hPq
  dsimp only [a0] at hPq
  simp only [Functor.map_comp] at hPq
  simp only [assoc]
  rw [← hPq, ← hIq]
  simp only [assoc, IsIso.inv_hom_id_assoc]
  dsimp only [b0] at hcq
  rw [show d = _ from cechRestrictionPlus_factor φ p q g w U α]
  simpa only [Functor.map_comp, assoc] using hcq.symm

end TotalRoof

section GlobalRoof

open CategoryTheory.Category

private lemma globalLiftNormalization {A : CommRingCat.{u}} {X : Scheme.{u}}
    (p : X ⟶ Spec A) {K L : CochainComplex X.Modules ℕ} (v : K ⟶ L) :
    let E := sectionsFunctor (Over.mk p)
    (extendMappedIso E K).inv ≫ E.mapCochainComplexPlus.map (extendPlusMap v) =
      globalPlusMap p v ≫ (extendMappedIso E L).inv := by
  let E := sectionsFunctor (Over.mk p)
  apply (cancel_mono (extendMappedIso E L).hom).mp
  rw [assoc, extendMappedIso_naturality, Iso.inv_hom_id_assoc, assoc, Iso.inv_hom_id, comp_id]

set_option maxHeartbeats 700000 in
private lemma globalReplacementNormalization
    {A B : CommRingCat.{u}} {X Y : Scheme.{u}}
    (φ : A ⟶ B) (p : X ⟶ Spec A) (q : Y ⟶ Spec B)
    (g : Y ⟶ X) (w : g ≫ p = q ≫ Spec.map φ)
    {K : CochainComplex Y.Modules ℕ} {L : CochainComplex X.Modules ℕ}
    (ρ : pushedComplex g K ⟶ L) :
    let E := sectionsFunctor (Over.mk p)
    let H := sectionsFunctor (Over.mk q)
    let R := restriction φ
    let P := Scheme.Modules.pushforward g
    let e := pushforwardSectionsIso (X := Over.mk p) (Y := Over.mk q) φ.hom g w
    letI := pushedGlobalMapPlus_isIso φ p q g w K
    R.mapCochainComplexPlus.map (extendMappedIso H K).inv ≫
      e.inv.mapCochainComplexPlus.app (extendPlus K) ≫ E.mapCochainComplexPlus.map (roofReplacementPlus g ρ) =
        inv (pushedGlobalMapPlus φ p q g w K) ≫ globalPlusMap p ρ ≫ (extendMappedIso E L).inv := by
  let E := sectionsFunctor (Over.mk p)
  let H := sectionsFunctor (Over.mk q)
  let R := restriction φ
  let P := Scheme.Modules.pushforward g
  let e := pushforwardSectionsIso (X := Over.mk p) (Y := Over.mk q) φ.hom g w
  let γ := pushedGlobalMapPlus φ p q g w K
  letI := pushedGlobalMapPlus_isIso φ p q g w K
  have he : e.hom.mapCochainComplexPlus.app (extendPlus K) ≫
      e.inv.mapCochainComplexPlus.app (extendPlus K) = 𝟙 _ := by
    rw [← NatTrans.comp_app, ← NatTrans.mapCochainComplexPlus_comp, Iso.hom_inv_id,
      NatTrans.mapCochainComplexPlus_id]
    rfl
  apply (cancel_epi γ).mp
  rw [IsIso.hom_inv_id_assoc]
  dsimp only [γ]
  rw [pushedGlobalMapPlus_eq, roofReplacementPlus, Functor.map_comp]
  simp only [assoc]
  erw [← R.mapCochainComplexPlus.map_comp_assoc, Iso.hom_inv_id,
    R.mapCochainComplexPlus.map_id, id_comp, reassoc_of% he,
    ← E.mapCochainComplexPlus.map_comp_assoc, Iso.inv_hom_id,
    E.mapCochainComplexPlus.map_id]
  try rw [id_comp]
  exact globalLiftNormalization p ρ

end GlobalRoof

section Comparison

open CategoryTheory.Category
open Specs.SchemeFoundations.DerivedSchemeSections (stalkComplex mappedStalk)
open Specs.SchemeFoundations.HigherImageBaseChangeMap (UnitModel pullbackUnit)
open SchemeFoundations.HigherImageBaseChangeMap (derivedModelIso)

private lemma exactUnit_map_inv {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] [EnoughInjectives C]
    (R : C ⥤ D) [R.Additive] {V W : CochainComplex.Plus C} (a : V ⟶ W)
    [IsIso (DerivedCategory.Plus.Q.map a)]
    [IsIso (DerivedCategory.Plus.Q.map (R.mapCochainComplexPlus.map a))] :
    R.rightDerivedFunctorPlusUnit.app W ≫
      R.rightDerivedFunctorPlus.map (inv (DerivedCategory.Plus.Q.map a)) =
    inv (DerivedCategory.Plus.Q.map (R.mapCochainComplexPlus.map a)) ≫
      R.rightDerivedFunctorPlusUnit.app V := by
  apply (cancel_epi (DerivedCategory.Plus.Q.map (R.mapCochainComplexPlus.map a))).mp
  rw [IsIso.hom_inv_id_assoc]
  have h := R.rightDerivedFunctorPlusUnit.naturality a
  change DerivedCategory.Plus.Q.map (R.mapCochainComplexPlus.map a) ≫
    R.rightDerivedFunctorPlusUnit.app W = R.rightDerivedFunctorPlusUnit.app V ≫
      R.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map a) at h
  rw [reassoc_of% h, ← R.rightDerivedFunctorPlus.map_comp, IsIso.hom_inv_id, R.rightDerivedFunctorPlus.map_id, comp_id]

private lemma cechComparison_hom {A : CommRingCat.{u}} {X : Scheme.{u}} (p : X ⟶ Spec A)
    {J : Type u} [LinearOrder J] [Fintype J] (U : J → X.Opens)
    {F : X.Modules} (I : InjectiveResolution F)
    (M : ResolutionAugmentations (X := Over.mk p) U I) :
    let E := sectionsFunctor (Over.mk p)
    letI : E.Additive := inferInstanceAs ((sectionsFunctor (Over.mk p)).Additive)
    let Q := DerivedCategory.Plus.Q (C := ModuleCat.{u} A)
    letI := isIso_Q (rowMap p U I M) (ResolutionAugmentations.quasiIso_a M)
    (cechComparison p U I M).hom =
      Q.map (columnMap p U I M) ≫ inv (Q.map (rowMap p U I M)) ≫
        Q.map (extendMappedIso E I.cocomplex).inv ≫
        E.rightDerivedFunctorPlusUnit.app (resolutionModel I).complex ≫
        E.rightDerivedFunctorPlus.map (localizedAugmentation (resolutionModel I)).inv := by
  simp only [cechComparison, derivedModelIso, localizedAugmentation, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, Functor.mapIso_hom, Functor.mapIso_inv, asIso_hom, asIso_inv, Iso.symm_inv]
  rfl

set_option maxHeartbeats 1400000 in
private lemma comparisonForReplacement
    {A B : CommRingCat.{u}} {X Y : Scheme.{u}}
    (φ : A ⟶ B) (p : X ⟶ Spec A) (q : Y ⟶ Spec B)
    (g : Y ⟶ X) (w : g ≫ p = q ≫ Spec.map φ)
    {J : Type u} [LinearOrder J] [Fintype J] (U : J → X.Opens)
    (hU : (⨆ j, U j) = ⊤) (F : X.Modules)
    (I : InjectiveResolution F) (I' : InjectiveResolution ((Scheme.Modules.pullback g).obj F))
    (M : ResolutionAugmentations (X := Over.mk p) U I)
    (M' : ResolutionAugmentations (X := Over.mk q) (pullCover g U) I') :
    CechModelsComputeUnit φ p q g w U F (cechComparison p U I M)
      (cechComparison q (pullCover g U) I' M') := by
  let P := Scheme.Modules.pushforward g
  let E := sectionsFunctor (Over.mk p)
  let H := sectionsFunctor (Over.mk q)
  let R := restriction φ
  letI : E.Additive := inferInstanceAs ((sectionsFunctor (Over.mk p)).Additive)
  letI : H.Additive := inferInstanceAs ((sectionsFunctor (Over.mk q)).Additive)
  let ER := E.rightDerivedFunctorPlus
  let HR := H.rightDerivedFunctorPlus
  let RR := R.rightDerivedFunctorPlus
  let PR := P.rightDerivedFunctorPlus
  let Q := DerivedCategory.Plus.Q (C := ModuleCat.{u} A)
  let Q' := DerivedCategory.Plus.Q (C := ModuleCat.{u} B)
  let RX := R.mapCochainComplexPlus
  let V := pullCover g U
  let G := (Scheme.Modules.pullback g).obj F
  let N := (DerivedCategory.Plus.singleFunctor Y.Modules 0).obj G
  let α := (Scheme.Modules.pullbackPushforwardAdjunction g).unit.app F
  let d := cechRestrictionPlus φ p q g w U α
  let e := pushforwardSectionsIso (X := Over.mk p) (Y := Over.mk q) φ.hom g w
  let i := resolutionModel I
  let j := resolutionModel I'
  let a := rowMap p U I M
  let a' := rowMap q V I' M'
  let b := columnMap p U I M
  let b' := columnMap q V I' M'
  letI := isIso_Q a (ResolutionAugmentations.quasiIso_a M)
  letI := isIso_Q a' (ResolutionAugmentations.quasiIso_a M')
  haveI hqa' : QuasiIso (RX.map a').hom := by
    have := ResolutionAugmentations.quasiIso_a M'
    change QuasiIso ((R.mapHomologicalComplex (.up ℤ)).map (ResolutionAugmentations.a M'))
    infer_instance
  letI := isIso_Q (RX.map a') hqa'
  let jN := localizedAugmentation j
  letI hcomp := exactPostcomposition H R j.complex jN j.injective
  refine ⟨hcomp, ?_⟩
  obtain ⟨L, hL, ℓ, ρ, hρ, hcomm, hcoeff⟩ := natUnitRoof g F I I'
  let K := extendPlus L
  let ℓX := extendPlusMap ℓ
  let ρX := roofReplacementPlus g ρ
  let W : UnitModel g F i j :=
    ⟨K, resolutionModel_injective L hL, ρX, hρ, ℓX, congrArg DerivedCategory.Plus.Q.map hcomm⟩
  letI := intUnit_isIso P j.complex j.injective
  letI := intUnit_isIso E K W.injective
  letI := isIso_Q ρX hρ
  let γ := pushedGlobalMapPlus φ p q g w I'.cocomplex
  letI := pushedGlobalMapPlus_isIso φ p q g w I'.cocomplex
  let after := ER.map (PR.map jN.hom) ≫
      ER.map (inv (P.rightDerivedFunctorPlusUnit.app j.complex)) ≫
      ER.map (DerivedCategory.Plus.Q.map ρX) ≫ inv (E.rightDerivedFunctorPlusUnit.app K)
  haveI : IsIso after := by dsimp only [after]; infer_instance
  apply (cancel_mono after).mp
  have hi := cechComparison_hom p U I M
  have hj := cechComparison_hom q V I' M'
  rw [hi, hj]
  have hsource := unit_on_sections_replacement p g F W
  have htarget := target_on_sections_replacement φ p q g w j.complex jN j.injective K W.injective ρX
  have hR₁ := R.rightDerivedFunctorPlusUnit.naturality b'
  have hR₂ := exactUnit_map_inv R a'
  have hR₃ := R.rightDerivedFunctorPlusUnit.naturality (extendMappedIso H I'.cocomplex).inv
  change Q.map (RX.map b') ≫ R.rightDerivedFunctorPlusUnit.app _ =
    R.rightDerivedFunctorPlusUnit.app _ ≫ RR.map (Q'.map b') at hR₁
  change Q.map (RX.map (extendMappedIso H I'.cocomplex).inv) ≫
      R.rightDerivedFunctorPlusUnit.app (H.mapCochainComplexPlus.obj j.complex) =
    R.rightDerivedFunctorPlusUnit.app _ ≫ RR.map (Q'.map (extendMappedIso H I'.cocomplex).inv) at hR₃
  dsimp only [after]
  simp only [Functor.map_comp, assoc] at htarget ⊢
  rw [← reassoc_of% hR₁, reassoc_of% hR₂, ← reassoc_of% hR₃,
    htarget, hsource]
  have hLeft := Q.congr_map (globalLiftNormalization p ℓ)
  have hRight := Q.congr_map (globalReplacementNormalization φ p q g w ρ)
  change Q.map d ≫ Q.map (RX.map b') ≫ inv (Q.map (RX.map a')) ≫
      Q.map (RX.map (extendMappedIso H I'.cocomplex).inv) ≫
      Q.map (e.inv.mapCochainComplexPlus.app (extendPlus I'.cocomplex)) ≫
      Q.map (E.mapCochainComplexPlus.map (roofReplacementPlus g ρ)) =
    Q.map b ≫ inv (Q.map a) ≫ Q.map (extendMappedIso E I.cocomplex).inv ≫
      Q.map (E.mapCochainComplexPlus.map (extendPlusMap ℓ))
  simp only [Functor.map_comp, Functor.map_inv, assoc] at hLeft hRight ⊢
  erw [hRight, hLeft]
  have hc : I.ι.f 0 ≫ ℓ.f 0 = α ≫ P.map
      (show G ⟶ I'.cocomplex.X 0 from I'.ι.f 0) ≫ ρ.f 0 := by
    simpa only [singleObjXSelf, singleObjXIsoOfEq, eqToIso.inv, eqToHom_refl,
      id_comp] using! hcoeff
  have hh := totalRoof φ p q g w U hU α I I' M M' L hL ℓ ρ hc
  simpa only [assoc] using congrArg (· ≫ Q.map (extendMappedIso E L).inv) hh

/-- The comparison uses the same source Čech isomorphism for every compatible
pullback with affine intersections. -/
theorem comparison : comparisonType.{u} := by
  intro A X p J _ _ U hU hAff F hF
  haveI : F.IsQuasicoherent := hF
  let I := injectiveResolution F
  let M := resolutionAugmentations (X := Over.mk p) U I hU (intersectionAcyclic p hAff F)
  refine ⟨cechComparison p U I M, ?_⟩
  intro B φ Y q g w hAff' hG
  let G := (Scheme.Modules.pullback g).obj F
  haveI : G.IsQuasicoherent := hG
  let I' := injectiveResolution G
  let V := pullCover g U
  let M' := resolutionAugmentations (X := Over.mk q) V I'
    (g.iSup_preimage_eq_top hU) (intersectionAcyclic q hAff' G)
  exact ⟨cechComparison q V I' M', comparisonForReplacement φ p q g w U hU F I I' M M'⟩

end Comparison

end SchemeFoundations.ProperCechDerivedUnit
