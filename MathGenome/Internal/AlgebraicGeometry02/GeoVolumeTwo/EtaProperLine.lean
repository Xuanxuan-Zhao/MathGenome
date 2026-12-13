import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ETAA02
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaInseparable
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaStrict
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ContractingLinearSystem
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaForget
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ETAA06
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ETAA07
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaSlice
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperProjectiveSpace
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaLineDegreeOne
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaProperLine
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaLowEdge
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ETA03
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaFiniteSite
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaPrimeCriterion

/- Reduction to prime-field injectives and comparison over a strict local ring. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Opposite IsLocalRing
open GeoVolumeTwo.Etale GeoVolumeTwo.Etale.Derived GeoVolumeTwo.Etale.Slice
open GeoVolumeTwo.Continuity GeoVolumeTwo.Etale.Coefficients
universe u
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] HasDerivedCategory.standard
namespace GeoVolumeTwo.EtaProperLine

open DerivedCategory.Plus
variable {X Y : Scheme.{u}}

lemma cyclicTorsion (ℓ : ℕ) (h : ℓ.Prime)
    (M : ModSheaf X (cyclicCoefficients X ℓ)) : torsionAb ((drop _ X).obj M) := by
  intro K _ _ s x
  let R := cyclicCoefficients X ℓ
  let e := ((Scheme.pointSmallEtale s).sheafFiberCompIso (underlying R)).app M
  refine ⟨ℓ,h.pos,(ConcreteCategory.bijective_of_isIso e.hom).injective ?_⟩
  erw [map_nsmul,map_zero]
  let N : ModuleCat.{u} R := (Scheme.pointSmallEtale s).sheafFiber.obj M
  change ℓ • (e.hom x : N) = 0
  have hz : (ℓ : R) = 0 := by
    apply ULift.ext
    exact CharP.cast_eq_zero (ZMod ℓ) ℓ
  suffices ∀ y : N, ℓ • y = 0 from this (e.hom x)
  intro y
  rw [← Nat.cast_smul_eq_nsmul R, hz, zero_smul]


open EtaBundleMatrix
lemma charts (A : Type u) [CommRing A] :
    let Z := line (.of A)
    ∃ U V : Z.left.Opens, IsAffineOpen U ∧ IsAffineOpen V ∧
      IsAffineOpen (U ⊓ V) ∧ U ⊔ V = ⊤ := by
  intro Z
  have : IsProper Z.hom := SchemeFoundations.ProperProjectiveSpace.isProper _ _
  have : Z.left.IsSeparated := ⟨by rw [← terminal.comp_from Z.hom]; infer_instance⟩
  obtain ⟨C⟩ := SchemeFoundations.RelativeProjectiveSpace.standardCharts (Spec (.of A)) 1
  have ha (i : Fin 2) : IsAffineOpen (C.opens i) := by
    obtain ⟨e,_,_⟩ := C.affineCoordinates i
    exact IsAffine.of_isIso (C.affineIso i ≪≫ e).hom
  refine ⟨_,_,ha 0,ha 1,(ha 0).inf (ha 1),top_unique (C.cover.ge.trans ?_)⟩
  apply iSup_le
  intro i
  fin_cases i
  · exact le_sup_left
  · exact le_sup_right

lemma closedVanishing (one : Specs.GeoVolumeTwo.EtaLineDegreeOne.vanishing.{u})
    (two : Specs.GeoVolumeTwo.ETAA06.twoOpens.{u})
    (A : Type u) [CommRing A] [HenselianLocalRing A] [IsSepClosed (ResidueField A)]
    (ℓ : ℕ) [Fact ℓ.Prime] :
    let Z := line (.of A)
    let i := HenselianSections.inclusion A
    let R := cyclicCoefficients Z.left ℓ
    ∀ (I : ModSheaf Z.left R) [Injective I] (n : ℕ), 0 < n →
      IsZero ((H (ModuleCat.{u} R) _ n).obj ((inverseImage (ModuleCat.{u} R) i).obj I)) := by
  intro Z i R I _ n hn
  by_cases h : n = 1
  · subst n
    exact one A ℓ I
  have : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
  have : Finite R := inferInstanceAs (Finite (ULift.{u} (ZMod ℓ)))
  have : IsClosedImmersion (EtaHenselStages.closed A) :=
    IsClosedImmersion.spec_of_surjective _ residue_surjective
  have : IsClosedImmersion i := inferInstanceAs
    (IsClosedImmersion (pullback.fst Z.hom (EtaHenselStages.closed A)))
  obtain ⟨U,V,hu,hv,hi,hc⟩ := charts A
  exact IsZero.of_iso (two R i U V hu hv hi hc I n (by omega))
    ((EtaSlice.higherPost (inclusion (ModuleCat.{u} R) _) (atObject _ (identityObject _)) n).app _)
def forgetCoh (R : Type u) [CommRing R] (M : ModSheaf X R) (n : ℕ) :
    (underlying R).obj ((H (ModuleCat.{u} R) X n).obj M) ≅
      (H AddCommGrpCat.{u} X n).obj ((drop R X).obj M) := by
  obtain ⟨ha,hb⟩ := EtaForget.global R X
  let e := (asIso (afterSections R X)).symm ≪≫ asIso (beforeSections R X)
  exact ((EtaSlice.exactHomology (underlying R) n).app
    ((RGamma (ModuleCat.{u} R) X).obj (Low.one M))).symm ≪≫
    (homologyFunctor _ n).mapIso ((e.app (Low.one M)) ≪≫
      (RGamma AddCommGrpCat.{u} X).mapIso ((EtaSlice.singleExact (drop R X)).app M))

def forgetPull (d : continuousChange.{u}) (R : Type u) [CommRing R] (i : Y ⟶ X)
    (M : ModSheaf X R) :
    (inverseImage AddCommGrpCat.{u} i).obj ((drop R X).obj M) ≅
      (drop R Y).obj ((inverseImage (ModuleCat.{u} R) i).obj M) := by
  let a := (EtaDerived.systems.2.2.2 d).1.some
  let m := ((EtaDerived.systems.2.2.2 d).2 R).some
  have := EtaForget.ordinaryPull R d i m a
  exact (asIso ((mateEquiv (m.adj i) (a.adj i)).symm
    ((EtaForget.ordinaryIso R d i).hom ≫ (Iso.refl _).inv))).app M

/-- Closed-fibre comparison with the normalized pullback on cohomology. -/
lemma strictComparison
    (one : Specs.GeoVolumeTwo.EtaLineDegreeOne.vanishing.{u})
    (two : Specs.GeoVolumeTwo.ETAA06.twoOpens.{u})
    (sec : Specs.GeoVolumeTwo.ETAA07.sections.{u})
    (crit : Specs.GeoVolumeTwo.EtaPrimeCriterion.fibre.{u})
    (d : continuousChange.{u}) (a : Adjoints AddCommGrpCat.{u} d)
    (P : Pull AddCommGrpCat.{u} d)
    (A : Type u) [CommRing A] [HenselianLocalRing A] [IsSepClosed (ResidueField A)]
    (ℓ : ℕ) [Fact ℓ.Prime] :
    let Z := line (.of A)
    let i := HenselianSections.inclusion A
    let R := cyclicCoefficients Z.left ℓ
    ∀ (M : ModSheaf Z.left R) (n : ℕ),
      IsIso (along P ((a i).unit.app ((drop R Z.left).obj M))
        (identityObject Z.left) (overIdentity i).inv n) := by
  intro Z i R
  apply crit d a P i R
  intro I hI F G
  refine ⟨sec A F (cyclicTorsion ℓ Fact.out I) d a, ?_⟩
  intro n hn
  let J := (inverseImage (ModuleCat.{u} R) i).obj I
  have hz := (underlying R).map_isZero (closedVanishing one two A ℓ I n hn)
  let e := forgetPull d R i I
  let b := (EtaSlice.higherPost (inclusion AddCommGrpCat.{u} _) (atObject _
    (identityObject (pullback Z.hom (EtaHenselStages.closed A)))) n).app G
  exact IsZero.of_iso hz (b.symm ≪≫ (H AddCommGrpCat.{u} _ n).mapIso e ≪≫
    (forgetCoh R J n).symm)
section
variable {B C : Type (u+1)} [Category.{u+1} B] [Category.{u+1} C]
    [Abelian B] [Abelian C] [EnoughInjectives B]

lemma acyclicSingle (G : B ⥤ C) [G.Additive] [PreservesFiniteLimits G]
    (M : B) (h : EtaForget.Vanishes G M) :
    IsIso (G.rightDerivedFunctorPlusUnit.app (Low.stalkComplex M)) := by
  apply EtaForget.unitOfAcyclicTerms
  intro i n hn
  change IsZero ((higher G n).obj (((HomologicalComplex.single B (.up ℤ) 0).obj M).X i))
  by_cases hi : i = 0
  · subst i
    rw [HomologicalComplex.single_obj_X_self]
    exact h n hn
  exact (higher G n).map_isZero (HomologicalComplex.isZero_single_obj_X _ _ _ _ hi)

omit [EnoughInjectives B] in
lemma singleTransformation {F G : B ⥤ C} [F.Additive] [G.Additive]
    (t : F ⟶ G) (M : B) (h : IsIso (t.app M)) :
    IsIso (t.mapCochainComplexPlus.app (Low.stalkComplex M)) := by
  apply (isIso_iff_of_reflects_iso _ (CochainComplex.Plus.ι C)).mp
  apply +allowSynthFailures HomologicalComplex.Hom.isIso_of_components
  intro i
  change IsIso (t.app (((HomologicalComplex.single B (.up ℤ) 0).obj M).X i))
  by_cases hi : i = 0
  · subst i
    rw [HomologicalComplex.single_obj_X_self]
    exact h
  have hz := HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 M i hi
  exact (F.map_isZero hz).isIso (G.map_isZero hz) _
end

section
variable {B C D E : Type (u+1)}
    [Category.{u+1} B] [Category.{u+1} C] [Category.{u+1} D] [Category.{u+1} E]
    [Abelian B] [Abelian C] [Abelian D] [Abelian E]
    [EnoughInjectives B] [EnoughInjectives C] [EnoughInjectives D] [EnoughInjectives E]
    {L : B ⥤ C} {M : D ⥤ E} {R : C ⥤ B} {S : E ⥤ D}
    {G : B ⥤ D} {J : C ⥤ E} {T : C ⥤ D}
    [L.Additive] [M.Additive] [R.Additive] [S.Additive] [G.Additive] [J.Additive]
    [T.Additive] [PreservesFiniteLimits G] [PreservesFiniteLimits J]

lemma mateOfAcyclic
    (a : L ⊣ R) (b : M ⊣ S) (a' : derive L ⊣ derive R) (b' : derive M ⊣ derive S)
    (ha : compatible a a') (hb : compatible b b')
    (r : R ⋙ G ≅ T) (t : J ⋙ S ≅ T) [IsIso (Derived.comparison r)]
    (N : B) (hi : IsIso (((mateEquiv a b).symm (r.hom ≫ t.inv)).app N))
    (hg : EtaForget.Vanishes G N) (hj : EtaForget.Vanishes J (L.obj N)) :
    IsIso (((mateEquiv a' b').symm
      (inv (Derived.comparison r) ≫ Derived.comparison t)).app (Low.one N)) := by
  have := ha.1
  have := hb.1
  let K := Low.stalkComplex N
  let e : L.mapCochainComplexPlus.obj K ≅ Low.stalkComplex (L.obj N) :=
    ObjectProperty.isoMk _ ((HomologicalComplex.singleMapHomologicalComplex L (.up ℤ) 0).app N)
  have : IsIso (J.rightDerivedFunctorPlusUnit.app (L.mapCochainComplexPlus.obj K)) :=
    (NatTrans.isIso_app_iff_of_iso _ e).mpr (acyclicSingle J _ hj)
  have := acyclicSingle G N hg
  have := singleTransformation _ N hi
  exact IsIso.of_isIso_fac_left (EtaSlice.derivedMate_unit a b a' b' ha hb _ _
    (EtaSlice.squareLaw r t) K)
end
lemma derivedOfAcyclic {W Z : Scheme.{u}} {d : continuousChange.{u}}
    (s : System AddCommGrpCat.{u} d) {p : W ⟶ X} {q : W ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} (w : p ≫ f = q ≫ g)
    (M : AbSheaf X)
    (h : IsIso ((Etale.baseChange (c := d) s.adj w).app M))
    (hf : EtaForget.Vanishes (direct AddCommGrpCat.{u} d f) M)
    (hq : EtaForget.Vanishes (direct AddCommGrpCat.{u} d q)
      ((inverseImage AddCommGrpCat.{u} p).obj M)) :
    IsIso ((s.bc w).app (Low.one M)) := by
  have := s.add p
  have := s.add g
  have := (s.law p).1
  have := (s.law g).1
  have := s.compIso p f _ rfl
  have := (s.adj f).isRightAdjoint
  have := (s.adj q).isRightAdjoint
  exact mateOfAcyclic (s.adj p) (s.adj g) (s.derivedAdj p) (s.derivedAdj g)
    (s.law p) (s.law g) (directComp AddCommGrpCat.{u} d p f _ rfl)
    (directComp AddCommGrpCat.{u} d q g _ w) M h hf hq

/-- On prime-field injectives only the ordinary mate and target acyclicity remain. -/
lemma reduceToInjectives (criterion : Specs.GeoVolumeTwo.EtaPrimeCriterion.criterion.{u})
    (d : continuousChange.{u}) (s : System AddCommGrpCat.{u} d)
    {W T S : Scheme.{u}} {p : W ⟶ (projectiveSpace S 1).left}
    {q : W ⟶ T} {g : T ⟶ S}
    (h : IsPullback p q (projectiveSpace S 1).hom g)
    (localResult : ∀ (ℓ : ℕ), ℓ.Prime →
      ∀ (I : ModSheaf (projectiveSpace S 1).left (cyclicCoefficients (projectiveSpace S 1).left ℓ))
        [Injective I],
      let M := (drop _ _).obj I
      IsIso ((Etale.baseChange (c := d) s.adj h.w).app M) ∧
      EtaForget.Vanishes (direct AddCommGrpCat.{u} d q)
        ((inverseImage AddCommGrpCat.{u} p).obj M)) :
    ∀ F : AbSheaf (projectiveSpace S 1).left, torsionAb F →
      IsIso ((s.bc h.w).app (Low.one F)) := by
  have : IsProper (projectiveSpace S 1).hom := SchemeFoundations.ProperProjectiveSpace.isProper _ _
  apply criterion d s h
  intro ℓ hℓ I hI
  obtain ⟨h0,hpos⟩ := localResult ℓ hℓ I
  exact derivedOfAcyclic s h.w _ h0 (EtaForget.pushAcyclic _ I d _) hpos

end GeoVolumeTwo.EtaProperLine
end

/- Transport global cohomology between models of the projective line. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Opposite IsLocalRing
open GeoVolumeTwo.Etale GeoVolumeTwo.Etale.Derived GeoVolumeTwo.Etale.Slice
open GeoVolumeTwo.Continuity GeoVolumeTwo.Etale.Coefficients
universe u
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] HasDerivedCategory.standard
namespace GeoVolumeTwo.EtaProperLine
open EtaBundleMatrix
variable {X Y S T : Scheme.{u}} {d : continuousChange.{u}}

def HasLineCharts (f : X ⟶ S) : Prop :=
  ∀ {U : Scheme.{u}} (g : U ⟶ S), ∃ p, IsPullback p (projectiveSpace U 1).hom f g

lemma lineCharts (S : Scheme.{u}) : HasLineCharts (projectiveSpace S 1).hom := by
  intro U g
  obtain ⟨C⟩ := SchemeFoundations.RelativeProjectiveSpace.standardCharts S 1
  obtain ⟨D⟩ := SchemeFoundations.RelativeProjectiveSpace.standardCharts U 1
  obtain ⟨_,p,_,_,_,_,h,_⟩ := SchemeFoundations.RelativeProjectiveSpace.baseChange g 1 C D
  exact ⟨p,h⟩

lemma chartsPullback {p : Y ⟶ X} {q : Y ⟶ T} {f : X ⟶ S} {g : T ⟶ S}
    (h : IsPullback p q f g) (hf : HasLineCharts f) : HasLineCharts q := by
  intro U t
  obtain ⟨_,w⟩ := hf (t ≫ g)
  exact ⟨_,w.of_right' h⟩

abbrev cohom {X : Scheme.{u}} (F : AbSheaf X) (n : ℕ) :=
  (H AddCommGrpCat.{u} X n).obj F
abbrev res (f : Y ⟶ X) (F : AbSheaf X) := (inverseImage AddCommGrpCat.{u} f).obj F

def onGlobal (F : AbSheaf X) (n : ℕ) :
    cohom F n ≅ groupAt F (identityObject X) n :=
  (EtaSlice.higherPost (inclusion AddCommGrpCat.{u} X) (atObject _ (identityObject X)) n).app F

lemma transportCoh (a : Adjoints AddCommGrpCat.{u} d) (P : Pull AddCommGrpCat.{u} d)
    {Z : Scheme.{u}} (i : Y ⟶ X) [IsIso i] (p : X ⟶ Z) (r : Y ⟶ Z)
    (w : r = i ≫ p) (F : AbSheaf Z) (n : ℕ) :
    Nonempty (cohom (res p F) n ≅ cohom (res r F) n) := by
  have : (direct AddCommGrpCat.{u} d i).IsEquivalence :=
    EtaInseparable.directEquivalence d i (inv i)
      (by rw [IsIso.inv_hom_id]; exact EtaImages.changeId _)
      (by rw [IsIso.hom_inv_id]; exact EtaImages.changeId _)
  let t := along P ((a i).unit.app (res p F)) (identityObject X) (overIdentity i).inv n
  have : IsIso t := EtaInseparable.restriction P i a _ _ _ _
  exact ⟨onGlobal _ n ≪≫ asIso t ≪≫ (onGlobal _ n).symm ≪≫
    (H AddCommGrpCat.{u} _ n).mapIso ((inverseComp (c := d) a i p r w).app F).symm⟩

lemma fieldDim {k : Type u} [Field k] {p : X ⟶ Spec (.of k)} (hp : HasLineCharts p) :
    topologicalKrullDim X = 1 := by
  obtain ⟨i,h⟩ := hp (𝟙 _)
  have : IsIso i := h.isIso_fst_of_isIso
  exact (i.homeomorph.isHomeomorph.topologicalKrullDim_eq i).symm.trans
    (SchemeFoundations.ContractingLinearSystem.projectiveLine_integral_and_dimension k).2

variable (one : Specs.GeoVolumeTwo.EtaLineDegreeOne.vanishing.{u})
    (two : Specs.GeoVolumeTwo.ETAA06.twoOpens.{u})
    (sec : Specs.GeoVolumeTwo.ETAA07.sections.{u})
    (crit : Specs.GeoVolumeTwo.EtaPrimeCriterion.fibre.{u})
    (field : Specs.GeoVolumeTwo.ETAA02.restriction.{u})

include one two sec crit in
lemma closedCoh (a : Adjoints AddCommGrpCat.{u} d) (P : Pull AddCommGrpCat.{u} d)
    (A : Type u) [CommRing A] [HenselianLocalRing A] [IsSepClosed (ResidueField A)]
    (ℓ : ℕ) [Fact ℓ.Prime] (F : AbSheaf (line (.of A)).left)
    (M : ModSheaf (line (.of A)).left (cyclicCoefficients (line (.of A)).left ℓ))
    (e : F ≅ (drop _ _).obj M) (n : ℕ) :
    Nonempty (cohom F n ≅ cohom (res (HenselianSections.inclusion A) F) n) := by
  let i := HenselianSections.inclusion A
  let t := along P ((a i).unit.app ((drop _ _).obj M)) (identityObject _) (overIdentity i).inv n
  have : IsIso t := strictComparison one two sec crit d a P A ℓ M n
  exact ⟨(H AddCommGrpCat.{u} _ n).mapIso e ≪≫ onGlobal _ n ≪≫ asIso t ≪≫
    (onGlobal _ n).symm ≪≫ (H AddCommGrpCat.{u} _ n).mapIso
      ((inverseImage AddCommGrpCat.{u} i).mapIso e.symm)⟩

include field in
lemma extendCoh (s : System AddCommGrpCat.{u} d)
    {k K : Type u} [Field k] [Field K] [IsSepClosed k] [IsSepClosed K]
    (p : X ⟶ Spec (.of k)) [IsProper p] (hp : HasLineCharts p) (e : k →+* K)
    (F : AbSheaf X) (ht : torsionAb F) (n : ℕ) :
    Nonempty (cohom F n ≅ cohom (res (pullback.fst p (Spec.map (CommRingCat.ofHom e))) F) n) := by
  let := e.toAlgebra
  let r := pullback.fst p (QC.specMap (k := k) K)
  have hd : HasDimensionAtMostOne X := (fieldDim hp).le
  have hr := EtaSlice.globalComp AddCommGrpCat.{u} d s r
  have := field p hd K F ht n s hr
  exact ⟨asIso (pullCohomology s r hr (M := F) (𝟙 _) n)⟩

abbrev fibreCoh (f : X ⟶ S) (g : Y ⟶ S) (F : AbSheaf X) (n : ℕ) :=
  cohom (res (pullback.fst f g) F) n

lemma identifyFibre (a : Adjoints AddCommGrpCat.{u} d) (P : Pull AddCommGrpCat.{u} d)
    {p : Y ⟶ X} {q : Y ⟶ T} {f : X ⟶ S} {g : T ⟶ S}
    (h : IsPullback p q f g) (F : AbSheaf X) (n : ℕ) :
    Nonempty (fibreCoh f g F n ≅ cohom (res p F) n) :=
  transportCoh a P h.isoPullback.hom _ _ h.isoPullback_hom_fst.symm F n

def composeRes (a : Adjoints AddCommGrpCat.{u} d) (f : X ⟶ S) (p : Y ⟶ X)
    (F : AbSheaf S) (n : ℕ) :
    cohom (res p (res f F)) n ≅ cohom (res (p ≫ f) F) n :=
  (H AddCommGrpCat.{u} _ n).mapIso ((inverseComp (c := d) a p f _ rfl).app F).symm

lemma changeBaseCoh (a : Adjoints AddCommGrpCat.{u} d) (P : Pull AddCommGrpCat.{u} d)
    {p : Y ⟶ X} {q : Y ⟶ T} {f : X ⟶ S} {g : T ⟶ S}
    (h : IsPullback p q f g) {U : Scheme.{u}} (t : U ⟶ T) (F : AbSheaf X) (n : ℕ) :
    Nonempty (fibreCoh q t (res p F) n ≅ fibreCoh f (t ≫ g) F n) := by
  obtain ⟨e⟩ := identifyFibre a P ((IsPullback.of_hasPullback q t).paste_horiz h) F n
  exact ⟨composeRes (d := d) a p (pullback.fst q t) F n ≪≫ e.symm⟩

lemma torsionOfModule (ℓ : ℕ) [Fact ℓ.Prime] (F : AbSheaf X)
    (M : ModSheaf X (cyclicCoefficients X ℓ)) (e : F ≅ (drop _ _).obj M) :
    torsionAb F := by
  intro K _ _ t x
  let i := (stalkAb t).mapIso e
  obtain ⟨m,hm,hx⟩ := cyclicTorsion ℓ Fact.out M K t (i.hom x)
  refine ⟨m,hm,(ConcreteCategory.bijective_of_isIso i.hom).injective ?_⟩
  erw [map_nsmul,map_zero]
  exact hx

end GeoVolumeTwo.EtaProperLine
end

/- Compare both stalks with cohomology over the same geometric field. For positive degrees an isomorphism of objects suffices to transport vanishing. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Opposite IsLocalRing
open GeoVolumeTwo.Etale GeoVolumeTwo.Etale.Derived GeoVolumeTwo.Etale.Slice
open GeoVolumeTwo.Continuity GeoVolumeTwo.Etale.Coefficients
universe u
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] HasDerivedCategory.standard
namespace GeoVolumeTwo.EtaProperLine
open EtaBundleMatrix
variable (one : Specs.GeoVolumeTwo.EtaLineDegreeOne.vanishing.{u})
    (two : Specs.GeoVolumeTwo.ETAA06.twoOpens.{u})
    (sec : Specs.GeoVolumeTwo.ETAA07.sections.{u})
    (crit : Specs.GeoVolumeTwo.EtaPrimeCriterion.fibre.{u})
    (field : Specs.GeoVolumeTwo.ETAA02.restriction.{u})

variable {X Y S T : Scheme.{u}} {d : continuousChange.{u}}
include one two sec crit field

lemma geometricClosed (s : System AddCommGrpCat.{u} d)
    (a : Adjoints AddCommGrpCat.{u} d) (P : Pull AddCommGrpCat.{u} d)
    (A : Type u) [CommRing A] [HenselianLocalRing A] [IsSepClosed (ResidueField A)]
    {K : Type u} [Field K] [IsSepClosed K] (e : ResidueField A →+* K)
    (ℓ : ℕ) [Fact ℓ.Prime] (F : AbSheaf (line (.of A)).left)
    (M : ModSheaf (line (.of A)).left (cyclicCoefficients (line (.of A)).left ℓ))
    (u : F ≅ (drop _ _).obj M) (n : ℕ) :
    Nonempty (cohom F n ≅ fibreCoh (line (.of A)).hom
      (Spec.map (CommRingCat.ofHom (e.comp (residue A)))) F n) := by
  let Z := line (.of A)
  let r := EtaHenselStages.closed A
  let i := pullback.fst Z.hom r
  let q := pullback.snd Z.hom r
  let h := IsPullback.of_hasPullback Z.hom r
  have : IsProper Z.hom := SchemeFoundations.ProperProjectiveSpace.isProper _ _
  have : IsProper q := inferInstanceAs (IsProper (pullback.snd Z.hom r))
  let R := cyclicCoefficients Z.left ℓ
  let J := (inverseImage (ModuleCat.{u} R) i).obj M
  have ht := torsionOfModule ℓ (res i F) J
    ((inverseImage AddCommGrpCat.{u} i).mapIso u ≪≫ forgetPull d R i M)
  obtain ⟨c⟩ := closedCoh one two sec crit a P A ℓ F M u n
  obtain ⟨b⟩ := extendCoh field s q (chartsPullback h (lineCharts _)) e (res i F) ht n
  obtain ⟨v⟩ := changeBaseCoh a P h (Spec.map (CommRingCat.ofHom e)) F n
  rw [show Spec.map (CommRingCat.ofHom (e.comp (residue A))) = Spec.map (CommRingCat.ofHom e) ≫ r from EtaStrict.sp_comp (residue A) e]
  exact ⟨c ≪≫ b ≪≫ v⟩

lemma stalkFibre (loc : Specs.GeoVolumeTwo.ETA01.localization.{u})
    (s : System AddCommGrpCat.{u} d) (f : X ⟶ S) [QuasiCompact f] [QuasiSeparated f]
    (hf : HasLineCharts f) {K : Type u} [Field K] [IsSepClosed K] (t : Point S K)
    (ℓ : ℕ) [Fact ℓ.Prime] (F : AbSheaf X) (M : ModSheaf X (cyclicCoefficients X ℓ))
    (u : F ≅ (drop _ _).obj M) (n : ℕ) :
    Nonempty ((stalkAb t).obj ((Rq (A := AddCommGrpCat.{u}) d f n).obj F) ≅
      fibreCoh f t F n) := by
  obtain ⟨a,P,h⟩ := loc d
  obtain ⟨_,_,comp⟩ := h f t n
  obtain ⟨A,hA,r,hr,e,p,⟨hp⟩,w,hb,_,_,_,ha⟩ := EtaStrict.strict t
  rw [ite_eq_left rfl] at ha
  have := ha.2.1
  let g := Spec.map (CommRingCat.ofHom r) ≫ S.fromSpecStalk (t (closedPoint K))
  let b := Spec.map (CommRingCat.ofHom (e.comp (residue A)))
  have eq : b ≫ g = t := by
    have := (EtaStrict.indexing t).2.1
    obtain ⟨i⟩ := IsCofiltered.nonempty (C := EtaStrict.N t)
    rw [show g = p.app i ≫ EtaStrict.base t i from (w i).symm, ← Category.assoc]
    exact (congrArg (· ≫ EtaStrict.base t i) (hb i)).trans (Over.w i.val)
  obtain ⟨_,v,_⟩ := comp A p hp g w
  obtain ⟨l,hl⟩ := hf g
  let j := hl.flip.isoPullback
  obtain ⟨x⟩ := transportCoh a P j.hom (pullback.snd g f) l hl.flip.isoPullback_hom_snd.symm F n
  let R := cyclicCoefficients X ℓ
  let J := (inverseImage (ModuleCat.{u} R) l).obj M
  obtain ⟨y⟩ := geometricClosed one two sec crit field s a P A e ℓ (res l F) J
    ((inverseImage AddCommGrpCat.{u} l).mapIso u ≪≫ forgetPull d R l M) n
  obtain ⟨z⟩ := changeBaseCoh a P hl b F n
  rw [eq] at z
  exact ⟨v.app F ≪≫ x ≪≫ y ≪≫ z⟩

lemma positiveAfterChange (loc : Specs.GeoVolumeTwo.ETA01.localization.{u})
    (s : System AddCommGrpCat.{u} d)
    {p : Y ⟶ X} {q : Y ⟶ T} {f : X ⟶ S} {g : T ⟶ S}
    [IsProper f] (h : IsPullback p q f g) (hf : HasLineCharts f)
    (ℓ : ℕ) [Fact ℓ.Prime] (I : ModSheaf X (cyclicCoefficients X ℓ)) [Injective I] :
    EtaForget.Vanishes (direct AddCommGrpCat.{u} d q)
      (res p ((drop _ _).obj I)) := by
  intro n hn
  have : IsProper q := by rw [← h.isoPullback_hom_snd]; infer_instance
  apply (EtaForget.stalks T).isZero_iff.mpr
  intro x
  let t := x.pt
  let R := cyclicCoefficients X ℓ
  let F := (drop R X).obj I
  let J := (inverseImage (ModuleCat.{u} R) p).obj I
  obtain ⟨u⟩ := stalkFibre one two sec crit field loc s q (chartsPullback h hf)
    t ℓ (res p F) J (forgetPull d R p I) n
  obtain ⟨v⟩ := stalkFibre one two sec crit field loc s f hf (t ≫ g) ℓ F I (Iso.refl _) n
  obtain ⟨a,P,_⟩ := loc d
  obtain ⟨e⟩ := changeBaseCoh a P h t F n
  exact IsZero.of_iso ((stalkAb (t ≫ g)).map_isZero (EtaForget.pushAcyclic R I d f n hn))
    (u ≪≫ e ≪≫ v.symm)

end GeoVolumeTwo.EtaProperLine
end

/- Recover invertibility of the ordinary section map from degree-zero cohomology. The map from sections of the direct image into the derived composite is monic. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Opposite IsLocalRing
open GeoVolumeTwo.Etale GeoVolumeTwo.Etale.Derived GeoVolumeTwo.Etale.Slice
open GeoVolumeTwo.Etale.Coefficients
universe u
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] HasDerivedCategory.standard
namespace GeoVolumeTwo.EtaProperLine
open DerivedCategory.Plus Pretriangulated Low

section
variable {C : Type (u+1)} [Category.{u+1} C] [Abelian C]
    {D : Type (u+1)} [Category.{u} D] [Abelian D]

lemma rowMono (F : DerivedCategory.Plus C ⥤ DerivedCategory.Plus D)
    [F.CommShift ℤ] [F.IsTriangulated]
    (hf : ∀ (X : DerivedCategory.Plus C) (n : ℤ), X.IsGE n → (F.obj X).IsGE n)
    {X : C} {Y : DerivedCategory.Plus C} [Y.IsGE 0] (r : one X ⟶ Y)
    (hr : ∀ Z : C, Function.Bijective (fun f : one Z ⟶ one X => f ≫ r)) :
    Mono ((homologyFunctor D 0).map (F.map r)) := by
  let t := F.mapTriangle.obj ((TStructure.t.triangleLEGT 0).obj Y)
  have ht : t ∈ distTriang _ := F.map_distinguished _ (TStructure.t.triangleLEGT_distinguished 0 Y)
  let H := homologyFunctor D 0
  have hm : Mono ((H.shift (0 : ℤ)).map t.mor₁) := by
    have hq : t.obj₃.IsGE 0 := hf _ _ (EtaLowEdge.truncBound Y 0 (by intros; omega))
    apply (H.homologySequence_mono_shift_map_mor₁_iff t ht (-1) 0 (by decide)).mpr
    exact (isZero_homology_of_isGE t.obj₃ 0 (-1) (by decide)).eq_of_src _ _
  have := EtaLowEdge.truncIso r hr
  rw [← TStructure.t.liftTruncLE_ι r 0, F.map_comp, Functor.map_comp]
  change Mono (_ ≫ (H.shift (0 : ℤ)).map t.mor₁)
  infer_instance

lemma isoLeft {U V W : D} (f : U ⟶ V) (g : V ⟶ W) [Mono g] (h : IsIso (f ≫ g)) :
    IsIso f := by
  have : Epi g := epi_of_epi f g
  have := isIso_of_mono_of_epi g
  exact (isIso_comp_right_iff f g).mp h
end

variable {X Y : Scheme.{u}} {d : continuousChange.{u}}

lemma unitRow (s : System AddCommGrpCat.{u} d) (f : X ⟶ Y) (F : AbSheaf Y) :
    (singleFunctor _ 0).map ((s.adj f).unit.app F) ≫
      row s f ((inverseImage AddCommGrpCat.{u} f).obj F) =
    (s.derivedAdj f).homEquiv _ _ ((pullOne s f F).hom ≫ (singleFunctor _ 0).map (𝟙 _)) := by
  have := s.add f
  unfold row pullOne
  erw [← (s.derivedAdj f).homEquiv_naturality_left, ← Category.assoc, EtaLowEdge.oneNat,
    Category.assoc, ← Functor.map_comp, (s.adj f).left_triangle_components]
  rfl

def GlobalGE : Prop :=
  ∀ (X : Scheme.{u}) (K : DerivedCategory.Plus (AbSheaf X)) (n : ℤ),
    K.IsGE n → ((RGamma AddCommGrpCat.{u} X).obj K).IsGE n

lemma sectionsOfZero (ge : GlobalGE.{u}) (s : System AddCommGrpCat.{u} d)
    (f : X ⟶ Y) (F : AbSheaf Y)
    (hf : IsIso (Derived.comparison (sectionsIso AddCommGrpCat.{u} d f)))
    (h : IsIso (pullCohomology s f hf (M := F) (𝟙 _) 0)) :
    IsIso ((sections AddCommGrpCat.{u} Y).map ((s.adj f).unit.app F)) := by
  let L := sections AddCommGrpCat.{u} Y
  let G := (inverseImage AddCommGrpCat.{u} f).obj F
  have := EtaLowEdge.pushGE s f (one G) 0 inferInstance
  have hr := rowMono (derive L) (ge Y) (row s f G) (EtaLowEdge.rowBij s f G)
  have h0 : IsIso ((higher L 0).map ((s.adj f).unit.app F)) := by
    apply isoLeft _ ((homologyFunctor _ 0).map ((derive L).map (row s f G)))
    change IsIso ((homologyFunctor _ 0).map ((derive L).map
      ((singleFunctor _ 0).map ((s.adj f).unit.app F))) ≫ _)
    rw [← Functor.map_comp, ← Functor.map_comp, unitRow]
    unfold pullCohomology at h
    rw [Functor.map_comp, isIso_comp_right_iff] at h
    exact h
  exact (NatIso.isIso_map_iff (EtaForget.higherZero L) _).mp h0

end GeoVolumeTwo.EtaProperLine
end

/- Track section maps on pointed neighbourhoods. The graph maps below evaluate a section after pullback along a specified lift. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Opposite IsLocalRing
open GeoVolumeTwo.Etale GeoVolumeTwo.Etale.Slice
open GeoVolumeTwo.EtaFiniteSite
universe u
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] HasDerivedCategory.standard
namespace GeoVolumeTwo.EtaProperLine

variable {X Y Z W S T : Scheme.{u}} {d : continuousChange.{u}}
    {F : AbSheaf X} {G : AbSheaf Y} {J : AbSheaf Z}
    {q : Y ⟶ X} {p : Z ⟶ Y} {r : Z ⟶ X}

def graphOf {U : X.Etale} (z : Y ⟶ U.left) (h : z ≫ U.hom = q) :
    identityObject Y ⟶ (change q).obj U :=
  MorphismProperty.Over.homMk (pullback.lift z (𝟙 Y) (h.trans (Category.id_comp q).symm))
    (pullback.lift_snd ..) trivial

abbrev Γ₀ (F : AbSheaf X) := F.obj.obj (op (identityObject X))

def leg (α : F ⟶ (direct AddCommGrpCat.{u} d q).obj G)
    (U : X.Etale) (z : Y ⟶ U.left) (h : z ≫ U.hom = q) :
    F.obj.obj (op U) ⟶ Γ₀ G :=
  α.hom.app (op U) ≫ G.obj.map (graphOf (U := U) z h).op

abbrev onSections (β : G ⟶ (direct AddCommGrpCat.{u} d p).obj J) : Γ₀ G ⟶ Γ₀ J :=
  β.hom.app (op (identityObject Y)) ≫ J.obj.map (overIdentity p).inv.op

lemma legComp (α : F ⟶ (direct AddCommGrpCat.{u} d q).obj G)
    (β : G ⟶ (direct AddCommGrpCat.{u} d p).obj J) (w : r = p ≫ q)
    (U : X.Etale) (z : Y ⟶ U.left) (h : z ≫ U.hom = q) :
    leg α U z h ≫ onSections β =
      leg (α ≫ push β q r w) U (p ≫ z) (by rw [Category.assoc,h,w]) := by
  let e := graphOf (U := U) z h
  let k := graphOf (U := U) (p ≫ z) (show (p ≫ z) ≫ U.hom = r by rw [Category.assoc,h,w])
  have hk : k ≫ (cmp w).app U = (overIdentity p).inv ≫ (change p).map e := by
    apply MorphismProperty.Over.Hom.ext
    change k.left ≫ ((EtaFiniteSite.cmp w).app U).left = (overIdentity p).inv.left ≫ ((change p).map e).left
    apply pullback.hom_ext
    · apply pullback.hom_ext <;> simp [e,k,graphOf,EtaFiniteSite.cmp,overIdentity,change]
    · simp [e,k,graphOf,EtaFiniteSite.cmp,overIdentity,change]
  unfold leg onSections
  change (_ ≫ G.obj.map e.op) ≫ _ ≫ _ =
    (α.hom.app _ ≫ (push β q r w).hom.app _) ≫ J.obj.map k.op
  rw [push_app,Category.assoc,← Category.assoc (G.obj.map e.op), β.hom.naturality]
  change _ ≫ (_ ≫ J.obj.map ((change p).map e).op) ≫ _ = _
  simp only [Category.assoc,← Functor.map_comp,← op_comp,hk]

lemma legPush (α : F ⟶ (direct AddCommGrpCat.{u} d q).obj G)
    (f : X ⟶ S) (g : Y ⟶ S) (w : g = q ≫ f) (U : S.Etale) (z : Y ⟶ U.left)
    (h : z ≫ U.hom = g) :
    leg (push α f g w) U z h =
      leg α ((change f).obj U) (pullback.lift z q (h.trans w)) (pullback.lift_snd ..) := by
  let e := graphOf (U := U) z h
  let k := graphOf (U := (change f).obj U) (pullback.lift z q (h.trans w)) (pullback.lift_snd ..)
  have he : e ≫ (cmp w).app U = k := by
    apply MorphismProperty.Over.Hom.ext
    change e.left ≫ ((EtaFiniteSite.cmp w).app U).left = k.left
    apply pullback.hom_ext
    · apply pullback.hom_ext <;> simp [e,k,graphOf,EtaFiniteSite.cmp,change]
    · simp [e,k,graphOf,EtaFiniteSite.cmp,change]
  unfold leg
  rw [push_app,Category.assoc,← Functor.map_comp,← op_comp,he]

variable {K : Type u} [Field K] [IsAlgClosed K]

def Computes (s : Point S K) {f : X ⟶ S} (M : AbSheaf S) (l : X ⟶ Spec (.of K))
    (w : l ≫ s = f) (a : M ⟶ (direct AddCommGrpCat.{u} d f).obj F) : Prop :=
  ∃ e : (stalkAb s).obj M ≅ Γ₀ F, ∀ (U : S.Etale) (x : (Scheme.pointSmallEtale s).fiber.obj U),
    (Scheme.pointSmallEtale s).toPresheafFiber U x M.obj ≫ e.hom =
      leg a U (l ≫ x.left) (by rw [Category.assoc,show x.left ≫ U.hom = s from Over.w x,w])

lemma computesComp {s : Point S K} {f : X ⟶ S} {M : AbSheaf S} {l : X ⟶ Spec (.of K)}
    {w : l ≫ s = f} {a : M ⟶ (direct AddCommGrpCat.{u} d f).obj F}
    (ha : Computes s M l w a)
    (b : F ⟶ (direct AddCommGrpCat.{u} d q).obj G) (hb : IsIso (onSections b)) :
    Computes s M (q ≫ l) (show (q ≫ l) ≫ s = q ≫ f by rw [Category.assoc,w])
      (a ≫ push b f _ rfl) := by
  obtain ⟨e,he⟩ := ha
  refine ⟨e ≪≫ asIso (onSections b),fun U x => ?_⟩
  rw [Iso.trans_hom,asIso_hom,← Category.assoc,he,legComp _ _ (show q ≫ f = q ≫ f from rfl)]
  simp only [Category.assoc]

variable (a : Adjoints AddCommGrpCat.{u} d)

lemma unitComp (w : r = p ≫ q) (F : AbSheaf X) :
    (a q).unit.app F ≫ push ((a p).unit.app ((inverseImage AddCommGrpCat.{u} q).obj F)) q r w =
      (a r).unit.app F ≫ (direct AddCommGrpCat.{u} d r).map
        ((inverseComp (c := d) a p q r w).hom.app F) := by
  have h := unit_conjugateEquiv_symm ((a q).comp (a p)) (a r)
    (directComp AddCommGrpCat.{u} d p q r w).hom F
  unfold push
  rw [← Category.assoc]
  exact h

lemma legPost (α : F ⟶ (direct AddCommGrpCat.{u} d q).obj G)
    {G' : AbSheaf Y} (t : G ⟶ G') (U : X.Etale) (z : Y ⟶ U.left) (h : z ≫ U.hom = q) :
    leg (α ≫ (direct AddCommGrpCat.{u} d q).map t) U z h =
      leg α U z h ≫ t.hom.app (op (identityObject Y)) := by
  let e := graphOf (U := U) z h
  change (_ ≫ t.hom.app _) ≫ G'.obj.map e.op = (_ ≫ G.obj.map e.op) ≫ _
  rw [Category.assoc,Category.assoc,t.hom.naturality]

lemma computesPost {s : Point S K} {f : X ⟶ S} {M : AbSheaf S} {l : X ⟶ Spec (.of K)}
    {w : l ≫ s = f} {b : M ⟶ (direct AddCommGrpCat.{u} d f).obj F}
    {F' : AbSheaf X} (t : F ≅ F') :
    Computes s M l w (b ≫ (direct AddCommGrpCat.{u} d f).map t.hom) ↔ Computes s M l w b := by
  let i := (sheafToPresheaf X.smallEtaleTopology AddCommGrpCat.{u}).mapIso t
  let j := i.app (op (identityObject X))
  constructor
  · rintro ⟨e,he⟩
    refine ⟨e ≪≫ j.symm,fun U x => ?_⟩
    rw [Iso.trans_hom,← Category.assoc,he,legPost,Category.assoc]
    change _ ≫ j.hom ≫ j.inv = _
    rw [Iso.hom_inv_id,Category.comp_id]
  · rintro ⟨e,he⟩
    refine ⟨e ≪≫ j,fun U x => ?_⟩
    rw [Iso.trans_hom,← Category.assoc,he,legPost]
    rfl

lemma postPush {G' : AbSheaf Y} (t : G ⟶ G')
    (α : F ⟶ (direct AddCommGrpCat.{u} d q).obj G)
    (f : X ⟶ S) (g : Y ⟶ S) (w : g = q ≫ f) :
    push (α ≫ (direct AddCommGrpCat.{u} d q).map t) f g w =
      push α f g w ≫ (direct AddCommGrpCat.{u} d g).map t := by
  unfold push
  rw [Functor.map_comp,Category.assoc,Category.assoc,← NatTrans.naturality]
  rfl

abbrev restricts (a : Adjoints AddCommGrpCat.{u} d) (q : Y ⟶ X) (F : AbSheaf X) :=
  IsIso (onSections (d := d) ((a q).unit.app F))

lemma restrictsComp (a : Adjoints AddCommGrpCat.{u} d) (w : r = p ≫ q) (F : AbSheaf X)
    (hp : restricts (d := d) a p ((inverseImage AddCommGrpCat.{u} q).obj F)) :
    restricts (d := d) a r F ↔ restricts (d := d) a q F := by
  have eq {G : AbSheaf Y} (β : F ⟶ (direct AddCommGrpCat.{u} d q).obj G) :
      onSections β = leg β (identityObject X) q (Category.comp_id _) := by
    have he : (overIdentity q).inv =
        graphOf (U := identityObject X) q (Category.comp_id _) := by
      apply (cancel_mono (overIdentity q).hom).mp
      rw [Iso.inv_hom_id]
      apply MorphismProperty.Over.Hom.ext
      exact (pullback.lift_snd ..).symm
    rw [onSections,leg,he]
  have eq' : (overIdentity r).inv =
        graphOf (U := identityObject X) (p ≫ q) ((Category.comp_id _).trans w.symm) := by
    apply (cancel_mono (overIdentity r).hom).mp
    rw [Iso.inv_hom_id]
    apply MorphismProperty.Over.Hom.ext
    exact (pullback.lift_snd ..).symm
  unfold restricts at *
  rw [← isIso_comp_right_iff _ (onSections (d := d) ((a p).unit.app
    ((inverseImage AddCommGrpCat.{u} q).obj F))),eq,legComp _ _ w,
    unitComp (d := d) a,legPost,isIso_comp_right_iff]
  rw [isIso_comp_right_iff,leg,← eq',isIso_comp_right_iff]

def Good (a : Adjoints AddCommGrpCat.{u} d) (s : Point S K) (f : X ⟶ S)
    (F : AbSheaf X) (q : Y ⟶ X) (l : Y ⟶ Spec (.of K)) (w : l ≫ s = q ≫ f) :=
  Computes s ((direct AddCommGrpCat.{u} d f).obj F) l w
    (push ((a q).unit.app F) f _ rfl)

lemma goodComp {s : Point S K} {f : X ⟶ S} {l : Y ⟶ Spec (.of K)}
    {w : l ≫ s = q ≫ f} (h : Good (d := d) a s f F q l w)
    (p : Z ⟶ Y) (r : Z ⟶ X) (hr : r = p ≫ q)
    (hp : restricts (d := d) a p ((inverseImage AddCommGrpCat.{u} q).obj F)) :
    Good (d := d) a s f F r (p ≫ l) (by rw [Category.assoc,w,hr,Category.assoc]) := by
  subst r
  unfold Good at *
  have v := computesComp h ((a p).unit.app ((inverseImage AddCommGrpCat.{u} q).obj F)) hp
  have z := push_comp (d := d) ((a q).unit.app F) ((a p).unit.app ((inverseImage AddCommGrpCat.{u} q).obj F)) rfl f (q ≫ f) (p ≫ q ≫ f) rfl rfl
  erw [unitComp (d := d) a (show p ≫ q = p ≫ q from rfl) F,postPush] at z
  rw [← z] at v
  have h' := (computesPost ((inverseComp (c := d) a p q _ rfl).app F)).mp v
  suffices ∀ (k : Z ⟶ S) (hk : k = (p ≫ q) ≫ f) (hw : (p ≫ l) ≫ s = k),
      Computes s ((direct AddCommGrpCat.{u} d f).obj F) (p ≫ l) hw
        (push (d := d) ((a (p ≫ q)).unit.app F) f k hk) by
    exact this _ rfl _
  intro k hk hw
  rw [Category.assoc] at hk
  subst k
  exact h'

open GrothendieckTopology.Point

lemma transferComputes (g : T ⟶ S) (t : Point T K) (M : AbSheaf S) (N : AbSheaf T)
    (B : (inverseImage AddCommGrpCat.{u} g).obj M ⟶ N)
    (j : X ⟶ T) (l : X ⟶ Spec (.of K)) (w : l ≫ t = j)
    (b : N ⟶ (direct AddCommGrpCat.{u} d j).obj F)
    (hb : Computes t N l w b)
    (hc : Computes (t ≫ g) M l (show l ≫ t ≫ g = j ≫ g by rw [← Category.assoc,w])
      ((a g).unit.app M ≫ (direct AddCommGrpCat.{u} d g).map B ≫ push b g _ rfl)) :
    IsIso ((stalkAb t).map B) := by
  obtain ⟨e,he⟩ := hb
  obtain ⟨i,hi⟩ := hc
  let u := ETA03.unitFiber AddCommGrpCat.{u} (c := d) a g t M
  have : IsIso u := ETA03.unitLaw AddCommGrpCat.{u} d a g t M
  rw [← isIso_comp_left_iff u,← isIso_comp_right_iff _ e.hom]
  suffices u ≫ (stalkAb t).map B ≫ e.hom = i.hom by rw [Category.assoc,this]; infer_instance
  apply (Scheme.pointSmallEtale (t ≫ g)).presheafFiber_hom_ext
  intro U x
  let y := ETA03.liftedGerm g (t ≫ g) ⟨t,rfl⟩ U x
  have hu : (Scheme.pointSmallEtale (t ≫ g)).toPresheafFiber U x M.obj ≫ u =
      ((a g).unit.app M).hom.app (op U) ≫
        (Scheme.pointSmallEtale t).toPresheafFiber _ y ((inverseImage AddCommGrpCat.{u} g).obj M).obj := by
    unfold u ETA03.unitFiber ETA03.projection
    erw [toPresheafFiber_naturality_assoc]
    simp only [toPresheafFiber_presheafFiberDesc]
    rfl
  erw [← Category.assoc,hu,hi,Category.assoc]
  erw [toPresheafFiber_naturality_assoc,he]
  have hy : l ≫ y.left = pullback.lift (l ≫ x.left) j
      (show (l ≫ x.left) ≫ U.hom = j ≫ g by
        rw [Category.assoc,show x.left ≫ U.hom = t ≫ g from Over.w x,← Category.assoc,w]) := by
    apply pullback.hom_ext <;> simp [y,ETA03.liftedGerm,w]
  let z := l ≫ x.left
  have hz : z ≫ U.hom = j ≫ g := by
    unfold z; rw [Category.assoc,show x.left ≫ U.hom = t ≫ g from Over.w x,← Category.assoc,w]
  change _ = (_ ≫ (_ ≫ (push b g _ rfl).hom.app (op U))) ≫ _
  rw [Category.assoc,Category.assoc]
  congr 2
  refine Eq.trans ?_ (legPush b g (j ≫ g) rfl U z hz).symm
  congr 1

lemma pushTwice (b : F ⟶ (direct AddCommGrpCat.{u} d q).obj G)
    (f : X ⟶ T) (g : T ⟶ S) (m : X ⟶ S) (w : m = f ≫ g) (k : Y ⟶ S) (v : k = q ≫ m) :
    (directComp AddCommGrpCat.{u} d f g m w).hom.app F ≫ push b m k v =
      push (push b f _ rfl) g k (by rw [v,w,Category.assoc]) := by
  unfold push
  rw [Functor.map_comp,Category.assoc,EtaImages.compApp AddCommGrpCat.{u} d q f g G
    _ _ _ rfl w v,← Category.assoc,← NatTrans.naturality]
  exact (Category.assoc ..).symm

lemma goodSquare (g : T ⟶ S) (t : Point T K) (f : X ⟶ S) (F : AbSheaf X)
    (q : Y ⟶ X) (j : Y ⟶ T) (w : q ≫ f = j ≫ g)
    (p : Z ⟶ Y) (l : Z ⟶ Spec (.of K)) (v : l ≫ t = p ≫ j)
    (hb : Good (d := d) a t j ((inverseImage AddCommGrpCat.{u} q).obj F) p l v)
    (hc : Good (d := d) a (t ≫ g) f F (p ≫ q) l
      (by rw [← Category.assoc,v,Category.assoc,← w,Category.assoc])) :
    IsIso ((stalkAb t).map ((Etale.baseChange (c := d) a w).app F)) := by
  let R := (direct AddCommGrpCat.{u} d f).obj F
  let G := (inverseImage AddCommGrpCat.{u} q).obj F
  let B := (Etale.baseChange (c := d) a w).app F
  let b := (a p).unit.app G
  let c := directComp AddCommGrpCat.{u} d j g _ w
  have m : (a g).unit.app R ≫ (direct AddCommGrpCat.{u} d g).map B ≫ c.hom.app G =
      push (d := d) ((a q).unit.app F) f _ rfl := by
    let e := directComp AddCommGrpCat.{u} d q f _ rfl
    have hm : (direct AddCommGrpCat.{u} d f).map ((a q).unit.app F) ≫ (e.hom ≫ c.inv).app G =
        (a g).unit.app R ≫ (direct AddCommGrpCat.{u} d g).map B :=
      unit_mateEquiv_symm (a q) (a g) (e.hom ≫ c.inv) F
    rw [← Category.assoc,← hm,NatTrans.comp_app,Category.assoc,Category.assoc,c.inv_hom_id_app,
      Category.comp_id]
    rfl
  apply transferComputes (d := d) a g t R _ B _ l v _ hb
  let k := (p ≫ j) ≫ g
  have hk : k = p ≫ q ≫ f := by rw [w,← Category.assoc]
  have he := pushTwice (d := d) b j g _ w k hk
  erw [← he,← Category.assoc ((direct AddCommGrpCat.{u} d g).map B),← Category.assoc ((a g).unit.app R),m]
  have z := push_comp (d := d) ((a q).unit.app F) ((a p).unit.app G) rfl f (q ≫ f) k rfl hk
  erw [unitComp (d := d) a (show p ≫ q = p ≫ q from rfl) F,postPush] at z
  erw [← z]
  apply (computesPost ((inverseComp (c := d) a p q _ rfl).app F)).mpr
  suffices ∀ (k' : Z ⟶ S) (hk' : k' = (p ≫ q) ≫ f) (hw : l ≫ t ≫ g = k'),
      Computes (t ≫ g) R l hw
        (push (d := d) ((a (p ≫ q)).unit.app F) f k' hk') by exact this _ _ _
  intro k' hk' hw
  subst k'
  exact hc

end GeoVolumeTwo.EtaProperLine
end

/- Use affine pointed neighbourhoods to identify the comparison on every germ. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Opposite IsLocalRing
open GeoVolumeTwo.Etale GeoVolumeTwo.Etale.Slice
open GeoVolumeTwo.EtaFiniteSite GeoVolumeTwo.Continuity
universe u
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] HasDerivedCategory.standard
namespace GeoVolumeTwo.EtaProperLine
open GrothendieckTopology.Point
variable {X Y Z W S T : Scheme.{u}} {d : continuousChange.{u}}
    {F : AbSheaf X} {G : AbSheaf Y} {J : AbSheaf Z}
    {q : Y ⟶ X} {p : Z ⟶ Y} {r : Z ⟶ X}
    {K : Type u} [Field K] [IsAlgClosed K]

lemma legNat (α : F ⟶ (direct AddCommGrpCat.{u} d q).obj G)
    {U V : X.Etale} (a : V ⟶ U) (z : Y ⟶ V.left) (h : z ≫ V.hom = q) :
    F.obj.map a.op ≫ leg α V z h =
      leg α U (z ≫ a.left) (by rw [Category.assoc,show a.left ≫ U.hom = V.hom from a.w,h]) := by
  let e := graphOf (U := V) z h
  let k := graphOf (U := U) (z ≫ a.left) (show (z ≫ a.left) ≫ U.hom = q by rw [Category.assoc,show a.left ≫ U.hom = V.hom from a.w,h])
  have hk : e ≫ (change q).map a = k := by
    apply MorphismProperty.Over.Hom.ext
    change e.left ≫ ((change q).map a).left = k.left
    apply pullback.hom_ext <;> simp [e,k,graphOf,change]
  unfold leg
  rw [← Category.assoc,α.hom.naturality]
  change (_ ≫ G.obj.map ((change q).map a).op) ≫ G.obj.map e.op = _ ≫ G.obj.map k.op
  rw [Category.assoc,← Functor.map_comp,← op_comp,hk]

lemma computesAffine {s : Point S K} {f : X ⟶ S} {M : AbSheaf S} {l : X ⟶ Spec (.of K)}
    {w : l ≫ s = f} {a : M ⟶ (direct AddCommGrpCat.{u} d f).obj F}
    (e : (stalkAb s).obj M ≅ Γ₀ F)
    (he : ∀ i : EtaStrict.N s,
      (Scheme.pointSmallEtale s).toPresheafFiber (ETA01.stage s i) i.val M.obj ≫ e.hom =
        leg a (ETA01.stage s i) (l ≫ EtaStrict.liftPoint s i)
          (by rw [Category.assoc,show EtaStrict.liftPoint s i ≫ (ETA01.stage s i).hom = s from Over.w i.val,w])) :
    Computes s M l w a := by
  refine ⟨e,fun U x => ?_⟩
  obtain ⟨i,⟨b⟩⟩ := EtaStrict.refineAffine s (Functor.elementsMk _ U x)
  let t : ETA01.stage s i ⟶ U := b.hom
  have hx : EtaStrict.liftPoint s i ≫ t.left = x.left := congrArg Over.Hom.left b.map_val
  have hg := (Scheme.pointSmallEtale s).toPresheafFiber_w t i.val M.obj
  change _ ≫ _ = (Scheme.pointSmallEtale s).toPresheafFiber U ((EtaStrict.fiber s).map t i.val) M.obj at hg
  erw [show (EtaStrict.fiber s).map t i.val = x from b.map_val] at hg
  rw [← hg,Category.assoc,he,legNat]
  congr 1
  rw [Category.assoc,hx]

lemma strictLeg (a : Adjoints AddCommGrpCat.{u} d) (s : Point S K) (f : X ⟶ S)
    {A : CommRingCat.{u}} (g : Spec A ⟶ S)
    (π : (Functor.const (EtaStrict.N s)).obj (Spec A) ⟶ EtaStrict.diagram s)
    (w : ∀ i, π.app i ≫ EtaStrict.base s i = g) (F : AbSheaf X)
    (hn : ETA03.Normalized s f g π w (c := d) a F)
    (b : Point (Spec A) K) (hb : ∀ i, b ≫ π.app i = EtaStrict.liftPoint s i)
    (k : Z ⟶ pullback g f) (l : Z ⟶ Spec (.of K))
    (hk : k ≫ pullback.fst g f = l ≫ b)
    (hw : l ≫ s = (k ≫ pullback.snd g f) ≫ f)
    (ht : restricts (d := d) a k ((inverseImage AddCommGrpCat.{u} (pullback.snd g f)).obj F)) :
    Good (d := d) a s f F (k ≫ pullback.snd g f) l hw := by
  let r := pullback.snd g f
  let G := (inverseImage AddCommGrpCat.{u} r).obj F
  let β := (a k).unit.app G
  let t := (k ≫ r) ≫ f
  have htk : t = k ≫ r ≫ f := Category.assoc ..
  have he := push_comp (d := d) ((a r).unit.app F) β rfl f (r ≫ f) t rfl htk
  erw [unitComp (d := d) a (show k ≫ r = k ≫ r from rfl) F,postPush] at he
  unfold Good
  apply (computesPost ((inverseComp (c := d) a k r _ rfl).app F)).mp
  erw [he]
  obtain ⟨e,he'⟩ := hn
  unfold restricts at ht
  have : IsIso (onSections (d := d) β) := ht
  let v := asIso (onSections (d := d) β)
  refine computesAffine (e ≪≫ v) ?_
  intro i
  let U := ETA01.stage s i
  let z := pullback.fst g f ≫ π.app i
  have hz : z ≫ U.hom = r ≫ f := by
    unfold z
    rw [Category.assoc,show π.app i ≫ U.hom = g from w i]
    exact pullback.condition
  have eq : ETA03.comparisonAt s f g π w (c := d) a F i =
      leg (push (d := d) ((a r).unit.app F) f _ rfl) U z hz := by
    rw [legPush]
    rfl
  erw [Iso.trans_hom, show v.hom = onSections (d := d) β from rfl, ← Category.assoc, he' i, eq, legComp _ _ htk]
  congr 1
  unfold z
  rw [← Category.assoc,hk,Category.assoc,hb]

end GeoVolumeTwo.EtaProperLine
end

/- Restriction from a strict local line to its geometric fibre factors through the closed fibre. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Opposite IsLocalRing
open GeoVolumeTwo.Etale GeoVolumeTwo.Etale.Derived GeoVolumeTwo.Etale.Slice
open GeoVolumeTwo.Continuity GeoVolumeTwo.Etale.Coefficients
universe u
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] HasDerivedCategory.standard
namespace GeoVolumeTwo.EtaProperLine
open EtaBundleMatrix
variable {X Y S T : Scheme.{u}} {d : continuousChange.{u}}
    (sec : Specs.GeoVolumeTwo.ETAA07.sections.{u})
    (field : Specs.GeoVolumeTwo.ETAA02.restriction.{u})
    (ge : GlobalGE.{u})

lemma restrictsIso (s : System AddCommGrpCat.{u} d) (p : Y ⟶ X) [IsIso p] (F : AbSheaf X) :
    restricts (d := d) s.adj p F := by
  have : (direct AddCommGrpCat.{u} d p).IsEquivalence :=
    EtaInseparable.directEquivalence d p (inv p)
      (by rw [IsIso.inv_hom_id]; exact EtaImages.changeId _)
      (by rw [IsIso.hom_inv_id]; exact EtaImages.changeId _)
  have : IsIso ((s.adj p).unit.app F) := by infer_instance
  unfold restricts onSections
  infer_instance

include field ge in
lemma restrictsField (s : System AddCommGrpCat.{u} d)
    {k K : Type u} [Field k] [Field K] [IsSepClosed k] [IsSepClosed K]
    (p : X ⟶ Spec (.of k)) [IsProper p] (hp : HasLineCharts p) (e : k →+* K)
    (F : AbSheaf X) (ht : torsionAb F) :
    restricts (d := d) s.adj (pullback.fst p (Spec.map (CommRingCat.ofHom e))) F := by
  let := e.toAlgebra
  let r := pullback.fst p (QC.specMap (k := k) K)
  have hd : HasDimensionAtMostOne X := (fieldDim hp).le
  have hr := EtaSlice.globalComp AddCommGrpCat.{u} d s r
  have h := sectionsOfZero ge s r F hr (field p hd K F ht 0 s hr)
  unfold restricts onSections
  rw [isIso_comp_right_iff]
  exact h

variable (tors : ∀ {B C : Scheme.{u}} (i : B ⟶ C) (F : AbSheaf C), torsionAb F →
    torsionAb (res i F))

include sec field ge tors in
lemma restrictsGeometric (s : System AddCommGrpCat.{u} d)
    (A : Type u) [CommRing A] [HenselianLocalRing A] [IsSepClosed (ResidueField A)]
    {K : Type u} [Field K] [IsSepClosed K] (e : ResidueField A →+* K)
    (F : AbSheaf (line (.of A)).left) (ht : torsionAb F)
    (u : Y ⟶ (line (.of A)).left) (l : Y ⟶ Spec (.of K))
    (hu : IsPullback u l (line (.of A)).hom (EtaStrict.sp (e.comp (residue A)))) :
    restricts (d := d) s.adj u F := by
  let Z := line (.of A)
  let r := EtaHenselStages.closed A
  let i := pullback.fst Z.hom r
  let q := pullback.snd Z.hom r
  let h := IsPullback.of_hasPullback Z.hom r
  have : IsProper Z.hom := SchemeFoundations.ProperProjectiveSpace.isProper _ _
  have : IsProper q := inferInstanceAs (IsProper (pullback.snd Z.hom r))
  have h1 : restricts (d := d) s.adj i F := sec A F ht d s.adj
  have h2 := restrictsField field ge s q (chartsPullback h (lineCharts _)) e (res i F)
    (tors i F ht)
  let j := pullback.fst q (EtaStrict.sp e)
  have h3 := (restrictsComp (d := d) s.adj (show j ≫ i = j ≫ i from rfl) F h2).mpr h1
  have v := (IsPullback.of_hasPullback q (EtaStrict.sp e)).paste_horiz h
  rw [EtaStrict.sp_comp] at hu
  let b := hu.isoIsPullback _ _ v
  exact (restrictsComp (d := d) s.adj (hu.isoIsPullback_hom_fst _ _ v).symm F
    (restrictsIso s b.hom _)).mpr h3

end GeoVolumeTwo.EtaProperLine
end

/- Identify the ordinary base-change mate on stalks, then apply the derived and torsion reductions. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Opposite IsLocalRing
open GeoVolumeTwo.Etale GeoVolumeTwo.Etale.Derived GeoVolumeTwo.Etale.Slice
open GeoVolumeTwo.Continuity GeoVolumeTwo.Etale.Coefficients
universe u
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] HasDerivedCategory.standard
namespace GeoVolumeTwo.EtaProperLine

variable {X Y S T : Scheme.{u}} {d : continuousChange.{u}}
    (sec : Specs.GeoVolumeTwo.ETAA07.sections.{u})
    (field : Specs.GeoVolumeTwo.ETAA02.restriction.{u})
    (ge : GlobalGE.{u})
    (tors : ∀ {B C : Scheme.{u}} (i : B ⟶ C) (F : AbSheaf C), torsionAb F →
      torsionAb (res i F))

include sec field ge tors
lemma pointComparison (s : System AddCommGrpCat.{u} d)
    {f : X ⟶ S} [IsProper f] (hf : HasLineCharts f)
    {K : Type u} [Field K] [IsAlgClosed K] (t : Point S K) (F : AbSheaf X) (ht : torsionAb F)
    {p : Y ⟶ X} {l : Y ⟶ Spec (.of K)} (h : IsPullback p l f t) :
    Good (d := d) s.adj t f F p l h.w.symm := by
  obtain ⟨P,hP⟩ := ETAA08.groups d
  have cont : ETA01.Continuous P := fun D _ _ _ c hc B G u hu n => ((hP D c hc B).2 G u hu n).1
  have form := ETA01.local_formula s P cont t f 0
  obtain ⟨A,hA,r,hr,e,π,⟨hπ⟩,w,hb,_,_,_,ha⟩ := EtaStrict.strict t
  rw [ite_eq_left rfl] at ha
  have := ha.2.1
  let g := Spec.map (CommRingCat.ofHom r) ≫ S.fromSpecStalk (t (closedPoint K))
  let b := EtaStrict.sp (e.comp (residue A))
  have eq : b ≫ g = t := by
    have := (EtaStrict.indexing t).2.1
    obtain ⟨i⟩ := IsCofiltered.nonempty (C := EtaStrict.N t)
    rw [show g = π.app i ≫ EtaStrict.base t i from (w i).symm, ← Category.assoc]
    exact (congrArg (· ≫ EtaStrict.base t i) (hb i)).trans (Over.w i.val)
  have hn := ETA03.normalize t f g π w (c := d) s.adj F P form hπ
  obtain ⟨m,hm⟩ := hf g
  have hh : IsPullback p l f (b ≫ g) := by rw [eq]; exact h
  let u := hm.lift p (l ≫ b) (by rw [Category.assoc,eq,h.w])
  have hu : IsPullback u l (projectiveSpace (Spec A) 1).hom b := hh.of_right' hm
  let j := hm.flip.isoPullback
  let k := u ≫ j.hom
  let v := pullback.snd g f
  have hk : k ≫ pullback.fst g f = l ≫ b := by
    unfold k j
    rw [Category.assoc,hm.flip.isoPullback_hom_fst]
    exact hu.w
  have hv : k ≫ v = p := by
    unfold k j v
    rw [Category.assoc,hm.flip.isoPullback_hom_snd]
    exact hm.lift_fst ..
  have hu' := restrictsGeometric sec field ge tors s A e (res j.hom (res v F))
    (tors j.hom _ (tors v F ht)) u l hu
  have hres := (restrictsComp (d := d) s.adj (show k = u ≫ j.hom from rfl)
    (res v F) hu').mpr (restrictsIso s j.hom _)
  have hg := strictLeg (d := d) s.adj t f g π w F hn b hb k l hk
    (by rw [show k ≫ pullback.snd g f = p from hv,h.w]) hres
  exact (show ∀ (z : Y ⟶ X) (hz : z = k ≫ v) (hw : l ≫ t = z ≫ f),
      Good (d := d) s.adj t f F z l hw from by
    intro z hz hw
    subst z
    exact hg) p hv.symm _

lemma ordinaryComparison (s : System AddCommGrpCat.{u} d)
    {f : X ⟶ S} [IsProper f] (hf : HasLineCharts f)
    {p : Y ⟶ X} {q : Y ⟶ T} {g : T ⟶ S} (h : IsPullback p q f g)
    (F : AbSheaf X) (ht : torsionAb F) :
    IsIso ((Etale.baseChange (c := d) s.adj h.w).app F) := by
  have : IsProper q := by rw [← h.isoPullback_hom_snd]; infer_instance
  apply ((ETA03.detectAb T).isIso_iff _).mpr
  intro y
  let t := ETA03.geom T y
  let v := IsPullback.of_hasPullback q t
  have hb := pointComparison sec field ge tors s (chartsPullback h hf) t (res p F) (tors p F ht) v
  have hc := pointComparison sec field ge tors s hf (t ≫ g) F ht (v.paste_horiz h)
  exact goodSquare (d := d) s.adj g t f F p q h.w _ _ v.w.symm hb hc

variable (one : Specs.GeoVolumeTwo.EtaLineDegreeOne.vanishing.{u})
    (two : Specs.GeoVolumeTwo.ETAA06.twoOpens.{u})
    (crit : Specs.GeoVolumeTwo.EtaPrimeCriterion.fibre.{u})

omit ge tors
include one two crit in
lemma reduceToSections (loc : Specs.GeoVolumeTwo.ETA01.localization.{u})
    (criterion : Specs.GeoVolumeTwo.EtaPrimeCriterion.criterion.{u})
    (s : System AddCommGrpCat.{u} d)
    {p : Y ⟶ (projectiveSpace S 1).left} {q : Y ⟶ T} {g : T ⟶ S}
    (h : IsPullback p q (projectiveSpace S 1).hom g)
    (ordinary : ∀ (ℓ : ℕ) [Fact ℓ.Prime]
      (I : ModSheaf (projectiveSpace S 1).left (cyclicCoefficients (projectiveSpace S 1).left ℓ))
      [Injective I], IsIso ((Etale.baseChange (c := d) s.adj h.w).app ((drop _ _).obj I))) :
    ∀ F : AbSheaf (projectiveSpace S 1).left, torsionAb F →
      IsIso ((s.bc h.w).app (Low.one F)) := by
  have : IsProper (projectiveSpace S 1).hom := SchemeFoundations.ProperProjectiveSpace.isProper _ _
  apply reduceToInjectives criterion d s h
  intro ℓ hℓ I hI
  have : Fact ℓ.Prime := ⟨hℓ⟩
  exact ⟨ordinary ℓ I, positiveAfterChange one two sec crit field loc s h (lineCharts _) ℓ I⟩

include ge tors one two in
theorem fromInputs : Specs.GeoVolumeTwo.EtaProperLine.comparison.{u} := by
  intro d s W T S p q g h
  have : IsProper (projectiveSpace S 1).hom := SchemeFoundations.ProperProjectiveSpace.isProper _ _
  apply reduceToSections sec field one two EtaPrimeCriterion.fibre ETA01.localization
    EtaPrimeCriterion.criterion s h
  intro ℓ hl I hI
  exact ordinaryComparison sec field ge tors s (lineCharts _) h _ (cyclicTorsion ℓ Fact.out I)

end GeoVolumeTwo.EtaProperLine
end

namespace GeoVolumeTwo.EtaProperLine
open CategoryTheory AlgebraicGeometry GeoVolumeTwo.Etale
universe u
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] HasDerivedCategory.standard

/-- Proper base change for the relative projective line, with arbitrary
torsion orders and arbitrary change of base. -/
theorem comparison : Specs.GeoVolumeTwo.EtaProperLine.comparison.{u} := by
  refine fromInputs ETAA07.sections ETAA02.restriction ?_ ?_
    EtaLineDegreeOne.vanishing ETAA06.twoOpens
  · intro X K n h
    exact EtaCurveLocalSystem.deriveGE (Etale.Derived.sections AddCommGrpCat.{u} X) K n
  · intro X Y i F h
    exact ETAA02.torsionPull i F h

end GeoVolumeTwo.EtaProperLine
