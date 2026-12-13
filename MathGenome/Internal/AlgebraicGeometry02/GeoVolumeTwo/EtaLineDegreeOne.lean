import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaLineDegreeOne
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaEmbed
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ETA03
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ETAA08
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ETAA09
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaFiniteTorsorKill
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaLiftedUnit
import Mathlib.CategoryTheory.Filtered.Connected
import Mathlib.CategoryTheory.Limits.Connected

open CategoryTheory Limits AlgebraicGeometry Opposite
open GeoVolumeTwo.Etale GeoVolumeTwo.Etale.Slice GeoVolumeTwo.FiniteSite GeoVolumeTwo.Continuity
universe u
noncomputable section
namespace GeoVolumeTwo.EtaLineDegreeOne
attribute [local instance] HasDerivedCategory.standard
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open EtaPresSections
section
variable {A : Type (u+1)} [Category.{u} A] [Abelian A]
  [∀ X : Scheme.{u}, HasSheafify X.smallEtaleTopology A]
  [∀ X : Scheme.{u}, EnoughInjectives (Sh X A)]
  {X : Scheme.{u}} [CompactSpace X] [QuasiSeparatedSpace X]
  {J : Type u} [SmallCategory J] [IsFiltered J]

abbrev evaluated (A : Type (u+1)) [Category.{u} A] [Abelian A]
    [∀ X : Scheme.{u}, HasSheafify X.smallEtaleTopology A]
    [∀ X : Scheme.{u}, EnoughInjectives (Sh X A)] (X : Scheme.{u}) (n : ℕ) :=
  classes A X n ⋙ atObject A (identityObject X)

/-- Continuity detects vanishing using all the cocone maps. -/
lemma zeroEvaluated (d : continuousChange.{u}) (cont : statement A)
    {F : J ⥤ Sh X A} {t : Cocone F} (ht : IsColimit t) (n : ℕ)
    (h : ∀ j, (evaluated A X n).map (t.ι.app j) = 0) :
    IsZero ((evaluated A X n).obj t.pt) := by
  obtain ⟨P, hP⟩ := cont d
  let S := constantSystem d F
  let l := constantLegs d t
  have ha : ∀ {i j : Jᵒᵖ} (a : i ⟶ j),
      IsAffineHom (((Functor.const Jᵒᵖ).obj X).map a) := fun _ => inferInstanceAs (IsAffineHom (𝟙 X))
  have hc : ∀ i : Jᵒᵖ, CompactSpace (((Functor.const Jᵒᵖ).obj X).obj i) :=
    fun _ => inferInstanceAs (CompactSpace X)
  have hq : ∀ i : Jᵒᵖ, QuasiSeparatedSpace (((Functor.const Jᵒᵖ).obj X).obj i) :=
    fun _ => inferInstanceAs (QuasiSeparatedSpace X)
  have := IsCofiltered.isConnected Jᵒᵖ
  have hu := ((hP _ _ (isLimitConstCone Jᵒᵖ X) S).2 t.pt l (constantColimit d t ht) n).1
  obtain ⟨g,_,uniq⟩ := hu.2.2.2 ((evaluated A X n).obj t.pt) (fun _ => 0)
    (by intros; exact comp_zero)
  rw [IsZero.iff_id_eq_zero]
  refine (uniq _ ?_).trans (uniq _ (fun _ => comp_zero)).symm
  intro j
  erw [Category.comp_id]
  let f := t.ι.app j.unop
  let U := identityObject X
  let e := (overIdentity (𝟙 X)).inv
  have w : 𝟙 _ ≫ l j = unitMap d (F.obj j.unop) ≫ (direct A d (𝟙 X)).map f := by
    rw [Category.id_comp, unit_nat]
    rfl
  have eq := NatTrans.congr_app (P.natural (unitMap d (F.obj j.unop)) (l j) (𝟙 _) f w n) (op U)
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app] at eq
  erw [(classes A X n).map_id, NatTrans.id_app, Category.id_comp] at eq
  change (P.map (l j) n).app (op U) ≫ ((classes A X n).obj t.pt).map e.op = 0
  erw [eq, Category.assoc, ← ((classes A X n).map f).naturality e.op]
  have hf : ((classes A X n).map f).app (op U) = 0 := h _
  rw [hf, comp_zero, comp_zero]
end

open GeoVolumeTwo.Presentation GeoVolumeTwo.Etale.Derived
variable {X Y : Scheme.{u}} {R : Type u} [CommRing R]
  {D : Type (u+1)} [Category.{u} D] [Abelian D]

/-- Injectivity lets us test vanishing on individual finite images even
when the given coefficient only embeds into a finite sum of them. -/
lemma zeroOnEmbedding (K : ModSheaf X R ⥤ D) [K.Additive]
    {I : ModSheaf X R} [Injective I] (c : continuousChange.{u})
    (h : ∀ (B : FiniteImage X R) (g : B.sheaf c ⟶ I), K.map g = 0)
    {F : ModSheaf X R} (e : Embeddable F c) (f : F ⟶ I) : K.map f = 0 := by
  obtain ⟨n,B,P,m,⟨hP⟩,hm⟩ := EtaEmbed.embeddingAsSum e
  let g := Injective.factorThru f m
  have hg : K.map g = 0 := by
    apply (isColimitOfPreserves K hP).hom_ext
    intro j
    rw [comp_zero]
    change K.map (P.ι.app j) ≫ K.map g = _
    rw [← K.map_comp]
    exact h (B j.as) _
  calc
    K.map f = K.map (m ≫ g) := by rw [show m ≫ g = f from Injective.comp_factorThru f m]
    _ = 0 := by rw [K.map_comp, hg, comp_zero]

lemma vanishingOfStages [CompactSpace Y] [QuasiSeparatedSpace Y]
    (p : Y ⟶ X) (c : continuousChange.{u}) (cont : statement (ModuleCat.{u} R))
    (n : ℕ) {I : ModSheaf X R} [Injective I]
    {J : Type u} [SmallCategory J] [IsFiltered J] {F : J ⥤ ModSheaf X R}
    {t : Cocone F} (ht : IsColimit t) (e : t.pt ≅ I)
    (stages : ∀ j, Embeddable (F.obj j) c)
    (h : ∀ (B : FiniteImage X R) (g : B.sheaf c ⟶ I),
      (pull R p ⋙ evaluated (ModuleCat.{u} R) Y n).map g = 0) :
    IsZero ((evaluated (ModuleCat.{u} R) Y n).obj ((pull R p).obj I)) := by
  have : (pull R p).IsLeftAdjoint := (EtaImages.adjoints (ModuleCat.{u} R) c p).isLeftAdjoint
  have : PreservesFiniteLimits (pull R p) := ((EtaImages.modules R).1.2.1 p).1
  have : (pull R p).Additive := EtaDerived.additiveLex _
  let t' := t.extend e.hom
  have ht' : IsColimit t' := IsColimit.ofIsoColimit ht (t.extendIso e)
  refine zeroEvaluated c cont (isColimitOfPreserves (pull R p) ht') n ?_
  intro j
  exact zeroOnEmbedding (pull R p ⋙ evaluated (ModuleCat.{u} R) Y n) c h
    (stages j) (t.ι.app j ≫ e.hom)

/-- Transport a filtered presentation across a scheme isomorphism, so
that the finite models are over the same line used for torsor lifting. -/
lemma stagesOfIso {W : Scheme.{u}} [CompactSpace W] [QuasiSeparatedSpace W]
    (e : X ≅ W) (c : continuousChange.{u}) (I : ModSheaf X R)
    (generation : Specs.GeoVolumeTwo.EtaPresent.generation.{u})
    (emb : ∀ G : ModSheaf W R, Presented G → Embeddable ((pull R e.hom).obj G) c) :
    ∃ (J : Type u) (_ : SmallCategory J) (_ : IsFiltered J)
      (F : J ⥤ ModSheaf X R) (t : Cocone F), Nonempty (IsColimit t) ∧
      Nonempty (t.pt ≅ I) ∧ ∀ j, Embeddable (F.obj j) c := by
  let a : Adjoints (ModuleCat.{u} R) c := EtaImages.adjoints (ModuleCat.{u} R) c
  let P := pull R e.hom
  have : P.IsLeftAdjoint := (a e.hom).isLeftAdjoint
  obtain ⟨J,cat,filt,D,t,hD,⟨ht⟩,⟨i⟩⟩ :=
    generation W R ((pull R e.inv).obj I)
  refine ⟨J,cat,filt,D ⋙ P,P.mapCocone t,⟨isColimitOfPreserves P ht⟩,?_,fun j => emb _ (hD j)⟩
  exact ⟨P.mapIso i ≪≫ (inverseComp (c := c) a e.hom e.inv (𝟙 X) e.hom_inv_id.symm).symm.app I ≪≫
    (EtaImages.inverseId (ModuleCat.{u} R) (c := c) a X).symm.app I⟩
open CategoryTheory.Functor

section
variable {W T : Scheme.{u}} (R : Type u) [CommRing R]
  (fin : Specs.GeoVolumeTwo.ETA03.finiteImages (ModuleCat.{u} R))
  (c : continuousChange.{u}) {p : W ⟶ X} {q : W ⟶ T} {f : X ⟶ Y} {g : T ⟶ Y}
  [IsFinite f]

abbrev resH (R : Type u) [CommRing R] {X Y : Scheme.{u}} (p : X ⟶ Y) (n : ℕ) :=
  pull R p ⋙ H (ModuleCat.{u} R) X n

-- Exact finite direct image and proper base change for finite maps.
include fin in
def finiteComparison (s : IsPullback p q f g) (n : ℕ) :
    direct (ModuleCat.{u} R) c f ⋙ resH R g n ≅ resH R p n := by
  let A := ModuleCat.{u} R
  let a : Adjoints A c := EtaImages.adjoints A c
  have : IsFinite q := MorphismProperty.of_isPullback (P := @IsFinite) s inferInstance
  have := (fin c f).2.2.2 a s
  have := (fin c q).1
  have := (fin c q).2.1
  have : PreservesFiniteLimits (pull R q) := ((EtaImages.modules R).1.2.1 q).1
  have := Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms (a q)
  let b : direct A c f ⋙ pull R g ≅ pull R p ⋙ direct A c q :=
    asIso (Etale.baseChange (c := c) a s.w)
  let z : direct A c q ⋙ H A T n ≅ H A W n :=
    (EtaSlice.higherPre (direct A c q) (sections A T) n).symm ≪≫
      EtaSlice.higherIso (sectionsIso A c q) n
  exact (Functor.associator (direct A c f) (pull R g) (H A T n)).symm ≪≫
    isoWhiskerRight b (H A T n) ≪≫
    Functor.associator (pull R p) (direct A c q) (H A T n) ≪≫ isoWhiskerLeft (pull R p) z
end

lemma zeroViaIso {C : Type (u+1)} [Category.{u+1} C] {K L : C ⥤ D} (e : K ≅ L)
    {M N : C} (f : M ⟶ N) (h : L.map f = 0) : K.map f = 0 := by
  apply (cancel_mono (e.hom.app N)).mp
  rw [e.hom.naturality, h, comp_zero, zero_comp]

lemma killPushforward {W T : Scheme.{u}}
    (fin : Specs.GeoVolumeTwo.ETA03.finiteImages (ModuleCat.{u} R))
    (c : continuousChange.{u}) {p : W ⟶ X} {q : W ⟶ T} {f : X ⟶ Y} {g : T ⟶ Y}
    [IsFinite f] (s : IsPullback p q f g) (n : ℕ)
    {M N : ModSheaf X R} (m : M ⟶ N) [Mono m] (hm : (resH R p n).map m = 0)
    {I : ModSheaf Y R} [Injective I] (k : (direct (ModuleCat.{u} R) c f).obj M ⟶ I) :
    (resH R g n).map k = 0 := by
  let P := direct (ModuleCat.{u} R) c f
  have : PreservesFiniteLimits P := (fin c f).1
  let b := Injective.factorThru k (P.map m)
  have z : (resH R g n).map (P.map m) = 0 :=
    zeroViaIso (finiteComparison R fin c s n) m hm
  calc
    (resH R g n).map k = (resH R g n).map (P.map m ≫ b) :=
      congrArg _ (Injective.comp_factorThru k (P.map m)).symm
    _ = 0 := by rw [Functor.map_comp, z, zero_comp]

/-- A different effacement is allowed for each cohomology class. -/
lemma mapZeroOfEfface {M I : ModSheaf X R} [Injective I]
    (K : ModSheaf X R ⥤ ModuleCat.{u} R)
    (h : ∀ x : K.obj M, ∃ (N : ModSheaf X R) (m : M ⟶ N), Mono m ∧ K.map m x = 0)
    (a : M ⟶ I) : K.map a = 0 := by
  ext x
  obtain ⟨N,m,hm,hx⟩ := h x
  have eq := congrArg (fun b => K.map b) (Injective.comp_factorThru a m)
  rw [← eq, K.map_comp, ModuleCat.comp_apply, hx, map_zero]
  rfl

def Effaces (R : Type u) [CommRing R] {X Y : Scheme.{u}} (p : X ⟶ Y) (M : ModSheaf Y R) :=
  ∀ x : (resH R p 1).obj M, ∃ (N : ModSheaf Y R) (m : M ⟶ N),
    Mono m ∧ (resH R p 1).map m x = 0

lemma killModel {S S₀ : Scheme.{u}} (π : Y ⟶ S) (i : S₀ ⟶ S)
    (fin : Specs.GeoVolumeTwo.ETA03.finiteImages (ModuleCat.{u} R))
    (c : continuousChange.{u}) (B : FiniteImage Y R)
    (kill : Effaces R (pullback.fst (B.f ≫ π) i) ((constantMod B.Y R).obj B.M))
    {I : ModSheaf Y R} [Injective I] (k : B.sheaf c ⟶ I) :
    (resH R (pullback.fst π i) 1).map k = 0 := by
  have := B.finite
  let m := Injective.ι ((constantMod B.Y R).obj B.M)
  have z := mapZeroOfEfface (resH R (pullback.fst (B.f ≫ π) i) 1) kill m
  exact killPushforward fin c ((IsPullback.of_hasPullback (B.f ≫ π) i).of_bot'
    (IsPullback.of_hasPullback π i)) 1 m z k

open IsLocalRing GeoVolumeTwo.EtaBundleMatrix GeoVolumeTwo.EtaFlatLift

/-- Classwise effacement on the closed fibre of a single finite model. -/
def ModelEffacement : Prop :=
  ∀ (A : Type u) [CommRing A] [HenselianLocalRing A] [IsSepClosed (ResidueField A)]
    (ℓ : ℕ) [Fact ℓ.Prime],
    let Z := line (CommRingCat.of A)
    let R := cyclicCoefficients Z.left ℓ
    ∀ (B : Over Z.left), IsFinite B.hom → LocallyOfFinitePresentation B.hom →
      ∀ M : ModuleCat.{u} R, Finite M →
        Effaces R (closedMap A B) ((constantMod B.left R).obj M)

/-- Trivialize the class on a torsor and lift the torsor to the finite model.
The resulting monomorphism kills the class after restriction. -/
lemma effaceModel : ModelEffacement.{u} := by
  intro A _ _ _ ℓ _ Z R B hf hp M hm x
  let p := closedMap A B
  let F := (constantMod B.left R).obj M
  let c : continuousChange.{u} := EtaImages.continuity.1
  let a : Adjoints (ModuleCat.{u} R) c := EtaImages.adjoints (ModuleCat.{u} R) c
  obtain ⟨T,b,ht,hx⟩ := EtaFiniteTorsorKill.effacement R c a _ M
    ((pull R p).obj F) ((EtaEmbed.pullConstant p R).app M) x
  have hl := ETAA09.liftTorsor A B hf hp (Multiplicative M) T b ht
  obtain ⟨N,m,hm',h,w⟩ := EtaLiftedUnit.liftedUnit R c a p F (Multiplicative M) T b ht hl
  refine ⟨N,m,hm',?_⟩
  change (H (ModuleCat.{u} R) _ 1).map ((pull R p).map m) x = 0
  rw [w, Functor.map_comp, ModuleCat.comp_apply]
  exact (congrArg (fun z => (H (ModuleCat.{u} R) _ 1).map h z) hx).trans (map_zero _)

/-- On the closed fibre of a projective line over a strictly henselian local
ring, the restriction of any injective prime-field sheaf has vanishing H¹. -/
theorem vanishing : Specs.GeoVolumeTwo.EtaLineDegreeOne.vanishing.{u} := by
  intro A _ _ _ ℓ _ Z i R I hI
  let c : continuousChange.{u} := EtaImages.continuity.1
  let W := (projectiveSpace (⊤_ Scheme.{u}) 1).left ⨯ Spec (CommRingCat.of A)
  have : CompactSpace W := (EtaPresent.projectiveLineBase (CommRingCat.of A)).1
  have : W.IsSeparated := (EtaPresent.projectiveLineBase (CommRingCat.of A)).2.1
  obtain ⟨ei⟩ := EtaPresent.projectiveLineComparison (Spec (CommRingCat.of A))
  let e : Z.left ≅ W := (Over.forget _).mapIso ei
  have : Finite R := by
    have : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
    exact inferInstanceAs (Finite (ULift.{u} (ZMod ℓ)))
  have emb (G : ModSheaf W R) (h : Presented G) : Embeddable ((pull R e.hom).obj G) c :=
    EtaEmbed.transport e.hom (Iso.refl _) c (EtaEmbed.embedding
      (prod.functor.obj (projectiveSpace (⊤_ Scheme.{u}) 1).left)
      (Or.inr rfl) (CommRingCat.of A) R G h c)
  obtain ⟨J,cat,filt,F,t,⟨ht⟩,⟨et⟩,st⟩ := stagesOfIso e c I EtaPresent.generation emb
  let r := Spec.map (CommRingCat.ofHom (residue A))
  let V := pullback Z.hom r
  have : IsProper Z.hom := SchemeFoundations.ProperProjectiveSpace.isProper _ _
  have : CompactSpace V := QuasiCompact.compactSpace_of_compactSpace (pullback.snd Z.hom r)
  have : QuasiSeparatedSpace V := quasiSeparatedSpace_of_quasiSeparated (pullback.snd Z.hom r)
  let a : H (ModuleCat.{u} R) V 1 ≅ evaluated (ModuleCat.{u} R) V 1 :=
    EtaSlice.higherPost (inclusion (ModuleCat.{u} R) V) (atObject _ (identityObject V)) 1
  refine IsZero.of_iso ?_ (a.app ((pull R i).obj I))
  refine vanishingOfStages i c (ETAA08.modules R)
    1 ht et st ?_
  intro B k
  exact zeroViaIso (isoWhiskerLeft (pull R i) a.symm) k
    (killModel Z.hom r (ETA03.modules R) c B
      (effaceModel A ℓ (Over.mk B.f) B.finite B.fp B.M B.small) k)

end GeoVolumeTwo.EtaLineDegreeOne
