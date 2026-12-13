import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ETAA03
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ETAA11
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ETAA13
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaTorsor
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaTorsorCoh
import Mathlib.RingTheory.Localization.AsSubring
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaPullComposition
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaSmoothField
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothDimensionStrata
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ETAA05
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaFiniteField
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaSlice

open AlgebraicGeometry CategoryTheory Limits Opposite
open GeoVolumeTwo GeoVolumeTwo.Etale GeoVolumeTwo.Etale.Derived GeoVolumeTwo.Etale.Slice
universe u
noncomputable section
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
namespace GeoVolumeTwo.EtaSmoothField

variable {X Y : Scheme.{u}}

/-- Vanishing can be checked one class and one point at a time. -/
lemma localZero (c : continuousChange.{u}) (f : X ⟶ Y) (q : ℕ) (F : AbSheaf X)
    (h : ∀ (U : Y.Etale) (a : ((relative AddCommGrpCat.{u} f q).obj F).obj (op U))
      (x : U.left), ∃ (V : Y.Etale) (g : V ⟶ U), x ∈ Set.range g.left ∧
        ((relative AddCommGrpCat.{u} f q).obj F).map g.op a = 0) :
    IsZero ((Rq (A := AddCommGrpCat.{u}) c f q).obj F) := by
  let P := (relative AddCommGrpCat.{u} f q).obj F
  let G := (presheafToSheaf Y.smallEtaleTopology AddCommGrpCat.{u}).obj P
  suffices IsZero G from this.of_iso ((EtaSlice.sheafIso AddCommGrpCat.{u} c f q).app F).symm
  rw [IsZero.iff_id_eq_zero]
  apply Sheaf.hom_ext
  change (𝟙 G.obj) = 0
  apply sheafify_hom_ext Y.smallEtaleTopology (P := P) _ _ G.property
  rw [Category.comp_id, comp_zero]
  let t := toSheafify Y.smallEtaleTopology P
  ext ⟨U⟩ a
  change t.app (op U) a = 0
  choose V g hg hz using h U a
  have hc := (Scheme.ofArrows_mem_smallEtaleTopology_iff g).mpr
    (Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ⟨x,hg x⟩)
  have hs : Presieve.IsSheaf Y.smallEtaleTopology (G.obj ⋙ forget AddCommGrpCat) :=
    (isSheaf_iff_isSheaf_of_type _ _).mp
      ((sheafCompose Y.smallEtaleTopology (forget AddCommGrpCat.{u})).obj G).property
  apply Presieve.isSeparatedFor_iff_generate.mpr (hs _ hc).isSeparatedFor |>.ext
  rintro _ _ ⟨x⟩
  change G.obj.map (g x).op (t.app _ a) = G.obj.map (g x).op 0
  rw [← ConcreteCategory.comp_apply, ← t.naturality, ConcreteCategory.comp_apply,
    show P.map (g x).op a = 0 from hz x, map_zero, map_zero]

lemma sectionOfPoint (K : Type u) [Field K] [IsAlgClosed K]
    (U : (Spec (.of K)).Etale) (x : U.left) :
    ∃ s : Spec (.of K) ⟶ U.left, s ≫ U.hom = 𝟙 _ := by
  obtain ⟨L, _, _, ⟨_,_⟩, j, _, _, hj⟩ :=
    @EtaFiniteField.atPoint K _ (Over.mk U.hom) (inferInstanceAs (Etale U.hom)) x
  let a : L →ₐ[K] K := IsAlgClosed.lift
  refine ⟨Spec.map (CommRingCat.ofHom a.toRingHom) ≫ j, ?_⟩
  change j ≫ U.hom = _ at hj
  rw [Category.assoc, hj, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have e : a.toRingHom.comp (algebraMap K L) = RingHom.id K :=
    RingHom.ext fun z => a.commutes z
  rw [e]
  exact Spec.map_id _

lemma liftSection {K : Type u} [Field K] [IsAlgClosed K]
    (σ : Spec (.of K) ⟶ X) (Z : X.Etale) [Surjective Z.hom] :
    ∃ t : Spec (.of K) ⟶ Z.left, t ≫ Z.hom = σ := by
  let W := (change σ).obj Z
  have h : Surjective W.hom := inferInstanceAs (Surjective (pullback.snd Z.hom σ))
  obtain ⟨x,_⟩ := h.surj (Classical.arbitrary (Spec (.of K)))
  obtain ⟨s,hs⟩ := sectionOfPoint K W x
  change s ≫ pullback.snd Z.hom σ = _ at hs
  refine ⟨s ≫ pullback.fst Z.hom σ, ?_⟩
  rw [Category.assoc, pullback.condition, ← Category.assoc, hs, Category.id_comp]

lemma genericLift {K : Type u} [Field K] [IsAlgClosed K]
    (f : X ⟶ Y) (i : Spec (.of K) ⟶ Y) (σ : Y ⟶ X) (hσ : σ ≫ f = 𝟙 _)
    (Z : (pullback f i).Etale) [Surjective Z.hom] :
    ∃ t : Spec (.of K) ⟶ Z.left,
      t ≫ Z.hom ≫ pullback.fst f i = i ≫ σ ∧
      t ≫ Z.hom ≫ pullback.snd f i = 𝟙 _ := by
  let b := pullback.lift (i ≫ σ) (𝟙 _) (by rw [Category.assoc,hσ,Category.comp_id,Category.id_comp] : (i ≫ σ) ≫ f = _ ≫ i)
  obtain ⟨t,ht⟩ := liftSection b Z
  exact ⟨t, by rw [← Category.assoc,ht]; exact pullback.lift_fst _ _ _,
    by rw [← Category.assoc,ht]; exact pullback.lift_snd _ _ _⟩

open EtaTorsor
lemma killGeneric (ext : Specs.GeoVolumeTwo.ETAA13.extension.{u})
    (A : Type u) [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [IsAlgClosed (FractionRing A)] [IsAffine X] (f : X ⟶ Spec (.of A))
    [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]
    (σ : Spec (.of A) ⟶ X) (hσ : σ ≫ f = 𝟙 _) (d : ℕ) (hd : IsUnit (d : A))
    (x : X) :
    let i := Spec.map (CommRingCat.ofHom (algebraMap A (FractionRing A)))
    let j := pullback.fst f i
    ∀ (Y : (pullback f i).Etale)
      (r : ULift.{u} (Multiplicative (ZMod d)) → (Y ⟶ Y)), SchemeTorsor Y r →
      ∃ W : X.Etale, x ∈ Set.range W.hom ∧ Nonempty ((change j).obj W ⟶ Y) := by
  intro i j Y r h
  have := h.2.1
  obtain ⟨t, ht, ht'⟩ := genericLift f i σ hσ Y
  obtain ⟨U,hU,k,hk,Z,s,hZ,a,ha,_⟩ :=
    ext A X f σ hσ d (by simpa using hd) Y r h t ht ht' (f x)
  let V := f ⁻¹ᵁ U
  let W := Scheme.Etale.mk (Z.hom ≫ V.ι)
  obtain ⟨z,hz⟩ := hZ.2.1.surj (⟨x,hU⟩ : V.toScheme)
  refine ⟨W,⟨z,?_⟩,?_⟩
  · change V.ι (Z.hom z) = x
    rw [hz]; rfl
  · let b := pullback.snd W.hom j
    let c := pullback.fst W.hom j
    have e : b ≫ k = c ≫ Z.hom := by
      apply (cancel_mono V.ι).mp
      rw [Category.assoc, hk, Category.assoc]
      exact (pullback.condition (f := W.hom) (g := j)).symm
    exact ⟨MorphismProperty.Over.homMk (ha.lift b c e) (ha.lift_fst _ _ _) trivial⟩

lemma monoZero (K : Type u) [Field K] [IsAlgClosed K]
    (U : (Spec (.of K)).Etale) [Mono U.hom] (q : ℕ) (hq : 0 < q)
    (F : AbSheaf (Spec (.of K)))
    (a : ((classes AddCommGrpCat.{u} _ q).obj F).obj (op U)) : a = 0 := by
  let P := (classes AddCommGrpCat.{u} _ q).obj F
  by_cases hu : Nonempty U.left
  · have hv := EtaSlice.vanishing _ q hq F U a
    obtain ⟨C, _, _, hc⟩ := (Scheme.mem_smallGrothendieckTopology _ _).mp hv
    obtain ⟨j,y,_⟩ := C.exists_eq hu.some
    obtain ⟨W,g,hg,y⟩ : ∃ (W : (Spec (.of K)).Etale) (g : W ⟶ U),
        P.map g.op a = P.map g.op 0 ∧ Nonempty W.left :=
      ⟨_,_,hc _ _ ⟨j⟩,⟨y⟩⟩
    obtain ⟨s, hs⟩ := sectionOfPoint K W y.some
    let b : U ⟶ W := MorphismProperty.Over.homMk (U.hom ≫ s)
      (by rw [Category.assoc, hs]; exact Category.comp_id _) trivial
    have e : b ≫ g = 𝟙 U := by
      apply MorphismProperty.Over.Hom.ext
      apply (cancel_mono U.hom).mp
      exact (b ≫ g).w.trans (MorphismProperty.Over.w (𝟙 U)).symm
    change P.map g.op a = P.map g.op 0 at hg
    have h := congrArg (fun z => P.map b.op z) hg
    have k : P.map g.op ≫ P.map b.op = 𝟙 _ :=
      (P.map_comp _ _).symm.trans ((congrArg P.map
        (show g.op ≫ b.op = 𝟙 _ from congrArg Quiver.Hom.op e)).trans (P.map_id _))
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, k] at h
    exact h
  · have := not_nonempty_iff.mp hu
    let D := inclusion AddCommGrpCat.{u} _ ⋙ atObject AddCommGrpCat.{u} U
    have e : 𝟙 D = 0 := by
      apply NatTrans.ext
      funext M
      let r : ∀ _ : Empty, U ⟶ U := fun _ => 𝟙 U
      have hr := (Scheme.ofArrows_mem_smallEtaleTopology_iff r).mpr
        (Set.eq_univ_of_forall fun x => isEmptyElim x)
      exact M.property.hom_ext_ofArrows r hr (fun i => isEmptyElim i)
    have z : IsZero ((higher D q).obj F) := by
      rw [IsZero.iff_id_eq_zero]
      have h := congrArg (fun m : D ⟶ D =>
        (DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{u} q).map
          (m.rightDerivedFunctorPlus.app (Low.one F))) e
      simpa using h
    have t := z.of_iso ((EtaSlice.higherPost (inclusion AddCommGrpCat.{u} _)
      (atObject AddCommGrpCat.{u} U) q).app F).symm
    exact (AddCommGrpCat.subsingleton_of_isZero t).elim a 0

lemma baseZero (A : Type u) [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [IsAlgClosed (FractionRing A)] (K : Type u) [Field K] [IsAlgClosed K]
    (i : Spec (.of K) ⟶ Spec (.of A)) (c : continuousChange.{u})
    (q : ℕ) (hq : 0 < q) (F : AbSheaf (Spec (.of K))) :
    IsZero ((Rq (A := AddCommGrpCat.{u}) c i q).obj F) := by
  apply localZero
  intro U a x
  obtain ⟨j, y, hy⟩ := U.left.affineCover.exists_eq x
  let p := U.left.affineCover.f j
  let T : SchemeOverRing A := Over.mk (p ≫ U.hom)
  have : IsAffine T.left := by change IsAffine (U.left.affineCover.X j); infer_instance
  have : Etale T.hom := by dsimp [T,p]; infer_instance
  obtain ⟨I, _, D, hD, _, ho⟩ := ETAA05.decomposition A (FractionRing A) T
  obtain ⟨l, hl⟩ := TopologicalSpace.Opens.mem_iSup.mp
    (show (y : T.left) ∈ ⨆ l, D l by rw [hD]; trivial)
  have := ho l
  let V := Scheme.Etale.mk ((D l).ι ≫ T.hom)
  let g : V ⟶ U := MorphismProperty.Over.homMk ((D l).ι ≫ p) (Category.assoc _ _ _) trivial
  refine ⟨V,g,⟨⟨y,hl⟩,hy⟩,?_⟩
  have : Mono ((change i).obj V).hom := by
    change Mono (pullback.snd ((D l).ι ≫ T.hom) i)
    infer_instance
  exact monoZero K ((change i).obj V) q hq F _


open Specs.GeoVolumeTwo.ETAA03
open SchemeFoundations.SmoothDimensionStrata
lemma curve {K : Type u} [Field K] [IsAlgClosed K] [IsAffine X]
    (p : X ⟶ Spec (.of K)) [SmoothOfRelativeDimension 1 p] : IsSmoothCurve p := by
  have := SmoothOfRelativeDimension.smooth 1 p
  refine ⟨⟨inferInstance, inferInstance, ?_⟩, inferInstance⟩
  intro C hC
  obtain ⟨x,hx⟩ := hC.1.1
  obtain ⟨U,e,_,_,h⟩ := (integralComponents p).2 C hC
  rw [← e]
  exact (h x hx).trans (by rw [rankOfRelativeDimension p 1 x]; simp)

def constantIso (c : continuousChange.{u}) (s : Derived.System AddCommGrpCat.{u} c)
    (f : X ⟶ Y) (d : ℕ) :
    (inverseImage AddCommGrpCat.{u} f).obj (coeff Y d) ≅ coeff X d := by
  let t := MorphismProperty.Over.mkIdTerminal (@Etale.{u}) Y
  have : PreservesFiniteLimits (change f) := inferInstanceAs
    (PreservesFiniteLimits (MorphismProperty.Over.pullback (@Etale.{u}) ⊤ f))
  exact (((constantSheafAdj Y.smallEtaleTopology AddCommGrpCat.{u} t).comp (s.adj f)).leftAdjointUniq
    (constantSheafAdj X.smallEtaleTopology AddCommGrpCat.{u}
      (IsTerminal.isTerminalObj (change f) _ t))).app (AddCommGrpCat.of (cyclicCoefficients Y d))

lemma highChart (hc : Specs.GeoVolumeTwo.ETAA03.affineCurve.{u})
    (sl : Specs.GeoVolumeTwo.EtaSlice.groups.{u}) (c : continuousChange.{u})
    (s : Derived.System AddCommGrpCat.{u} c)
    {K : Type u} [Field K] [IsAlgClosed K]
    (p : X ⟶ Spec (.of K)) [SmoothOfRelativeDimension 1 p]
    (W : X.Etale) [IsAffine W.left] (d : ℕ) (hd : 0 < d) (hu : IsUnit (d : K))
    (q : ℕ) (hq : 1 < q) :
    IsZero (((classes AddCommGrpCat.{u} X q).obj (coeff X d)).obj (op W)) := by
  have : SmoothOfRelativeDimension 0 W.hom := (Etale.iff_smoothOfRelativeDimension_zero _).mp inferInstance
  have : SmoothOfRelativeDimension 1 (W.hom ≫ p) := smoothOfRelativeDimension_comp 0 1 _ _
  have h := (@hc K _ _ (Over.mk (W.hom ≫ p)) (inferInstanceAs (IsAffine W.left)) (curve (X := W.left) (W.hom ≫ p)) d hd hu).1 q hq
  obtain ⟨_,e,_⟩ := (sl c s).2.1 q
  exact h.of_iso ((e W).app (coeff X d) ≪≫
    (H AddCommGrpCat.{u} W.left q).mapIso (constantIso c s W.hom d))

lemma highZero (hc : Specs.GeoVolumeTwo.ETAA03.affineCurve.{u})
    {A : Type u} [CommRing A] {K : Type u} [Field K] [IsAlgClosed K]
    (i : Spec (.of K) ⟶ Spec (.of A)) (c : continuousChange.{u}) [IsAffine Y]
    (f : Y ⟶ Spec (.of A)) [SmoothOfRelativeDimension 1 f]
    (d : ℕ) (hd : 0 < d) (hu : IsUnit (d : K)) (q : ℕ) (hq : 1 < q) :
    IsZero ((Rq (A := AddCommGrpCat.{u}) c (pullback.fst f i) q).obj (coeff _ d)) := by
  obtain ⟨s⟩ := (EtaDerived.systems.2.2.2 c).1
  apply localZero
  intro U a x
  obtain ⟨j, y, hy⟩ := U.left.affineCover.exists_eq x
  let p := U.left.affineCover.f j
  let V := Scheme.Etale.mk (p ≫ U.hom)
  let g : V ⟶ U := MorphismProperty.Over.homMk p rfl trivial
  refine ⟨V,g,⟨y,hy⟩,?_⟩
  let W := (change (pullback.fst f i)).obj V
  have : IsAffine V.left := by change IsAffine (U.left.affineCover.X j); infer_instance
  have : IsAffine W.left := by
    change IsAffine (pullback V.hom (pullback.fst f i))
    have : IsAffineHom (pullback.fst f i) := MorphismProperty.pullback_fst _ _ (inferInstance : IsAffineHom i)
    have : IsAffineHom (pullback.fst V.hom (pullback.fst f i)) := MorphismProperty.pullback_fst _ _ this
    exact isAffine_of_isAffineHom (Y := V.left) (pullback.fst V.hom (pullback.fst f i))
  have z := highChart hc EtaSlice.groups c s (pullback.snd f i) W d hd hu q hq
  exact (AddCommGrpCat.subsingleton_of_isZero z).elim _ _


section
variable {c : continuousChange.{u}} (s : Derived.System AddCommGrpCat.{u} c)
    (comp : Specs.GeoVolumeTwo.EtaPullComposition.composition.{u})
    (sec : ∀ {X Y Z : Scheme.{u}} (p : X ⟶ Y) (q : Y ⟶ Z) (a : X ⟶ Z)
      (w : a = p ≫ q) (D : AbSheaf X),
      (sectionsIso AddCommGrpCat.{u} c a).inv.app D ≫
        (sections AddCommGrpCat.{u} Z).map ((directComp AddCommGrpCat.{u} c p q a w).inv.app D) =
      (sectionsIso AddCommGrpCat.{u} c p).inv.app D ≫
        (sectionsIso AddCommGrpCat.{u} c q).inv.app ((direct AddCommGrpCat.{u} c p).obj D))
    (hc : ∀ {X Y : Scheme.{u}} (f : X ⟶ Y), IsIso (comparison (sectionsIso AddCommGrpCat.{u} c f)))
include comp sec

/-- If a class dies along q, it dies along every map factoring through q,
even with a further arbitrary coefficient morphism. -/
lemma killFactor {X Y Z : Scheme.{u}} (p : X ⟶ Y) (q : Y ⟶ Z)
    {M : AbSheaf Z} {N : AbSheaf X} (x : (H AddCommGrpCat.{u} Z 1).obj M)
    (h : pullCohomology s q (hc q) (𝟙 ((inverseImage AddCommGrpCat.{u} q).obj M)) 1 x = 0)
    (a : X ⟶ Z) (w : a = p ≫ q)
    (v : M ⟶ (direct AddCommGrpCat.{u} c a).obj N) :
    pullCohomology s a (hc a) (((s.adj a).homEquiv _ _).symm v) 1 x = 0 := by
  let e := (directComp AddCommGrpCat.{u} c p q a w).app N
  let u := ((s.adj q).homEquiv _ _).symm (v ≫ e.inv)
  let b : M ⟶ (direct AddCommGrpCat.{u} c q).obj ((inverseImage AddCommGrpCat.{u} q).obj M) := (s.adj q).unit.app M
  have hb : ((s.adj q).homEquiv _ _).symm b = 𝟙 _ := by
    apply ((s.adj q).homEquiv _ _).injective
    rw [Equiv.apply_symm_apply, Adjunction.homEquiv_unit, CategoryTheory.Functor.map_id]
    exact (Category.comp_id b).symm
  have he : b ≫ (direct AddCommGrpCat.{u} c q).map u ≫
      (directComp AddCommGrpCat.{u} c p q a w).hom.app N = v := by
    rw [← Category.assoc]
    change ((s.adj q).homEquiv _ _) u ≫ e.hom = _
    simp [u]
  have k := comp s p q a w (hc p) (hc q) (hc a) (sec p q a w) b u 1
  rw [hb, he] at k
  erw [← k, ConcreteCategory.comp_apply, h, map_zero]

lemma killSquare {X Y Z T : Scheme.{u}} (p : X ⟶ Y) (q : Y ⟶ Z)
    (f : T ⟶ Z) (g : X ⟶ T) (w : g ≫ f = p ≫ q)
    {M : AbSheaf Z} {N : AbSheaf T} {R : AbSheaf X}
    (x : (H AddCommGrpCat.{u} Z 1).obj M)
    (h : pullCohomology s q (hc q) (𝟙 ((inverseImage AddCommGrpCat.{u} q).obj M)) 1 x = 0)
    (v : M ⟶ (direct AddCommGrpCat.{u} c f).obj N)
    (u : (inverseImage AddCommGrpCat.{u} g).obj N ⟶ R) :
    pullCohomology s g (hc g) u 1
      (pullCohomology s f (hc f) (((s.adj f).homEquiv _ _).symm v) 1 x) = 0 := by
  have k := comp s g f _ rfl (hc g) (hc f) (hc _) (sec g f _ rfl) v
    ((s.adj g).homEquiv _ _ u) 1
  rw [Equiv.symm_apply_apply] at k
  rw [← ConcreteCategory.comp_apply,k]
  exact killFactor s comp sec hc p q x h _ w _

open Specs.GeoVolumeTwo.ETAA03

/-- One choice of a descended class works for all subsequent refinements. -/
lemma descendClass (ac : Specs.GeoVolumeTwo.ETAA03.affineCurve.{u})
    {L K : Type u} [Field L] [Field K] [IsAlgClosed L] [IsAlgClosed K] [Algebra L K]
    (U : SchemeOverRing L) [IsAffine U.left] [SmoothOfRelativeDimension 1 U.hom]
    (d : ℕ) (hd : 0 < d) (hu : IsUnit (d : L)) :
    let f := GeoVolumeTwo.projection U (Spec.map (CommRingCat.ofHom (algebraMap L K)))
    let T := ((GeoVolumeTwo.baseChange (Spec.map (CommRingCat.ofHom (algebraMap L K)))).obj U).left
    ∀ z : (H AddCommGrpCat.{u} T 1).obj (coeff T d),
    ∃ x : (H AddCommGrpCat.{u} U.left 1).obj (coeff U.left d),
    ∀ {X Y : Scheme.{u}} (p : X ⟶ Y) (q : Y ⟶ U.left) (g : X ⟶ T),
      g ≫ f = p ≫ q →
      pullCohomology s q (hc q) (𝟙 ((inverseImage AddCommGrpCat.{u} q).obj (coeff U.left d))) 1 x = 0 →
      ∀ {R : AbSheaf X} (u : (inverseImage AddCommGrpCat.{u} g).obj (coeff T d) ⟶ R),
        pullCohomology s g (hc g) u 1 z = 0 := by
  intro f T z
  obtain ⟨hf,hi⟩ := (ac U (curve (X := U.left) U.hom) d hd hu).2 K c s
  let t := pullCohomology s f hf (((s.adj f).homEquiv _ _).symm (constantMap c f d)) 1
  have : IsIso t := hi 1
  refine ⟨inv t z, ?_⟩
  intro X Y p q g w h R u
  have e : t (inv t z) = z := by rw [← ConcreteCategory.comp_apply, IsIso.inv_hom_id]; rfl
  exact e ▸ (show pullCohomology s g (hc g) u 1 (t (inv t z)) = 0 from
    killSquare s comp sec hc p q f g w _ h (constantMap c f d) u)

end
end GeoVolumeTwo.EtaSmoothField

open DerivedCategory.Plus
open GeoVolumeTwo.Etale.Torsors GeoVolumeTwo.EtaPullRestriction
open Specs.GeoVolumeTwo.ETAA03

namespace GeoVolumeTwo.EtaSmoothField
variable {X : Scheme.{u}}
open HomologicalComplex

lemma boundaryMapZero {A B : CochainComplex AddCommGrpCat.{u} ℤ}
    (r : A ⟶ B) (y : A.cycles 1) (t : B.X 0)
    (h : B.d 0 1 t = r.f 1 (A.iCycles 1 y)) :
    homologyMap r 1 (A.homologyπ 1 y) = 0 := by
  have e : cyclesMap r 1 y = B.toCycles 0 1 t := by
    apply (AddCommGrpCat.mono_iff_injective (B.iCycles 1)).mp inferInstance
    rw [← ConcreteCategory.comp_apply, cyclesMap_i, ← ConcreteCategory.comp_apply,
      toCycles_i, h]
    rfl
  rw [← ConcreteCategory.comp_apply, homologyπ_naturality, ConcreteCategory.comp_apply,
    e, ← ConcreteCategory.comp_apply, toCycles_comp_homologyπ]
  rfl

lemma restrictBoundary {M : AbSheaf X} (U : X.Etale) (I : InjectiveResolution M)
    (x : H1 M) (z : (C I).X 1) (hz : Torsors.Represents I z x)
    (t : Sec (I.cochainComplex.X 0) U)
    (ht : (I.cochainComplex.d 0 1).hom.app _ t =
      (I.cochainComplex.X 1).obj.map (toIdentity U).op z) :
    (homologyFunctor AddCommGrpCat.{u} (1 : ℤ)).map
      ((restrict U).rightDerivedFunctorPlus.app (Low.one M)) x = 0 := by
  obtain ⟨y,rfl,hy⟩ := hz
  let i : Low.stalkComplex M ⟶ K I := ObjectProperty.homMk I.ι'
  have hi : IsIso (Q.map i) := by
    apply Localization.inverts Q (CochainComplex.Plus.quasiIso _)
    rw [CochainComplex.Plus.quasiIso_iff]
    exact inferInstanceAs (QuasiIso I.ι')
  let D := homologyFunctor AddCommGrpCat.{u} (1 : ℤ)
  let E := inclusion AddCommGrpCat.{u} X ⋙ atObject AddCommGrpCat.{u} U
  let r := (restrict U).mapCochainComplexPlus.app (K I)
  have hzero := boundaryMapZero r.hom y t ht
  have nat := (restrict U).rightDerivedFunctorPlus.naturality (Q.map i)
  apply (AddCommGrpCat.mono_iff_injective (D.map ((derive E).map (Q.map i)))).mp inferInstance
  erw [map_zero, ← ConcreteCategory.comp_apply, ← D.map_comp, ← nat, D.map_comp,
    ConcreteCategory.comp_apply, hy]
  let e := (DerivedCategory.homologyFunctorFactors AddCommGrpCat.{u} 1).inv
  have he : e.app (C I) ≫ D.map (Q.map r) = homologyMap r.hom 1 ≫ e.app (E.mapCochainComplexPlus.obj (K I)).obj :=
    (e.naturality r.hom).symm
  erw [← ConcreteCategory.comp_apply, Category.assoc, ← D.map_comp,
    NatTrans.rightDerivedFunctorPlus_fac_app, D.map_comp, ← Category.assoc, he,
    Category.assoc, ConcreteCategory.comp_apply, hzero, map_zero]

end GeoVolumeTwo.EtaSmoothField

namespace GeoVolumeTwo.EtaSmoothField
variable {X : Scheme.{u}}
open EtaTorsor
abbrev Cyc (d : ℕ) := ULift.{u} (Multiplicative (ZMod d))

variable {d : ℕ}
def tag (U : X.Etale) (m : Cyc.{u} d) : Sec (coeff X d) U :=
  (toSheafify X.smallEtaleTopology (cyclicPre X d)).app (op U) ⟨m.down.toAdd⟩

def labels (D : Sheets X (Cyc.{u} d)) :
    (cyclicPre X d ⋙ forget AddCommGrpCat.{u}) ⟶ yoneda.obj D.G where
  app U := ↾fun a => D.label U.unop ⟨Multiplicative.ofAdd a.down⟩
  naturality := by
    intro U V f
    ext a
    change D.t.from V.unop ≫ _ = f.unop ≫ D.t.from U.unop ≫ _
    rw [← Category.assoc, D.t.hom_ext (f.unop ≫ _) (D.t.from V.unop)]
    rfl

variable [X.smallEtaleTopology.Subcanonical]

lemma labelIso (D : Sheets X (Cyc.{u} d))
    (i : (constantSet X).obj (Cyc.{u} d) ≅ (rep X).obj D.G)
    (hi : i.hom.hom = sheafifyMap X.smallEtaleTopology (labels D) ≫
      ((sheafificationAdjunction X.smallEtaleTopology (Type u)).counit.app ((rep X).obj D.G)).hom) :
    ∃ e : ((coeff X d).obj ⋙ forget AddCommGrpCat.{u}) ≅ yoneda.obj D.G,
      ∀ U m, e.hom.app (op U) (tag U m) = D.label U m := by
  let J := X.smallEtaleTopology
  let P := cyclicPre X d
  let F := forget AddCommGrpCat.{u}
  have : J.PreservesSheafification (forget AddCommGrpCat.{u}) := by
    constructor
    intro P Q f hf
    change J.W (Functor.whiskerRight f (forget AddCommGrpCat.{u}))
    obtain ⟨h₁,h₂⟩ := (J.W_iff_isLocallyBijective f).mp hf
    exact (J.W_iff_isLocallyBijective _).mpr ⟨inferInstance, inferInstance⟩
  let e : ((coeff X d).obj ⋙ F) ≅ yoneda.obj D.G :=
    (sheafifyComposeIso J F P).symm ≪≫ (sheafToPresheaf J (Type u)).mapIso i
  have h : Functor.whiskerRight (toSheafify J P) F ≫ e.hom = labels D := by
    change _ ≫ (sheafifyComposeIso J F P).inv ≫ i.hom.hom = _
    rw [← Category.assoc, sheafComposeIso_inv_fac, hi, ← Category.assoc,
      ← toSheafify_naturality, Category.assoc, sheafificationAdjunction_counit_app_val,
      toSheafify_sheafifyLift]
    exact Category.comp_id (labels D)
  refine ⟨e, fun U m => ?_⟩
  exact congrArg (fun a : (P ⋙ F ⟶ yoneda.obj D.G) => a.app (op U) (⟨m.down.toAdd⟩ : cyclicCoefficients X d)) h


def translation (P : Torsor (coeff X d)) (m : Cyc.{u} d) : P.carrier ⟶ P.carrier where
  hom := {
    app U := ↾fun x => P.act (tag U.unop m) x
    naturality := by
      intro U V a
      ext x
      change P.act (tag V.unop m) (res P a.unop x) = res P a.unop (P.act (tag U.unop m) x)
      unfold res
      erw [P.restrict a.unop]
      exact congrArg (fun z => P.act z (res P a.unop x))
        (ConcreteCategory.congr_hom ((toSheafify X.smallEtaleTopology
          (cyclicPre X d)).naturality a) (⟨m.down.toAdd⟩ : cyclicCoefficients X d)) }

omit [X.smallEtaleTopology.Subcanonical] in
lemma translationLaws (P : Torsor (coeff X d)) : RightLaws (translation P) := by
  constructor
  · ext U x
    change P.act (tag U.unop 1) x = x
    have h : tag U.unop (1 : Cyc.{u} d) = 0 :=
      map_zero ((toSheafify X.smallEtaleTopology (cyclicPre X d)).app U).hom
    rw [h,P.zero]
  · intro m n
    ext U x
    change P.act (tag U.unop (m*n)) x = P.act (tag U.unop n) (P.act (tag U.unop m) x)
    have h : tag U.unop (m*n) = tag U.unop m + tag U.unop n :=
      map_add ((toSheafify X.smallEtaleTopology (cyclicPre X d)).app U).hom
        (⟨m.down.toAdd⟩ : cyclicCoefficients X d) (⟨n.down.toAdd⟩ : cyclicCoefficients X d)
    rw [h,add_comm,P.add]

omit [X.smallEtaleTopology.Subcanonical] in
lemma sheafAction (D : Sheets X (Cyc.{u} d))
    (e : ((coeff X d).obj ⋙ forget AddCommGrpCat.{u}) ≅ yoneda.obj D.G)
    (he : ∀ U m, e.hom.app (op U) (tag U m) = D.label U m)
    (P : Torsor (coeff X d)) : SheafTorsor P.carrier (translation P) := by
  let E (U : X.Etale) : (U ⟶ D.G) ≃ Sec (coeff X d) U := (e.symm.app (op U)).toEquiv
  refine ⟨translationLaws P, ?_, D,
    fun U x => (E U).trans (Equiv.ofBijective _ (P.principal x)), ?_, ?_⟩
  · intro x
    let S : Sieve (topObj X) := ⟨fun W _ => Nonempty (Pts P W), fun h g => h.map (res P g)⟩
    have h : S ∈ X.smallEtaleTopology (topObj X) := P.localSections (topObj X)
    obtain ⟨C, _, _, hc⟩ := (Scheme.mem_smallGrothendieckTopology _ _).mp h
    obtain ⟨i,y,hy⟩ := C.exists_eq x
    obtain ⟨W,g,hw,y,hy⟩ : ∃ (W : X.Etale) (g : W ⟶ topObj X), S g ∧ ∃ y, g.left y = x := ⟨_,_,hc _ _ ⟨i⟩,y,hy⟩
    refine ⟨W,y,?_,hw⟩
    have e : g.left ≫ 𝟙 X = W.hom := g.w
    rw [← e]; exact hy
  · intro U x m
    have h : E U (D.label U m) = tag U m := (E U).eq_symm_apply.mp (he U m).symm
    exact congrArg (fun z => P.act z x) h
  · intro U V a x g
    change P.act (E V (a ≫ g)) _ = P.carrier.obj.map a.op (P.act (E U g) x)
    rw [P.restrict]
    exact congrArg (fun z => P.act z (res P a x)) (e.inv.naturality_apply a.op g)

end GeoVolumeTwo.EtaSmoothField

namespace GeoVolumeTwo.EtaSmoothField
variable {X : Scheme.{u}}
open EtaTorsor

lemma killOnTorsor (ch : Specs.GeoVolumeTwo.EtaTorsorCoh.classification.{u})
    (repTh : Specs.GeoVolumeTwo.EtaTorsor.classification.{u})
    (rst : Specs.GeoVolumeTwo.EtaPullRestriction.restriction.{u})
    [X.smallEtaleTopology.Subcanonical] {d : ℕ} [NeZero d]
    (D : Sheets X (Cyc.{u} d))
    (e : ((coeff X d).obj ⋙ forget AddCommGrpCat.{u}) ≅ yoneda.obj D.G)
    (he : ∀ U m, e.hom.app (op U) (tag U m) = D.label U m)
    {c : continuousChange.{u}} (s : Derived.System AddCommGrpCat.{u} c)
    (hc : ∀ {X Y : Scheme.{u}} (f : X ⟶ Y), IsIso (comparison (sectionsIso AddCommGrpCat.{u} c f)))
    (x : H1 (coeff X d)) :
    ∃ (Y : X.Etale) (r : Cyc.{u} d → (Y ⟶ Y)), SchemeTorsor Y r ∧
      pullCohomology s Y.hom (hc Y.hom)
        (𝟙 ((inverseImage AddCommGrpCat.{u} Y.hom).obj (coeff X d))) 1 x = 0 := by
  obtain ⟨cl, sur, _, _, _, _, cech⟩ := ch X
  obtain ⟨P, hx⟩ := sur (coeff X d) x
  obtain ⟨Y,r,hY,⟨a,_⟩⟩ := (repTh X (Cyc.{u} d) P.carrier (translation P)).mp
    (sheafAction D e he P)
  refine ⟨Y,r,hY,?_⟩
  let V : PUnit.{u+1} → Over (topObj X) := fun _ => Over.mk (toIdentity Y)
  have cov : Cech.Covers V := by
    apply (Scheme.ofArrows_mem_smallEtaleTopology_iff _).mpr
    exact Set.eq_univ_of_forall fun y => Set.mem_iUnion.mpr ⟨PUnit.unit,hY.2.1.surj y⟩
  let b : ∀ i, Pts P (V i).left := fun _ => a.hom.hom.app (op Y) (𝟙 Y)
  let I := InjectiveResolution.of (coeff X d)
  obtain ⟨t,z,_,ht,hz⟩ := (cech _ P V cov b x).mpr hx.symm I
  have h := restrictBoundary Y I x (-z) hz (-(t PUnit.unit)) (by
    erw [map_neg, map_neg]
    exact congrArg Neg.neg (ht PUnit.unit))
  obtain ⟨i,hi⟩ := rst c s Y (hc Y.hom) (coeff X d) _ (𝟙 _) 1
  erw [← hi, ConcreteCategory.comp_apply, h, map_zero]

end GeoVolumeTwo.EtaSmoothField

namespace GeoVolumeTwo.EtaSmoothField
variable {X : Scheme.{u}}
abbrev fieldMap (A K : Type u) [CommRing A] [IsDomain A] [Field K]
    [Algebra (FractionRing A) K] :=
  Spec.map (CommRingCat.ofHom (algebraMap (FractionRing A) K)) ≫
    Spec.map (CommRingCat.ofHom (algebraMap A (FractionRing A)))

variable (A K : Type u) [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [IsAlgClosed (FractionRing A)] [Field K] [Algebra (FractionRing A) K]

lemma shrinkBase (p : X ⟶ Spec (.of A)) [IsOpenImmersion p] (x : X) :
    ∃ (B : Type u) (_ : CommRing B) (_ : IsDomain B) (_ : IsIntegrallyClosed B)
      (_ : IsAlgClosed (FractionRing B)) (_ : Algebra (FractionRing B) K)
      (b : Spec (.of B) ⟶ X), IsOpenImmersion b ∧ x ∈ Set.range b ∧
      fieldMap B K ≫ b ≫ p = fieldMap A K := by
  obtain ⟨_,⟨_,⟨r,rfl⟩,rfl⟩,hr,hr'⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open
      (show p x ∈ Set.range p from ⟨x,rfl⟩) p.isOpenEmbedding.isOpen_range
  have hs : Submonoid.powers r ≤ nonZeroDivisors A :=
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero (by
      intro h; subst r; exact hr (Ideal.zero_mem _))))
  let B := Localization.subalgebra (FractionRing A) (Submonoid.powers r) hs
  have : IsIntegrallyClosed B := isIntegrallyClosed_of_isLocalization B _ hs
  let e := FractionRing.algEquiv B (FractionRing A)
  have : IsAlgClosed (FractionRing B) :=
    IsAlgClosed.of_ringEquiv (FractionRing A) _ e.symm.toRingEquiv
  let k := (algebraMap (FractionRing A) K).comp e.toRingEquiv.toRingHom
  letI := k.toAlgebra
  let g := Spec.map (CommRingCat.ofHom (algebraMap A B))
  have : IsOpenImmersion g := IsOpenImmersion.of_isLocalization (S := B) r
  have rg : Set.range g = (PrimeSpectrum.basicOpen r : Set (PrimeSpectrum A)) :=
    PrimeSpectrum.localization_away_comap_range B r
  let b := IsOpenImmersion.lift p g (by rw [rg]; exact hr')
  have hb : b ≫ p = g := IsOpenImmersion.lift_fac _ _ _
  have : IsOpenImmersion (b ≫ p) := by rw [hb]; infer_instance
  refine ⟨B, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    b, IsOpenImmersion.of_comp b p, ?_, ?_⟩
  · obtain ⟨y,hy⟩ := (show p x ∈ Set.range g by rw [rg]; exact hr)
    exact ⟨y,p.isOpenEmbedding.injective ((congrArg (fun f : Spec (.of B) ⟶ Spec (.of A) => f y) hb).trans hy)⟩
  · rw [hb]
    unfold fieldMap g
    rw [Category.assoc, ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    apply congrArg (fun f : A →+* K => Spec.map (CommRingCat.ofHom f))
    ext a
    exact congrArg (algebraMap (FractionRing A) K) (e.commutes (algebraMap A B a))

end GeoVolumeTwo.EtaSmoothField

namespace GeoVolumeTwo.EtaSmoothField
variable {X : Scheme.{u}}
variable (A K : Type u) [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [IsAlgClosed (FractionRing A)] [Field K] [Algebra (FractionRing A) K]

lemma pointedChart (charts : Specs.GeoVolumeTwo.ETAA11.charts.{u})
    (f : X ⟶ Spec (.of A)) [SmoothOfRelativeDimension 1 f] (x : X) :
    ∃ (B : Type u) (_ : CommRing B) (_ : IsDomain B) (_ : IsIntegrallyClosed B)
      (_ : IsAlgClosed (FractionRing B)) (_ : Algebra (FractionRing B) K)
      (b : Spec (.of B) ⟶ Spec (.of A)) (Y : Scheme.{u}) (_ : IsAffine Y)
      (g : Y ⟶ Spec (.of B)) (p : Y ⟶ X) (s : Spec (.of B) ⟶ Y),
      IsOpenImmersion b ∧ fieldMap B K ≫ b = fieldMap A K ∧
      SmoothOfRelativeDimension 1 g ∧ GeometricallyConnected g ∧
      Etale p ∧ p ≫ f = g ≫ b ∧ s ≫ g = 𝟙 _ ∧ x ∈ Set.range p := by
  have := SmoothOfRelativeDimension.smooth 1 f
  obtain ⟨U,V,hu,hv,p,q,r,s,hp,hr,w,hq,hs,hconn,y,hy⟩ := charts f x
  obtain ⟨I, _, D, hD, _, ho⟩ :=
    @ETAA05.decomposition A (FractionRing A) _ _ _ _ _ _ _ (Over.mk r) hv hr
  obtain ⟨l, hl⟩ := TopologicalSpace.Opens.mem_iSup.mp
    (show q y ∈ ⨆ l, D l by rw [hD]; trivial)
  have h : IsOpenImmersion ((D l).ι ≫ r) := ho l
  obtain ⟨B,_,_,_,_,_,a,ha,⟨z,hz⟩,e⟩ := shrinkBase A K ((D l).ι ≫ r) ⟨q y,hl⟩
  let t := a ≫ (D l).ι
  let b := t ≫ r
  have hb : IsOpenImmersion b := by
    unfold b t
    rw [Category.assoc]
    infer_instance
  have ht : IsOpenImmersion t := by unfold t; infer_instance
  let k := pullback.fst q t
  let g := pullback.snd q t
  have hk : IsOpenImmersion k := inferInstanceAs (IsOpenImmersion (pullback.fst q t))
  have sq : (k ≫ p) ≫ f = g ≫ b := by
    rw [Category.assoc,w,← Category.assoc]
    exact pullback.condition_assoc (f := q) (g := t) r
  have hd : SmoothOfRelativeDimension 0 (k ≫ p) :=
    (Etale.iff_smoothOfRelativeDimension_zero _).mp inferInstance
  have hg : SmoothOfRelativeDimension 1 g := by
    apply MorphismProperty.of_postcomp (@SmoothOfRelativeDimension 1)
      (W' := MorphismProperty.monomorphisms _) _ b (inferInstanceAs (Mono b))
    rw [← sq]
    exact smoothOfRelativeDimension_comp 0 1 _ _
  let σ := pullback.lift (t ≫ s) (𝟙 _) (by erw [Category.assoc,hs,Category.comp_id] :
    (t ≫ s) ≫ q = _ ≫ t)
  refine ⟨B,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,b,pullback q t,inferInstance,g,k ≫ p,σ,hb,?_,hg,
    inferInstanceAs (GeometricallyConnected (pullback.snd q t)),inferInstance,sq,
    pullback.lift_snd _ _ _,?_⟩
  · unfold b t
    rw [Category.assoc a]
    exact e
  · have hz' : t z = q y := by
      change (D l).ι (a z) = _
      rw [hz]; rfl
    obtain ⟨u,huy,_⟩ := Scheme.Pullback.exists_preimage_pullback (f := q) (g := t) y z hz'.symm
    exact ⟨u,(congrArg p huy).trans hy⟩

end GeoVolumeTwo.EtaSmoothField

namespace GeoVolumeTwo.EtaSmoothField
variable {X : Scheme.{u}}

lemma changeChart {S B L K V : Scheme.{u}}
    (i : K ⟶ S) (f : V ⟶ S) (b : B ⟶ S) [Mono b]
    (j : L ⟶ B) (k : K ⟶ L) (g : X ⟶ B) (p : X ⟶ V)
    (w : p ≫ f = g ≫ b) (v : (k ≫ j) ≫ b = i) :
    ∃ e : pullback (pullback.snd g j) k ≅ pullback p (pullback.fst f i),
      e.hom ≫ pullback.fst _ _ = pullback.fst _ _ ≫ pullback.fst g j := by
  have a := (IsPullback.of_hasPullback (pullback.snd g j) k).paste_horiz
    (IsPullback.of_hasPullback g j)
  let m := pullback.fst (pullback.snd g j) k ≫ pullback.fst g j
  let n := pullback.snd (pullback.snd g j) k
  have r : IsPullback m n (g ≫ b) ((k ≫ j) ≫ b) := by
    refine IsPullback.mk' (by rw [← Category.assoc, ← Category.assoc, a.w]) ?_ ?_
    · intro T u u' h l
      exact a.hom_ext h l
    · intro T u l h
      have e : u ≫ g = l ≫ k ≫ j := (cancel_mono b).mp (by simpa only [Category.assoc] using h)
      exact ⟨a.lift u l e,a.lift_fst _ _ _,a.lift_snd _ _ _⟩
  rw [← w,v] at r
  have z := r.of_bot' (IsPullback.of_hasPullback f i)
  exact ⟨z.isoPullback,z.isoPullback_hom_fst⟩

lemma liftedFactor {B L K V Z : Scheme.{u}}
    (h : Z ⟶ V) (j : L ⟶ B) (k : K ⟶ L)
    (U : V.Etale) (g : U.left ⟶ B)
    (e : pullback (pullback.snd g j) k ≅ ((change h).obj U).left)
    (he : e.hom ≫ pullback.fst U.hom h = pullback.fst _ _ ≫ pullback.fst g j)
    (W : U.left.Etale) {Y : (pullback g j).Etale}
    (liftY : (change (pullback.fst g j)).obj W ⟶ Y)
    (D : V.Etale) (v : D ⟶ U) (u : D.left ⟶ W.left) (hu : u ≫ W.hom = v.left) :
    ∃ a : ((change h).obj D).left ⟶ Y.left,
      (((change h).map v).left ≫ e.inv) ≫ pullback.fst _ _ = a ≫ Y.hom := by
  let m := ((change h).map v).left
  let t := m ≫ e.inv ≫ pullback.fst (pullback.snd g j) k
  have h₁ : m ≫ pullback.fst U.hom h = pullback.fst D.hom h ≫ v.left := by
    simp [m, change]
  have h₂ : (pullback.fst D.hom h ≫ u) ≫ W.hom = t ≫ pullback.fst g j := by
    unfold t
    erw [Category.assoc, hu, ← h₁, Category.assoc m, Category.assoc e.inv,
      ← he,e.inv_hom_id_assoc]
  let a := pullback.lift _ _ h₂
  refine ⟨a ≫ liftY.left,?_⟩
  erw [Category.assoc a,liftY.w]
  exact (Category.assoc _ _ _).trans (pullback.lift_snd _ _ _).symm
end GeoVolumeTwo.EtaSmoothField

namespace GeoVolumeTwo.EtaSmoothField
variable {X : Scheme.{u}}
variable {c : continuousChange.{u}} (s : Derived.System AddCommGrpCat.{u} c)

lemma pullPre {Y : Scheme.{u}} (f : X ⟶ Y)
    (hf : IsIso (comparison (sectionsIso AddCommGrpCat.{u} c f)))
    {L M : AbSheaf Y} {N : AbSheaf X}
    (i : L ⟶ M) (a : (inverseImage AddCommGrpCat.{u} f).obj M ⟶ N) :
    (H AddCommGrpCat.{u} Y 1).map i ≫ pullCohomology s f hf a 1 =
      pullCohomology s f hf ((inverseImage AddCommGrpCat.{u} f).map i ≫ a) 1 := by
  have := s.add f
  let D := homologyFunctor AddCommGrpCat.{u} (1 : ℤ)
  let G := RGamma AddCommGrpCat.{u} Y
  let j := (singleFunctor _ 0).map i
  have e : j ≫ (s.derivedAdj f).homEquiv _ _
      ((Low.pullOne s f M).hom ≫ (singleFunctor _ 0).map a) =
      (s.derivedAdj f).homEquiv _ _
      ((Low.pullOne s f L).hom ≫ (singleFunctor _ 0).map
        ((inverseImage AddCommGrpCat.{u} f).map i ≫ a)) := by
    rw [← Adjunction.homEquiv_naturality_left]
    apply congrArg
    erw [← Category.assoc, EtaLowEdge.oneNat (inverseImage AddCommGrpCat.{u} f) (s.law f).1 i,
      Category.assoc, CategoryTheory.Functor.map_comp]
    rfl
  unfold pullCohomology
  change D.map (G.map j) ≫ _ = _
  erw [← D.map_comp, ← Category.assoc, ← G.map_comp, e]
  rfl

lemma chartClass (hc : ∀ {X Y : Scheme.{u}} (f : X ⟶ Y), IsIso (comparison (sectionsIso AddCommGrpCat.{u} c f)))
    (d : ℕ) (U : X.Etale)
    (a : ((classes AddCommGrpCat.{u} X 1).obj (coeff X d)).obj (op U))
    {T : Scheme.{u}} (e : T ≅ U.left) :
    ∃ z : H1 (coeff T d), ∀ {W : X.Etale} (v : W ⟶ U),
    (∀ {N : AbSheaf W.left}
      (b : (inverseImage AddCommGrpCat.{u} (v.left ≫ e.inv)).obj (coeff T d) ⟶ N),
      pullCohomology s (v.left ≫ e.inv) (hc _) b 1 z = 0) →
      ((classes AddCommGrpCat.{u} X 1).obj (coeff X d)).map v.op a = 0 := by
  obtain ⟨h,ev,_,_,_,nat,_⟩ := (EtaSlice.groups c s).2.1 1
  let V := Scheme.Etale.mk (e.hom ≫ U.hom)
  let j : V ⟶ U := MorphismProperty.Over.homMk e.hom rfl trivial
  let F := coeff X d
  let P := (classes AddCommGrpCat.{u} X 1).obj F
  let i := constantIso c s V.hom d
  let y := (ev V).hom.app F (P.map j.op a)
  let H' := H AddCommGrpCat.{u} T 1
  refine ⟨H'.map i.hom y, ?_⟩
  intro W v hv
  let k : W ⟶ V := MorphismProperty.Over.homMk (v.left ≫ e.inv)
    (by change _ ≫ e.hom ≫ U.hom = _; erw [Category.assoc,e.inv_hom_id_assoc]; exact v.w) trivial
  have wk : k ≫ j = v := by
    apply MorphismProperty.Over.Hom.ext
    change (v.left ≫ e.inv) ≫ e.hom = v.left
    erw [Category.assoc,e.inv_hom_id,Category.comp_id]
  let b := (inverseComp (c := c) s.adj k.left V.hom W.hom k.w.symm).inv.app F
  have hz := hv ((inverseImage AddCommGrpCat.{u} k.left).map i.inv ≫ b)
  have n := pullPre s k.left (h k.left) i.inv b
  have hz' : pullCohomology s k.left (h k.left) b 1 y = 0 := by
    erw [← n, ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply (H'.map i.hom),
      ← H'.map_comp, i.hom_inv_id, H'.map_id] at hz
    exact hz
  apply (AddCommGrpCat.mono_iff_injective ((ev W).app F).hom).mp inferInstance
  have r := ConcreteCategory.congr_hom (nat k F) (P.map j.op a)
  simp only [ConcreteCategory.comp_apply] at r
  rw [map_zero, ← wk, op_comp, P.map_comp, ConcreteCategory.comp_apply]
  exact r.trans hz'
end GeoVolumeTwo.EtaSmoothField

namespace GeoVolumeTwo.EtaSmoothField
variable {X : Scheme.{u}}
section
variable {c : continuousChange.{u}} (s : Derived.System AddCommGrpCat.{u} c)
    (comp : Specs.GeoVolumeTwo.EtaPullComposition.composition.{u})
    (sec : ∀ {X Y Z : Scheme.{u}} (p : X ⟶ Y) (q : Y ⟶ Z) (a : X ⟶ Z)
      (w : a = p ≫ q) (D : AbSheaf X),
      (sectionsIso AddCommGrpCat.{u} c a).inv.app D ≫
        (sections AddCommGrpCat.{u} Z).map ((directComp AddCommGrpCat.{u} c p q a w).inv.app D) =
      (sectionsIso AddCommGrpCat.{u} c p).inv.app D ≫
        (sectionsIso AddCommGrpCat.{u} c q).inv.app ((direct AddCommGrpCat.{u} c p).obj D))
    (hc : ∀ {X Y : Scheme.{u}} (f : X ⟶ Y), IsIso (comparison (sectionsIso AddCommGrpCat.{u} c f)))
include comp sec
open EtaTorsor

variable (ac : Specs.GeoVolumeTwo.ETAA03.affineCurve.{u})
    (ext : Specs.GeoVolumeTwo.ETAA13.extension.{u})
    (kt : ∀ {X : Scheme.{u}} {d : ℕ} [NeZero d] (x : H1 (coeff X d)),
      ∃ (Y : X.Etale) (r : Cyc.{u} d → (Y ⟶ Y)), SchemeTorsor Y r ∧
        pullCohomology s Y.hom (hc Y.hom)
          (𝟙 ((inverseImage AddCommGrpCat.{u} Y.hom).obj (coeff X d))) 1 x = 0)
include ac ext kt

lemma killPointed {V Z : Scheme.{u}} (h : Z ⟶ V)
    (B K : Type u) [CommRing B] [IsDomain B] [IsIntegrallyClosed B]
    [IsAlgClosed (FractionRing B)] [Field K] [IsAlgClosed K] [Algebra (FractionRing B) K]
    (U : V.Etale) [IsAffine U.left] (g : U.left ⟶ Spec (.of B))
    [SmoothOfRelativeDimension 1 g] [GeometricallyConnected g]
    (σ : Spec (.of B) ⟶ U.left) (hσ : σ ≫ g = 𝟙 _)
    (d : ℕ) (hd : 0 < d) (hu : IsUnit (d : B)) (y : U.left) :
    let j := Spec.map (CommRingCat.ofHom (algebraMap B (FractionRing B)))
    let k := Spec.map (CommRingCat.ofHom (algebraMap (FractionRing B) K))
    ∀ (e : pullback (pullback.snd g j) k ≅ ((change h).obj U).left),
      e.hom ≫ pullback.fst U.hom h = pullback.fst _ _ ≫ pullback.fst g j →
      ∀ z : H1 (coeff (pullback (pullback.snd g j) k) d),
        ∃ (D : V.Etale) (v : D ⟶ U), y ∈ Set.range v.left ∧
        ∀ {N : AbSheaf ((change h).obj D).left}
          (b : (inverseImage AddCommGrpCat.{u} (((change h).map v).left ≫ e.inv)).obj
            (coeff (pullback (pullback.snd g j) k) d) ⟶ N),
          pullCohomology s _ (hc _) b 1 z = 0 := by
  intro j k e he z
  have : NeZero d := ⟨hd.ne'⟩
  have hu' : IsUnit (d : FractionRing B) := by simpa using hu.map (algebraMap B (FractionRing B))
  let T : SchemeOverRing (FractionRing B) := Over.mk (pullback.snd g j)
  have : IsAffine T.left := by
    change IsAffine (pullback g j)
    have : IsAffineHom g := isAffineHom_of_isAffine (X := U.left) g
    infer_instance
  have : SmoothOfRelativeDimension 1 T.hom :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (pullback.snd g j))
  obtain ⟨x,hx⟩ := descendClass s comp sec hc ac (K := K) T d hd hu' z
  obtain ⟨Y,r,hY,hzero⟩ := kt x
  obtain ⟨W,hw,⟨l⟩⟩ := killGeneric ext B (X := U.left) g σ hσ d hu y Y r hY
  let D := Scheme.Etale.mk (W.hom ≫ U.hom)
  let v : D ⟶ U := MorphismProperty.Over.homMk W.hom rfl trivial
  obtain ⟨p,hp⟩ := liftedFactor h j k U g e he W l D v (𝟙 _) (Category.id_comp _)
  exact ⟨D,v,hw,fun b => hx p Y.hom _ hp hzero b⟩
end
end GeoVolumeTwo.EtaSmoothField

namespace GeoVolumeTwo.EtaSmoothField
variable {X : Scheme.{u}}
section
variable {c : continuousChange.{u}} (s : Derived.System AddCommGrpCat.{u} c)
    (comp : Specs.GeoVolumeTwo.EtaPullComposition.composition.{u})
    (sec : ∀ {X Y Z : Scheme.{u}} (p : X ⟶ Y) (q : Y ⟶ Z) (a : X ⟶ Z)
      (w : a = p ≫ q) (D : AbSheaf X),
      (sectionsIso AddCommGrpCat.{u} c a).inv.app D ≫
        (sections AddCommGrpCat.{u} Z).map ((directComp AddCommGrpCat.{u} c p q a w).inv.app D) =
      (sectionsIso AddCommGrpCat.{u} c p).inv.app D ≫
        (sectionsIso AddCommGrpCat.{u} c q).inv.app ((direct AddCommGrpCat.{u} c p).obj D))
    (hc : ∀ {X Y : Scheme.{u}} (f : X ⟶ Y), IsIso (comparison (sectionsIso AddCommGrpCat.{u} c f)))
include comp sec
open EtaTorsor

variable (ac : Specs.GeoVolumeTwo.ETAA03.affineCurve.{u})
    (ext : Specs.GeoVolumeTwo.ETAA13.extension.{u})
    (kt : ∀ {X : Scheme.{u}} {d : ℕ} [NeZero d] (x : H1 (coeff X d)),
      ∃ (Y : X.Etale) (r : Cyc.{u} d → (Y ⟶ Y)), SchemeTorsor Y r ∧
        pullCohomology s Y.hom (hc Y.hom)
          (𝟙 ((inverseImage AddCommGrpCat.{u} Y.hom).obj (coeff X d))) 1 x = 0)
include ac ext kt

lemma lowZero (charts : Specs.GeoVolumeTwo.ETAA11.charts.{u})
    (A K : Type u) [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [IsAlgClosed (FractionRing A)] [Field K] [IsAlgClosed K] [Algebra (FractionRing A) K]
    (f : X ⟶ Spec (.of A)) [SmoothOfRelativeDimension 1 f]
    (d : ℕ) (hd : 0 < d) (hu : IsUnit (d : A)) :
    IsZero ((Rq (A := AddCommGrpCat.{u}) c (pullback.fst f (fieldMap A K)) 1).obj (coeff _ d)) := by
  let h := pullback.fst f (fieldMap A K)
  let F := coeff (pullback f (fieldMap A K)) d
  let P := (relative AddCommGrpCat.{u} h 1).obj F
  apply localZero
  intro R a x
  have : SmoothOfRelativeDimension 0 R.hom := (Etale.iff_smoothOfRelativeDimension_zero _).mp inferInstance
  have : SmoothOfRelativeDimension 1 (R.hom ≫ f) := smoothOfRelativeDimension_comp 0 1 _ _
  obtain ⟨B,_,_,_,_,_,b,Y,hy,g,p,σ,hb,he,hg,hc',hp,w,hσ,y,hxy⟩ :=
    pointedChart A K charts (X := R.left) (R.hom ≫ f) x
  let U := Scheme.Etale.mk (p ≫ R.hom)
  let l : U ⟶ R := MorphismProperty.Over.homMk p rfl trivial
  let j := Spec.map (CommRingCat.ofHom (algebraMap B (FractionRing B)))
  let k := Spec.map (CommRingCat.ofHom (algebraMap (FractionRing B) K))
  have w' : (p ≫ R.hom) ≫ f = g ≫ b := (Category.assoc _ _ _).trans w
  obtain ⟨e,he'⟩ := changeChart (fieldMap A K) f b j k g (p ≫ R.hom) w' he
  have u : IsUnit (d : B) := by simpa using hu.map (Spec.preimage b).hom
  obtain ⟨z,hz⟩ := chartClass s hc d ((change h).obj U) (P.map l.op a) e
  have : IsAffine U.left := hy
  obtain ⟨D,v,⟨t,ht⟩,hdie⟩ :=
    killPointed s comp sec hc ac ext kt h B K U g σ hσ d hd u y e he' z
  refine ⟨D,v ≫ l,⟨t,?_⟩,?_⟩
  · exact (congrArg p ht).trans hxy
  · change P.map (v ≫ l).op a = 0
    rw [op_comp, P.map_comp, ConcreteCategory.comp_apply]
    exact hz ((change h).map v) hdie

end
end GeoVolumeTwo.EtaSmoothField

namespace GeoVolumeTwo.EtaSmoothField
open EtaTorsor

/-- On the representing finite étale cyclic torsor, the chosen class
becomes a boundary, with the canonical pullback of its coefficients. -/
lemma cyclicCover {c : continuousChange.{u}} (s : Derived.System AddCommGrpCat.{u} c)
    (hc : ∀ {X Y : Scheme.{u}} (f : X ⟶ Y), IsIso (comparison (sectionsIso AddCommGrpCat.{u} c f)))
    {X : Scheme.{u}} {d : ℕ} [NeZero d] (x : H1 (coeff X d)) :
    ∃ (Y : X.Etale) (r : Cyc.{u} d → (Y ⟶ Y)), SchemeTorsor Y r ∧
      pullCohomology s Y.hom (hc Y.hom)
        (𝟙 ((inverseImage AddCommGrpCat.{u} Y.hom).obj (coeff X d))) 1 x = 0 := by
  have := EtaLocSys.subcanonical X
  obtain ⟨Y,p,_,hp,i,w,cov,disj⟩ := EtaLocSys.sheets X (Cyc.{u} d)
  let D : Sheets X (Cyc.{u} d) :=
    { T := identityObject X
      t := MorphismProperty.Over.mkIdTerminal (@Etale.{u}) X
      G := Scheme.Etale.mk p
      i := fun m => MorphismProperty.Over.homMk (i m) (w m) trivial
      cover := Set.eq_univ_of_forall fun y => Set.mem_iUnion.mpr (cov y)
      disjoint := disj }
  let a := EtaLocSys.splitConstant D.t D.i D.cover D.disjoint
  obtain ⟨e,he⟩ := labelIso D a rfl
  exact killOnTorsor EtaTorsorCoh.classification EtaTorsor.classification
    EtaPullRestriction.restriction D e he s hc x

theorem vanishing : Specs.GeoVolumeTwo.EtaSmoothField.vanishing.{u} := by
  intro A _ _ _ _ K _ _ _ d hd hu c q hq i
  refine ⟨baseZero A K i c q hq _, ?_⟩
  intro V _ f _
  by_cases h : 1 < q
  · have hl : IsUnit (d : FractionRing A) := by simpa using hu.map (algebraMap A (FractionRing A))
    have hk : IsUnit (d : K) := by simpa using hl.map (algebraMap (FractionRing A) K)
    exact highZero ETAA03.affineCurve i c f d hd hk q h
  have : q = 1 := by omega
  subst q
  obtain ⟨s⟩ := (EtaDerived.systems.2.2.2 c).1
  obtain ⟨hc,_⟩ := (EtaSlice.groups c s).2.1 1
  exact lowZero s EtaPullComposition.composition (fun p q a w => ETAA03.composeSections c p q a w)
    hc ETAA03.affineCurve ETAA13.extension (cyclicCover s hc) ETAA11.charts A K f d hd hu

end GeoVolumeTwo.EtaSmoothField
