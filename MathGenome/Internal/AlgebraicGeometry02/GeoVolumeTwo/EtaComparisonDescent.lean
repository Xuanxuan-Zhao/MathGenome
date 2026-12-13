import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaPrimeCriterion
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaDerived
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaComparisonDescent
open CategoryTheory Limits AlgebraicGeometry
open GeoVolumeTwo.Etale GeoVolumeTwo.Etale.Derived GeoVolumeTwo.Etale.Coefficients
open DerivedCategory.Plus
universe u
noncomputable section
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] HasDerivedCategory.standard
namespace GeoVolumeTwo.EtaComparisonDescent

lemma summand {C D : Type*} [Category* C] [Category* D] {F G : C ⥤ D}
    (t : F ⟶ G) {X Y : C} (i : X ⟶ Y) (r : Y ⟶ X) (e : i ≫ r = 𝟙 X)
    (h : IsIso (t.app Y)) : IsIso (t.app X) := by
  refine ⟨G.map i ≫ inv (t.app Y) ≫ F.map r, ?_, ?_⟩
  · rw [← t.naturality_assoc, IsIso.hom_inv_id_assoc, ← F.map_comp, e, F.map_id]
  · rw [Category.assoc, Category.assoc, t.naturality, IsIso.inv_hom_id_assoc,
      ← G.map_comp, e, G.map_id]

variable {d : continuousChange.{u}} (s : System AddCommGrpCat.{u} d)
    {U Z W X Y S : Scheme.{u}}

lemma killed (l : ℕ) (hl : 0 < l) (I : ModSheaf X (cyclicCoefficients X l)) :
    torsionAb ((drop _ X).obj I) := by
  intro Ω _ _ t x
  refine ⟨l,hl,?_⟩
  have e : l • 𝟙 ((drop _ X).obj I) = 0 := by
    ext V y
    suffices ∀ b : I.obj.obj V, l • b = 0 from this y
    intro b
    rw [← Nat.cast_smul_eq_nsmul (cyclicCoefficients X l)]
    have z : (l : cyclicCoefficients X l) = 0 := by
      apply ULift.ringEquiv.injective
      rw [map_natCast, map_zero, ZMod.natCast_self]
    rw [z, zero_smul]
  have : (stalkAb t).Additive := Functor.additive_of_preserves_binary_products _
  have w := congrArg (stalkAb t).map e
  rw [Functor.map_nsmul, (stalkAb t).map_id, (stalkAb t).map_zero] at w
  exact DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom w) x

lemma rectangle (hs : s.rectangles)
    {p : U ⟶ Z} {q : U ⟶ W} {a : Z ⟶ X} {g : W ⟶ X}
    {f : X ⟶ S} {k : W ⟶ Y} {m : Y ⟶ S} {b : U ⟶ Y}
    (w : p ≫ a = q ≫ g) (v : g ≫ f = k ≫ m)
    (r : p ≫ a ≫ f = b ≫ m) (e : b = q ≫ k)
    (K : DerivedCategory.Plus (AbSheaf Z)) (h : IsIso ((s.bc w).app K)) :
    IsIso ((s.bc v).app ((push AddCommGrpCat.{u} d a).obj K)) ↔
      IsIso ((s.bc r).app K) := by
  subst b
  have t := NatTrans.congr_app (hs w v r).1 K
  simp only [TwoSquare.hComp, TwoSquare.whiskerTop, TwoSquare.whiskerBottom,
    NatTrans.comp_app, Functor.associator_hom_app, Functor.associator_inv_app,
    Category.id_comp, Category.comp_id, Functor.whiskerRight_app, Functor.whiskerLeft_app] at t
  have u := congrArg IsIso t
  simp only [isIso_comp_left_iff, isIso_comp_right_iff] at u
  exact iff_of_eq u

lemma conservative (a : Z ⟶ X) [Surjective a] (R : Type u) [CommRing R] :
    (inverseImage (ModuleCat.{u} R) a).ReflectsIsomorphisms := by
  let K := fun z : Z => SeparableClosure (Z.residueField z)
  let t : ∀ z : Z, Point Z (K z) := fun z =>
    (Scheme.SpecToEquivOfField (K z) Z).symm
      ⟨z, CommRingCat.ofHom (algebraMap (Z.residueField z) _)⟩
  have cover : (⋃ z, Set.range (t z ≫ a)) = Set.univ := by
    ext x
    obtain ⟨z,rfl⟩ := Surjective.surj (f := a) x
    simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
    exact ⟨z,default,by simp [t, Scheme.SpecToEquivOfField]⟩
  constructor
  intro M N f hf
  apply (EtaStalk.isoModFamily X R K (fun z => t z ≫ a) cover f).mpr
  intro z
  obtain ⟨e⟩ := (EtaImages.modules R).1.2.1 a |>.2.2 (K z) (t z)
  exact (NatIso.isIso_map_iff e f).mp (by rw [Functor.comp_map]; infer_instance)

lemma split (a : Z ⟶ X) [Surjective a] (R : Type u) [CommRing R]
    (m : System (ModuleCat.{u} R) d) (I : ModSheaf X R) [Injective I] :
    ∃ (J : ModSheaf Z R) (_ : Injective J)
      (i : I ⟶ (direct (ModuleCat.{u} R) d a).obj J)
      (r : (direct (ModuleCat.{u} R) d a).obj J ⟶ I), i ≫ r = 𝟙 I := by
  have := conservative a R
  have := m.exactLeft a
  let B := (inverseImage (ModuleCat.{u} R) a).obj I
  let i := (m.adj a).homEquiv I (Injective.under B) (Injective.ι B)
  have : Mono i := by unfold i; infer_instance
  exact ⟨Injective.under B, inferInstance, i, Injective.factorThru (𝟙 I) i,
    Injective.comp_factorThru _ _⟩

def singleInjective {C D : Type (u+1)} [Category.{u+1} C] [Category.{u+1} D]
    [Abelian C] [Abelian D] [EnoughInjectives C] (G : C ⥤ D) [G.Additive]
    (I : C) [Injective I] : (derive G).obj (Low.one I) ≅ Low.one (G.obj I) := by
  have h (i : ℤ) : Injective ((Low.stalkComplex I).obj.X i) := by
    by_cases hi : i = 0
    · subst i
      exact Injective.of_iso ((HomologicalComplex.singleObjXSelf (.up ℤ) 0 I).symm) inferInstance
    · exact Injective.of_iso (HomologicalComplex.isZero_single_obj_X _ _ _ _ hi).isoZero.symm inferInstance
  have := EtaDerived.unitIso G (Low.stalkComplex I)
  exact (asIso (G.rightDerivedFunctorPlusUnit.app (Low.stalkComplex I))).symm ≪≫
    Q.mapIso (show G.mapCochainComplexPlus.obj (Low.stalkComplex I) ≅
      Low.stalkComplex (G.obj I) from ObjectProperty.isoMk _
        ((HomologicalComplex.singleMapHomologicalComplex G (.up ℤ) 0).app I))

variable (hi : Specs.GeoVolumeTwo.EtaForget.images.{u})
  (he : Specs.GeoVolumeTwo.EtaForget.exactForget.{u})
  (hc : Specs.GeoVolumeTwo.EtaPrimeCriterion.criterion.{u})
include hi he in
def pushed (d : continuousChange.{u}) (a : Z ⟶ X) (R : Type u) [CommRing R]
    (J : ModSheaf Z R) [Injective J] :
    (push AddCommGrpCat.{u} d a).obj (Low.one ((drop R Z).obj J)) ≅
      Low.one ((drop R X).obj ((direct (ModuleCat.{u} R) d a).obj J)) := by
  have := (hi R d a).1
  have := (hi R d a).2
  let e := (asIso (afterPush R d a)).symm ≪≫ asIso (beforePush R d a)
  exact (push AddCommGrpCat.{u} d a).mapIso (Low.onSingle (drop R Z) ((he R).2 Z) J).symm ≪≫
    (e.app (Low.one J)).symm ≪≫
    (forgetD R X).mapIso (singleInjective (direct (ModuleCat.{u} R) d a) J) ≪≫
    Low.onSingle (drop R X) ((he R).2 X) _

include hi he hc in
private theorem reduceWithCriterion : Specs.GeoVolumeTwo.EtaComparisonDescent.reduction.{u} := by
  intro d s Z X S a f _ _ ha
  have hs : s.rectangles := (EtaDerived.squares AddCommGrpCat.{u} d s).1
  constructor
  · intro hf U Y p b m h
    apply hc d s h
    intro l hl J hJ
    let v := IsPullback.of_hasPullback f m
    have w := h.of_bot' v
    let R := cyclicCoefficients Z l
    let K := Low.one ((drop R Z).obj J)
    apply (rectangle s hs w.w v.w h.w (v.lift_snd _ _ _).symm K
      (ha w _ (killed l hl.pos J))).mp
    let e := pushed hi he d a R J
    exact summand (s.bc v.w) e.hom e.inv e.hom_inv_id
      (hf v _ (killed l hl.pos ((direct (ModuleCat.{u} R) d a).obj J)))
  · intro sur hfa W Y g k m v
    apply hc d s v
    intro l hl I hI
    let R := cyclicCoefficients X l
    obtain ⟨M⟩ := (EtaDerived.systems.2.2.2 d).2 R
    obtain ⟨J,hJ,i,r,hir⟩ := split a R M I
    let w := IsPullback.of_hasPullback a g
    have h := w.paste_vert v
    let K := Low.one ((drop R Z).obj J)
    have ht := (rectangle s hs w.w v.w h.w rfl K
      (ha w _ (killed l hl.pos J))).mpr (hfa h _ (killed l hl.pos J))
    let e := pushed hi he d a R J
    let L := drop R X ⋙ singleFunctor (AbSheaf X) 0
    apply summand (s.bc v.w) (L.map i) (L.map r) _ (summand (s.bc v.w) e.inv e.hom e.inv_hom_id ht)
    rw [← L.map_comp, hir, L.map_id]
theorem reduction : Specs.GeoVolumeTwo.EtaComparisonDescent.reduction.{u} :=
  reduceWithCriterion EtaForget.images EtaForget.exactForget EtaPrimeCriterion.criterion

end GeoVolumeTwo.EtaComparisonDescent
