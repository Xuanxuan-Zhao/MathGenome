import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.CategoryTheory.Limits.Types.Filtered
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaFiniteSite
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.Limits
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaImages
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaBasis

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite GeoVolumeTwo
open GeoVolumeTwo.Approximation GeoVolumeTwo.FiniteSite GeoVolumeTwo.Limits
universe u w
noncomputable section
namespace GeoVolumeTwo.EtaFiniteSite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

theorem refineEtale {I : Type u} [Category.{u} I] [IsCofiltered I]
    (D : I ⥤ Scheme.{u}) [∀ {i j} (a : i ⟶ j), IsAffineHom (D.map a)]
    [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)]
    (c : Cone D) (hc : IsLimit c) {i : I} (Y : Over (D.obj i)) (hy : FP Y.hom)
    (h : Etale ((baseChange (c.π.app i)).obj Y).hom) :
    ∃ j : Over i, Etale ((baseChange (D.map j.hom)).obj Y).hom := by
  let E := Over.forget i ⋙ D
  let t : E ⟶ (Functor.const _).obj (D.obj i) :=
    { app := fun j ↦ D.map j.hom
      naturality := by intros; simp [E, ← D.map_comp] }
  have (j : Over i) : CompactSpace (E.obj j) := inferInstanceAs (CompactSpace (D.obj j.left))
  have (j : Over i) : QuasiSeparatedSpace (E.obj j) :=
    inferInstanceAs (QuasiSeparatedSpace (D.obj j.left))
  have {j k : Over i} (a : j ⟶ k) : IsAffineHom (E.map a) :=
    inferInstanceAs (IsAffineHom (D.map a.left))
  exact propertyOverDiagram @Etale E (c.whisker (Over.forget i))
    ((Functor.Initial.isLimitWhiskerEquiv (Over.forget i) c).symm hc) Y hy t
    (c.π.app i) (fun j ↦ c.w j.hom) (spreadOfSource _ etaleAffineSpread) h

theorem objects : Specs.GeoVolumeTwo.EtaFiniteSite.objects.{u} := by
  intro I _ _ D _ _ _ c hc X hx
  obtain ⟨i,Y,hy,⟨e⟩⟩ := GeoVolumeTwo.Limits.objects D c hc X hx.1
  obtain ⟨j,hj⟩ := refineEtale D c hc Y hy (propertyIso @Etale e hx.2)
  exact ⟨j.left,_,⟨fp_baseChange hy _,hj⟩,⟨refineModel D c j.hom Y ≪≫ e⟩⟩

theorem equalities : Specs.GeoVolumeTwo.EtaFiniteSite.equalities.{u} := by
  intro I _ _ D _ _ _ c hc i X Y hx hy a b h
  have := hx.1.1
  have := hy.1.2.2
  exact relativeEquality D c X hc a b h

theorem diagrams : Specs.GeoVolumeTwo.EtaFiniteSite.diagrams.{u,w} := by
  intro I _ _ D _ _ _ c hc V _ _ _ X hx E _ s t p q he
  classical
  obtain ⟨i,Y,hy,hrel,⟨e⟩⟩ := GeoVolumeTwo.Limits.diagrams D c hc V X
    (fun v ↦ (hx v).1) E s t p q he
  choose k hk using fun v ↦ refineEtale D c hc (Y.obj v) (hy v)
    (propertyIso @Etale (e.app v) (hx v).2)
  let : Fintype (Paths V) := nonempty_fintype V |>.some
  obtain ⟨j,f⟩ := IsCofiltered.inf_objs_exists (Finset.univ.image k)
  refine ⟨j.left,Y ⋙ baseChange (D.map j.hom),fun v ↦ ⟨fp_baseChange (hy v) _,?_⟩,
    fun x ↦ congrArg (baseChange (D.map j.hom)).map (hrel x),⟨?_ ≪≫ e⟩⟩
  · let a : j ⟶ k v := (f (by simp)).some
    have h := propertyFurther @Etale (D.map a.left) (hk v)
    rw [← D.map_comp, Over.w] at h
    exact h
  · exact Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft Y
      ((baseChangeComp (c.π.app j.left) (D.map j.hom)).symm ≪≫ eqToIso (by rw [c.w]))

lemma range_change {S T : Scheme.{u}} (p : T ⟶ S) {X Y : Over S} (a : X ⟶ Y) :
    Set.range ((baseChange p).map a).left = projection Y p ⁻¹' Set.range a.left := by
  simpa only [Set.preimage_univ, Set.image_univ] using
    Scheme.image_preimage_eq_of_isPullback (mapSquare p a).flip Set.univ

theorem covers : Specs.GeoVolumeTwo.EtaFiniteSite.covers.{u,w} := by
  intro I _ _ D _ _ _ c hc i J _ X Y hx hy a h
  have := hy.1.1
  have := hy.2
  have et (t : J) : Etale (a t).left := by
    have : Etale ((a t).left ≫ Y.hom) := by rw [Over.w]; exact (hx t).2
    exact Etale.of_comp _ Y.hom
  let W : Y.left.Opens := ⟨⋃ t, Set.range (a t).left,
    isOpen_iUnion fun t ↦ (a t).left.isOpenMap.isOpen_range⟩
  have test {T : Scheme.{u}} (p : T ⟶ D.obj i) :
      (⋃ t, Set.range ((baseChange p).map (a t)).left) = Set.univ ↔
        projection Y p ⁻¹ᵁ W = ⊤ := by
    simp_rw [range_change, ← Set.preimage_iUnion]
    exact ⟨fun e ↦ SetLike.ext' e, fun e ↦ SetLike.ext'_iff.mp e⟩
  let j : Over i := Over.mk (𝟙 i)
  obtain ⟨k,f,hf⟩ := exists_map_eq_top (stages D Y) (stageCone D c Y)
    (stageLimit D c Y hc) (i := j) (projection Y (D.map j.hom) ⁻¹ᵁ W) (by
      rw [← Scheme.Hom.comp_preimage]
      simpa only [stageCone_π_app, projection, pullback.lift_fst] using (test _).mp h)
  refine ⟨k.left, k.hom, (test _).mpr ?_⟩
  rw [← Scheme.Hom.comp_preimage] at hf
  simpa only [stages_map, projection, pullback.lift_fst] using hf

open GeoVolumeTwo.Etale
section
variable {A : Type (u+1)} [Category.{u} A] {d : continuousChange.{u}}
  {X Y Z T : Scheme.{u}}

def push {F : Sh Y A} {G : Sh X A} {p : X ⟶ Y}
    (a : F ⟶ (direct A d p).obj G) (q : Y ⟶ T) (r : X ⟶ T) (h : r = p ≫ q) :
    (direct A d q).obj F ⟶ (direct A d r).obj G :=
  (direct A d q).map a ≫ (directComp A d _ _ _ h).hom.app G

lemma push_comp {F : Sh Z A} {G : Sh Y A} {H : Sh X A}
    {p : X ⟶ Y} {q : Y ⟶ Z} {r : X ⟶ Z}
    (a : F ⟶ (direct A d q).obj G) (b : G ⟶ (direct A d p).obj H)
    (h : r = p ≫ q) (f : Z ⟶ T) (g : Y ⟶ T) (k : X ⟶ T)
    (hg : g = q ≫ f) (hk : k = p ≫ g) :
    push (a ≫ push b q r h) f k (by rw [hk,h,hg,Category.assoc]) =
      push a f g hg ≫ push b g k hk := by
  unfold push
  simp only [Functor.map_comp, Category.assoc]
  rw [EtaImages.compApp A d p q f H r g k h hg hk]
  rw [← Category.assoc ((directComp A d q f g hg).hom.app G),
    ← NatTrans.naturality]
  rw [Category.assoc ((direct A d q ⋙ direct A d f).map b)]
  rfl

variable {I : Type u} [Category.{u} I] {D : I ⥤ Scheme.{u}} (S : System D A d)
    {i : I} (U : (D.obj i).Etale)

lemma step_comp {j k r : Over i} (a : k ⟶ j) (b : r ⟶ k) :
    step S U (b ≫ a) = step S U a ≫ step S U b := by
  have h := push_comp (S.tr a.left) (S.tr b.left) (D.map_comp _ _)
    (D.map j.hom) (D.map k.hom) (D.map r.hom)
    (by rw [← D.map_comp,Over.w]) (by rw [← D.map_comp,Over.w])
  unfold push at h
  rw [← S.comp] at h
  have e := congrArg (fun t ↦ t.hom.app (op U)) h
  simpa only [directComp, Functor.sheafPushforwardContinuousComp',
    Functor.sheafPushforwardContinuousComp, Iso.trans_hom, Iso.refl_hom,
    NatTrans.id_app, NatTrans.comp_app, Category.id_comp] using! e

lemma step_leg (c : Cone D) {G : Sh c.pt A} (l : Legs S c G) (hl : Compatible S c l)
    {j k : Over i} (a : k ⟶ j) :
    step S U a ≫ leg S c U l k = leg S c U l j := by
  have h := push_comp (S.tr a.left) (l k.left) (c.w a.left).symm
    (D.map j.hom) (D.map k.hom) (c.π.app i)
    (by rw [← D.map_comp,Over.w]) (c.w k.hom).symm
  unfold push at h
  rw [← hl] at h
  have e := congrArg (fun t ↦ t.hom.app (op U)) h.symm
  simpa only [directComp, Functor.sheafPushforwardContinuousComp',
    Functor.sheafPushforwardContinuousComp, Iso.trans_hom, Iso.refl_hom,
    NatTrans.id_app, NatTrans.comp_app, Category.id_comp] using! e

lemma step_id (j : Over i) : step S U (𝟙 j) = 𝟙 _ := by
  have iso {T : Scheme.{u}} (p : T ⟶ T) (h : p = 𝟙 T) (V : T.Etale) :
      IsIso (idProjection p h V) := by
    subst p
    exact inferInstanceAs (IsIso ((EtaImages.changeId T).hom.app V))
  have : IsIso (step S U (𝟙 j)) := by
    unfold step
    let V := (change (D.map j.hom)).obj U
    have : IsIso ((S.tr (𝟙 j.left)).hom.app (op V)) := by
      rw [S.unit]
      have := iso (D.map (𝟙 j.left)) (D.map_id _) V
      infer_instance
    have : IsIso ((S.tr (𝟙 j : j ⟶ j).left).hom.app (op ((change (D.map j.hom)).obj U))) := this
    infer_instance
  apply (cancel_epi (step S U (𝟙 j))).mp
  rw [← step_comp, Category.id_comp, Category.comp_id]

end

lemma graphColimit {C : Type (u+1)} [Category.{u+1} C] [HasColimitsOfSize.{u,u} C]
    {I : Type u} [Category.{u} I] (X : I → C) (f : ∀ {i j}, (j ⟶ i) → (X i ⟶ X j)) :
    ∃ (G : C) (l : ∀ i, X i ⟶ G), (∀ {i j} (a : j ⟶ i), l i = f a ≫ l j) ∧
      ∀ (H : C) (m : ∀ i, X i ⟶ H), (∀ {i j} (a : j ⟶ i), m i = f a ≫ m j) →
        ∃! g : G ⟶ H, ∀ i, l i ≫ g = m i := by
  let E := Σ i j : I, j ⟶ i
  let Y : E → C := fun e ↦ X e.1
  let p : ∐ Y ⟶ ∐ X := Sigma.desc (fun e ↦ Sigma.ι X e.1)
  let q : ∐ Y ⟶ ∐ X := Sigma.desc (fun e ↦ f e.2.2 ≫ Sigma.ι X e.2.1)
  refine ⟨coequalizer p q,fun i ↦ Sigma.ι X i ≫ coequalizer.π p q, ?_, ?_⟩
  · intro i j a
    simpa [p,q] using congrArg (fun t ↦ Sigma.ι Y ⟨i,j,a⟩ ≫ t) (coequalizer.condition p q)
  intro H m hm
  have h : p ≫ Sigma.desc m = q ≫ Sigma.desc m := by
    apply Sigma.hom_ext
    rintro ⟨i,j,a⟩
    simpa [p,q] using hm a
  refine ⟨coequalizer.desc _ h, fun i ↦ by simp, ?_⟩
  intro g hg
  apply coequalizer.hom_ext
  rw [coequalizer.π_desc]
  apply Sigma.hom_ext
  intro i
  rw [Sigma.ι_comp_desc, ← Category.assoc, hg]

section
variable {A : Type (u+1)} [Category.{u} A] [HasColimitsOfSize.{u,u} A]
    [HasLimitsOfSize.{u,u} A] [∀ T : Scheme.{u}, HasSheafify T.smallEtaleTopology A]
    {d : continuousChange.{u}} {I : Type u} [Category.{u} I] {D : I ⥤ Scheme.{u}}
    (S : System D A d) (c : Cone D)

lemma existsColimitSheaf [HasColimitsOfSize.{u,u} (Sh c.pt A)] :
    ∃ (G : Sh c.pt A) (l : Legs S c G), ColimitSheaf S c l := by
  let X : I → Sh c.pt A := fun i ↦ (inverseImage A (c.π.app i)).obj (S.F i)
  let adj := fun i ↦ EtaImages.adjoints A d (c.π.app i)
  let e (i : I) (H : Sh c.pt A) :
      (X i ⟶ H) ≃ (S.F i ⟶ (direct A d (c.π.app i)).obj H) :=
    (adj i).homEquiv _ _
  let f {i j : I} (a : j ⟶ i) : X i ⟶ X j :=
    (e i _).symm (S.tr a ≫ push (e j _ (𝟙 (X j))) _ _ (c.w a).symm)
  have nat (i : I) {G H : Sh c.pt A} (l : X i ⟶ G) (g : G ⟶ H) :
      e i H (l ≫ g) = e i G l ≫ (direct A d (c.π.app i)).map g :=
    (adj i).homEquiv_naturality_right _ _
  have eqn {H : Sh c.pt A} {i j : I} (a : j ⟶ i) (m : X j ⟶ H) :
      e i H (f a ≫ m) = S.tr a ≫ push (e j H m) _ _ (c.w a).symm := by
    rw [nat, show e i _ (f a) = _ from (e i _).apply_symm_apply _]
    have r := nat j (𝟙 (X j)) m
    rw [Category.id_comp] at r
    rw [r]
    unfold push
    simp only [Category.assoc, Functor.map_comp]
    exact congrArg (fun z ↦ S.tr a ≫ (direct A d (D.map a)).map (e j _ (𝟙 (X j))) ≫ z)
      ((directComp A d _ _ _ (c.w a).symm).hom.naturality m).symm
  obtain ⟨G,l,hl,univ⟩ := graphColimit (I := I) (C := Sh c.pt A) X (@f)
  refine ⟨G,fun i ↦ e i G (l i),?_,?_⟩
  · intro i j a
    exact (congrArg (e i G) (hl a)).trans (eqn a _)
  intro H m hm
  let n := fun i ↦ (e i H).symm (m i)
  have hn {i j : I} (a : j ⟶ i) : n i = f a ≫ n j := by
    apply (e i H).injective
    rw [eqn]
    simp only [n, Equiv.apply_symm_apply]
    exact hm a
  obtain ⟨g,hg,hu⟩ := univ H n hn
  refine ⟨g,fun i ↦ ?_, fun k hk ↦ hu k (fun i ↦ ?_)⟩
  · rw [← nat, hg]
    exact (e i H).apply_symm_apply _
  · exact (e i H).eq_symm_apply.mpr ((nat i _ _).trans (hk i))
end

section
variable {A : Type (u+1)} [Category.{u} A] {I : Type u} [Category.{u} I]
    (D : I ⥤ Scheme.{u}) (c : Cone D) (P : A ⥤ Type u)

def ElementTest : Prop :=
  ∀ (d : continuousChange.{u}) (S : System D A d) (G : Sh c.pt A) (l : Legs S c G),
    ColimitSheaf S c l → ∀ (i : I) (U : (D.obj i).Etale), qcqs _ U →
      (∀ x, ∃ j : Over i, ∃ y, x = P.map (leg S c U l j) y) ∧
      ∀ j : Over i, ∀ x y, P.map (leg S c U l j) x = P.map (leg S c U l j) y →
        ∃ (k : Over i) (a : k ⟶ j), P.map (step S U a) x = P.map (step S U a) y

variable [IsCofiltered I] [HasColimitsOfSize.{u,u} A] [HasLimitsOfSize.{u,u} A]
    [∀ T : Scheme.{u}, HasSheafify T.smallEtaleTopology A]
    [HasColimitsOfSize.{u,u} (Sh c.pt A)] [P.ReflectsIsomorphisms]
    [PreservesFilteredColimits P]

lemma formula_of_elementTest (test : ElementTest D c P) : Formula D c A := by
  intro d S
  refine ⟨existsColimitSheaf S c, ?_⟩
  intro G l hl i U hu
  refine ⟨step_id S U, fun a b ↦ step_comp S U a b,
    fun a ↦ step_leg S U c l hl.1 a, ?_⟩
  intro B m hm
  let F : (Over i)ᵒᵖ ⥤ A :=
    { obj := fun j ↦ value S U j.unop
      map := fun a ↦ step S U a.unop
      map_id := fun j ↦ step_id S U j.unop
      map_comp := fun a b ↦ step_comp S U a.unop b.unop }
  let t : Cocone F :=
    { pt := G.obj.obj (op ((change (c.π.app i)).obj U))
      ι.app := fun j ↦ leg S c U l j.unop
      ι.naturality := by
        intro j k a
        erw [Functor.const_obj_map,Category.comp_id]
        exact step_leg S U c l hl.1 a.unop }
  let s : Cocone F :=
    { pt := B
      ι.app := fun j ↦ m j.unop
      ι.naturality := by
        intro j k a
        erw [Functor.const_obj_map,Category.comp_id]
        exact hm a.unop }
  obtain ⟨sur,inj⟩ := test d S G l hl i U hu
  have : ReflectsColimitsOfShape (Over i)ᵒᵖ P :=
    reflectsColimitsOfShape_of_reflectsIsomorphisms
  let ht : IsColimit t := isColimitOfReflects P (Types.FilteredColimit.isColimitOf'
    (F ⋙ P) (P.mapCocone t) (by
      intro x
      obtain ⟨j,y,hy⟩ := sur x
      exact ⟨op j,y,hy⟩) (by
      intro j x y h
      obtain ⟨k,a,ha⟩ := inj j.unop x y h
      exact ⟨op k,a.op,ha⟩))
  exact ⟨ht.desc s, fun j ↦ ht.fac s (op j), fun g hg ↦ ht.uniq s g (fun j ↦ hg j.unop)⟩
end

lemma sections_of_tests {I : Type u} [Category.{u} I] [IsCofiltered I]
    (D : I ⥤ Scheme.{u}) (c : Cone D)
    (hab : ElementTest D c (forget AddCommGrpCat.{u}))
    (hmod : ∀ (R : Type u) [CommRing R], ElementTest D c (forget (ModuleCat.{u} R))) :
    Formula D c AddCommGrpCat.{u} ∧
      ∀ (R : Type u) [CommRing R], Formula D c (ModuleCat.{u} R) := by
  constructor
  · have := (EtaBasis.abelianStructure c.pt (ULift.{u} ℤ)).1
    have : HasColimitsOfSize.{u,u} (Sh c.pt AddCommGrpCat.{u}) :=
      IsGrothendieckAbelian.hasColimits (AbSheaf c.pt)
    exact formula_of_elementTest D c _ hab
  intro R _
  have := (EtaBasis.abelianStructure c.pt R).2.2.1
  have : HasColimitsOfSize.{u,u} (Sh c.pt (ModuleCat.{u} R)) :=
    IsGrothendieckAbelian.hasColimits (ModSheaf c.pt R)
  exact formula_of_elementTest D c _ (hmod R)

section
open GeoVolumeTwo.Etale
lemma good_iff {T : Scheme.{u}} [CompactSpace T] [QuasiSeparatedSpace T] (U : T.Etale) :
    Good ((Scheme.Etale.forget T).obj U) ↔ qcqs T U := by
  change (FP U.hom ∧ AlgebraicGeometry.Etale U.hom) ↔ _
  have : CompactSpace ((Functor.fromPUnit T).obj U.right) := inferInstanceAs (CompactSpace T)
  have : QuasiSeparatedSpace ((Functor.fromPUnit T).obj U.right) := inferInstanceAs (QuasiSeparatedSpace T)
  constructor
  · rintro ⟨⟨h,k,_⟩,_⟩
    exact ⟨QuasiCompact.compactSpace_of_compactSpace U.hom,
      quasiSeparatedSpace_of_quasiSeparated U.hom⟩
  · rintro ⟨h,k⟩
    exact ⟨⟨quasiCompact_of_compactSpace (X := U.left) (Y := T) U.hom,
      QuasiSeparated.of_quasiSeparatedSpace (X := U.left) (Y := T) U.hom,inferInstance⟩,U.prop⟩

lemma qcqs_change {T R : Scheme.{u}} [CompactSpace T] [QuasiSeparatedSpace T]
    [CompactSpace R] [QuasiSeparatedSpace R] (p : R ⟶ T) {U : T.Etale}
    (h : qcqs T U) : qcqs R ((change p).obj U) :=
  (good_iff _).mp ⟨fp_baseChange ((good_iff U).mpr h).1 p, ((change p).obj U).prop⟩

variable {I : Type u} [Category.{u} I] [IsCofiltered I] (D : I ⥤ Scheme.{u})
    [∀ {i j} (a : i ⟶ j), IsAffineHom (D.map a)]
    [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)]
    (c : Cone D) (hc : IsLimit c)
include hc

lemma descendObject (U : c.pt.Etale) (h : qcqs c.pt U) :
    ∃ (i : I) (V : (D.obj i).Etale), qcqs _ V ∧ Nonempty ((change (c.π.app i)).obj V ≅ U) := by
  have := Scheme.compactSpace_of_isLimit D c hc
  obtain ⟨k⟩ := IsCofiltered.nonempty (C := I)
  have := isAffineHom_π_app D c hc k
  have : QuasiSeparatedSpace c.pt := quasiSeparatedSpace_of_quasiSeparated (c.π.app k)
  obtain ⟨i,Y,hY,⟨e⟩⟩ := objects D c hc _ ((good_iff U).mpr h)
  let V : (D.obj i).Etale := MorphismProperty.Over.mk ⊤ Y.hom hY.2
  refine ⟨i,V,(good_iff V).mp hY,⟨?_⟩⟩
  exact MorphismProperty.Over.isoMk ((Over.forget c.pt).mapIso e) (Over.w e.hom)

lemma descendArrow {i : I} (U V : (D.obj i).Etale) (hu : qcqs _ U)
    (a : (change (c.π.app i)).obj U ⟶ (change (c.π.app i)).obj V) :
    ∃ (j : Over i) (b : (change (D.map j.hom)).obj U ⟶ (change (D.map j.hom)).obj V),
      (stageCone D c ((Scheme.Etale.forget _).obj U)).π.app j ≫ b.left ≫
        pullback.fst V.hom (D.map j.hom) = a.left ≫ pullback.fst V.hom (c.π.app i) := by
  let X := (Scheme.Etale.forget _).obj U
  let Y := (Scheme.Etale.forget _).obj V
  have : QuasiCompact X.hom := ((good_iff U).mpr hu).1.1
  have : QuasiSeparated X.hom := ((good_iff U).mpr hu).1.2.1
  have : LocallyOfFinitePresentation Y.hom := inferInstanceAs (LocallyOfFinitePresentation V.hom)
  obtain ⟨j,b,hb⟩ := relativeMap D c X (Y := Y) hc ((Scheme.Etale.forget _).map a)
  exact ⟨j,MorphismProperty.Over.homMk b.left (Over.w b) trivial,hb⟩
end
end GeoVolumeTwo.EtaFiniteSite

namespace GeoVolumeTwo.EtaFiniteSite

/-! ### Geometric stalks of a compatible system -/

open GeoVolumeTwo.Etale
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000
section
variable {A : Type (u+1)} [Category.{u} A] [HasColimitsOfSize.{u,u} A]
    {d : continuousChange.{u}} {X Y Z : Scheme.{u}}
    {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    {s : Point X Ω} {t : Point Y Ω} {v : Point Z Ω}
    {p : X ⟶ Y} {q : Y ⟶ Z} {r : X ⟶ Z}

abbrev pt {T : Scheme.{u}} (x : Point T Ω) := Scheme.pointSmallEtale x
abbrev stalk {T : Scheme.{u}} (x : Point T Ω) (F : Sh T A) : A :=
  (pt x).presheafFiber.obj F.obj

def liftIso (h : t = s ≫ p) : (pt t).fiber ≅ change p ⋙ (pt s).fiber := by
  subst t
  exact (EtaImages.fiberIso p s).symm

abbrev cmp (h : r = p ≫ q) :=
  (MorphismProperty.Over.pullbackComp (P := @AlgebraicGeometry.Etale) (Q := ⊤) p q r h).hom

@[simp] lemma forget_left {T : Scheme.{u}} {U V : T.Etale} (f : U ⟶ V) :
    ((Scheme.Etale.forget T).map f).left = f.left := rfl

lemma lift_comp (h : r = p ≫ q) (w : t = s ≫ p) (z : v = t ≫ q)
    (e : v = s ≫ r) (U : Z.Etale) (x : (pt v).fiber.obj U) :
    (pt s).fiber.map ((cmp h).app U) ((liftIso e).hom.app U x) =
      (liftIso w).hom.app _ ((liftIso z).hom.app U x) := by
  subst r t v
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · apply pullback.hom_ext <;> simp [cmp, liftIso, EtaImages.fiberIso, pt, change]
  · simp [cmp, liftIso, EtaImages.fiberIso, pt, change]

variable {F : Sh Z A} {G : Sh Y A} {H : Sh X A}

def onStalk (a : G ⟶ (direct A d p).obj H) (h : t = s ≫ p) :
    stalk t G ⟶ stalk s H :=
  (pt t).presheafFiberDesc (P := G.obj)
    (fun U x ↦ a.hom.app (op U) ≫ (pt s).toPresheafFiber _ ((liftIso h).hom.app U x) H.obj)
    (by
      intro U V f x
      rw [← Category.assoc, a.hom.naturality]
      change (a.hom.app (op V) ≫ H.obj.map ((change p).map f).op) ≫ _ = _
      rw [Category.assoc, GrothendieckTopology.Point.toPresheafFiber_w]
      exact congrArg (fun y ↦ a.hom.app (op V) ≫ (pt s).toPresheafFiber _ y H.obj)
        (ConcreteCategory.congr_hom ((liftIso h).hom.naturality f).symm x))

@[reassoc]
lemma germ_onStalk (a : G ⟶ (direct A d p).obj H) (h : t = s ≫ p)
    (U : Y.Etale) (x : (pt t).fiber.obj U) :
    (pt t).toPresheafFiber U x G.obj ≫ onStalk a h =
      a.hom.app (op U) ≫ (pt s).toPresheafFiber _ ((liftIso h).hom.app U x) H.obj :=
  (pt t).toPresheafFiber_presheafFiberDesc _ _ _ _

lemma push_app (b : G ⟶ (direct A d p).obj H) (h : r = p ≫ q) (U : Z.Etale) :
    (push b q r h).hom.app (op U) =
      b.hom.app (op ((change q).obj U)) ≫ H.obj.map ((cmp h).app U).op := by
  simp only [push,directComp, Functor.sheafPushforwardContinuousComp',
    Functor.sheafPushforwardContinuousComp, Iso.trans_hom, Iso.refl_hom,
    NatTrans.id_app, NatTrans.comp_app, Category.id_comp]
  rfl

lemma onStalk_comp (a : F ⟶ (direct A d q).obj G) (b : G ⟶ (direct A d p).obj H)
    (h : r = p ≫ q) (w : t = s ≫ p) (z : v = t ≫ q) (e : v = s ≫ r) :
    onStalk (a ≫ push b q r h) e = onStalk a z ≫ onStalk b w := by
  apply (pt v).presheafFiber_hom_ext
  intro U x
  rw [germ_onStalk, germ_onStalk_assoc, germ_onStalk]
  change (a.hom.app (op U) ≫ (push b q r h).hom.app (op U)) ≫ _ = _
  rw [push_app,Category.assoc,Category.assoc,GrothendieckTopology.Point.toPresheafFiber_w,
    lift_comp h w z e]
  rfl
end

section
variable {A : Type (u+1)} [Category.{u} A] [HasColimitsOfSize.{u,u} A]
    {d : continuousChange.{u}} {X Y Z : Scheme.{u}}
    {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    {s : Point X Ω} {t : Point Y Ω} {v : Point Z Ω}
    {p : X ⟶ Y} {q : Y ⟶ Z} {r : X ⟶ Z}

lemma lift_id {f : X ⟶ X} (h : f = 𝟙 X) (w : s = s ≫ f)
    (U : X.Etale) (x : (pt s).fiber.obj U) :
    (pt s).fiber.map (idProjection f h U) ((liftIso w).hom.app U x) = x := by
  have aux {t : Point X Ω} (e : t = s ≫ f) (y : (pt t).fiber.obj U) :
      ((liftIso e).hom.app U y).left ≫ pullback.fst U.hom f = y.left := by
    subst t
    exact pullback.lift_fst _ _ _
  exact Over.OverMorphism.ext (aux w x)

variable {I : Type u} [Category.{u} I] {D : I ⥤ Scheme.{u}} (S : System D A d)
    (c : Cone D) (x : Point c.pt Ω)

lemma pt_w {i j : I} (a : j ⟶ i) :
    x ≫ c.π.app i = (x ≫ c.π.app j) ≫ D.map a := by rw [Category.assoc, c.w]

def stalkDiagram : Iᵒᵖ ⥤ A where
  obj i := stalk (x ≫ c.π.app i.unop) (S.F i.unop)
  map a := onStalk (S.tr a.unop) (pt_w c x a.unop)
  map_id i := by
    apply (pt (x ≫ c.π.app i.unop)).presheafFiber_hom_ext
    intro U u
    rw [germ_onStalk, Category.comp_id]
    change (S.tr (𝟙 i.unop)).hom.app (op U) ≫ _ = _
    erw [S.unit, GrothendieckTopology.Point.toPresheafFiber_w, lift_id]
  map_comp a b := by
    rw [unop_comp, S.comp]
    exact onStalk_comp _ _ _ _ _ _

variable {G : Sh c.pt A} (l : Legs S c G)

def stalkCocone (hl : Compatible S c l) : Cocone (stalkDiagram S c x) where
  pt := stalk x G
  ι.app i := onStalk (l i.unop) (s := x) rfl
  ι.naturality i j a := by
    erw [Functor.const_obj_map, Category.comp_id]
    rw [hl a.unop]
    exact (onStalk_comp _ _ _ _ _ _).symm
end

/-! ### Use skyscraper sheaves to test the universal property on stalks. -/

section
variable {A : Type (u+1)} [Category.{u} A] [HasColimitsOfSize.{u,u} A] [HasLimitsOfSize.{u,u} A]
    {d : continuousChange.{u}} {X Y Z : Scheme.{u}}
    {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    {s : Point X Ω} {t : Point Y Ω} {v : Point Z Ω}
    {p : X ⟶ Y} {q : Y ⟶ Z} {r : X ⟶ Z}
    {F : Sh Z A} {G : Sh Y A} {H : Sh X A} {M : A}

abbrev proj (s : Point X Ω) (M : A) (U : X.Etale) (x : (pt s).fiber.obj U) :=
  Pi.π (fun _ : (pt s).fiber.obj U ↦ M) x

@[reassoc]
lemma sky_map (s : Point X Ω) (M : A) {U V : X.Etale} (f : U ⟶ V)
    (x : (pt s).fiber.obj U) :
    ((pt s).skyscraperSheaf M).obj.map f.op ≫ proj s M U x =
      proj s M V ((pt s).fiber.map f x) := by
  exact (Pi.map'_comp_π (f := fun _ : (pt s).fiber.obj V ↦ M)
    (g := fun _ : (pt s).fiber.obj U ↦ M) ((pt s).fiber.map f) (fun _ ↦ 𝟙 M) x).trans
      (Category.comp_id _)

def skyLeg (d : continuousChange.{u}) (h : t = s ≫ p) (m : stalk t G ⟶ M) :
    G ⟶ (direct A d p).obj ((pt s).skyscraperSheaf M) := by
  subst t
  exact (show G ⟶ (pt (s ≫ p)).skyscraperSheaf M from
    ⟨(pt (s ≫ p)).skyscraperPresheafHomEquiv m⟩) ≫ (EtaImages.skyIso A p s).inv.app M

lemma pi_reindex {B C : Type u} (f : B ⟶ C) (M : A) (b : B) :
    (piConst.obj M).map f.op ≫ Pi.π (fun _ : B ↦ M) b = Pi.π (fun _ : C ↦ M) (f b) :=
  (Pi.map'_comp_π (f := fun _ : C ↦ M) (g := fun _ : B ↦ M) f (fun _ ↦ 𝟙 M) b).trans (Category.comp_id _)

lemma reindex (s : Point X Ω) (p : X ⟶ Y) (M : A) (U : Y.Etale) (y : (pt s).fiber.obj ((change p).obj U)) :
    ((EtaImages.skyIso A p s).inv.app M).hom.app (op U) ≫ proj s M _ y =
      proj (s ≫ p) M U ((EtaImages.fiberIso p s).hom.app U y) :=
  pi_reindex ((EtaImages.fiberIso p s).hom.app U) M y

lemma sky_app (d : continuousChange.{u}) (s : Point X Ω) (p : X ⟶ Y)
    (m : stalk (s ≫ p) G ⟶ M) (U : Y.Etale) :
    (skyLeg d (s := s) (p := p) rfl m).hom.app (op U) =
      ((pt (s ≫ p)).skyscraperPresheafHomEquiv m).app (op U) ≫
        ((EtaImages.skyIso A p s).inv.app M).hom.app (op U) := rfl

lemma cancel_pt {B C : Type u} (e : B ≅ C) (x : C) : e.hom (e.inv x) = x :=
  e.toEquiv.apply_symm_apply x

lemma cancel_lift (s : Point X Ω) (p : X ⟶ Y) (U : Y.Etale) (x : (pt (s ≫ p)).fiber.obj U) :
    (EtaImages.fiberIso p s).hom.app U ((liftIso (p := p) (s := s) rfl).hom.app U x) = x :=
  cancel_pt ((EtaImages.fiberIso p s).app U) x

lemma reindex_lift (s : Point X Ω) (p : X ⟶ Y) (M : A) (U : Y.Etale)
    (x : (pt (s ≫ p)).fiber.obj U) :
    ((EtaImages.skyIso A p s).inv.app M).hom.app (op U) ≫
      proj s M _ ((liftIso (p := p) (s := s) rfl).hom.app U x) = proj (s ≫ p) M U x :=
  (reindex s p M U _).trans (congrArg (proj (s ≫ p) M U)
    (cancel_lift s p U x))

lemma skyLeg_proj (h : t = s ≫ p) (m : stalk t G ⟶ M) (U : Y.Etale) (x : (pt t).fiber.obj U) :
    (skyLeg d h m).hom.app (op U) ≫ proj s M _ ((liftIso h).hom.app U x) =
      (pt t).toPresheafFiber U x G.obj ≫ m := by
  subst t
  rw [sky_app,Category.assoc,reindex_lift]
  exact (pt (s ≫ p)).skyscraperPresheafHomEquiv_app_π m U x

lemma sky_ext (h : t = s ≫ p) {a b : G ⟶ (direct A d p).obj ((pt s).skyscraperSheaf M)}
    (he : ∀ (U : Y.Etale) (x : (pt t).fiber.obj U),
      a.hom.app (op U) ≫ proj s M _ ((liftIso h).hom.app U x) =
      b.hom.app (op U) ≫ proj s M _ ((liftIso h).hom.app U x)) : a = b := by
  ext U
  apply Pi.hom_ext
  intro x
  obtain ⟨y,rfl⟩ := (asIso ((liftIso h).hom.app U.unop)).toEquiv.surjective x
  exact he _ y

lemma sky_push (a : F ⟶ (direct A d q).obj G)
    (h : r = p ≫ q) (w : t = s ≫ p) (z : v = t ≫ q) (e : v = s ≫ r)
    (m : stalk t G ⟶ M) :
    a ≫ push (skyLeg d w m) q r h = skyLeg d e (onStalk a z ≫ m) := by
  apply sky_ext e
  intro U x
  rw [skyLeg_proj, germ_onStalk_assoc]
  change (a.hom.app (op U) ≫ (push _ q r h).hom.app (op U)) ≫ _ = _
  rw [push_app, Category.assoc, Category.assoc]
  erw [sky_map, lift_comp h w z e, skyLeg_proj]
  rfl

lemma sky_fac (a : G ⟶ (direct A d p).obj H) (h : t = s ≫ p)
    (f : stalk s H ⟶ M) (m : stalk t G ⟶ M) :
    a ≫ (direct A d p).map (show H ⟶ (pt s).skyscraperSheaf M from ⟨(pt s).skyscraperPresheafHomEquiv f⟩) = skyLeg d h m ↔
      onStalk a h ≫ f = m := by
  have eq (U : Y.Etale) (x : (pt t).fiber.obj U) :
      (a ≫ (direct A d p).map (show H ⟶ (pt s).skyscraperSheaf M from
        ⟨(pt s).skyscraperPresheafHomEquiv f⟩)).hom.app (op U) ≫
          proj s M _ ((liftIso h).hom.app U x) =
      (pt t).toPresheafFiber U x G.obj ≫ onStalk a h ≫ f := by
    rw [germ_onStalk_assoc]
    change (a.hom.app (op U) ≫ ((pt s).skyscraperPresheafHomEquiv f).app
      (op ((change p).obj U))) ≫ _ = _
    erw [Category.assoc, GrothendieckTopology.Point.skyscraperPresheafHomEquiv_app_π]
    rfl
  constructor
  · intro he
    apply (pt t).presheafFiber_hom_ext
    intro U x
    rw [← eq, he, skyLeg_proj]
  · intro he
    apply sky_ext h
    intro U x
    rw [eq, he, skyLeg_proj]

variable {I : Type u} [Category.{u} I] {D : I ⥤ Scheme.{u}} (S : System D A d)
    (c : Cone D) (x : Point c.pt Ω) {L : Sh c.pt A} (l : Legs S c L)

lemma stalk_univ (hl : ColimitSheaf S c l) (m : Cocone (stalkDiagram S c x)) :
    ∃! f : stalk x L ⟶ m.pt, ∀ i : I, onStalk (l i) (s := x) rfl ≫ f = m.ι.app (op i) := by
  let n : Legs S c ((pt x).skyscraperSheaf m.pt) := fun i ↦
    skyLeg d (s := x) (p := c.π.app i) rfl (m.ι.app (op i))
  have hn : Compatible S c n := by
    intro i j a
    have w : onStalk (S.tr a) (pt_w c x a) ≫ m.ι.app (op j) = m.ι.app (op i) := m.w a.op
    exact (sky_push (S.tr a) (c.w a).symm (s := x) rfl (pt_w c x a) rfl
      (m.ι.app (op j))).trans (congrArg (skyLeg d (p := c.π.app i) (s := x)
        (G := S.F i) rfl) w) |>.symm
  obtain ⟨g,hg,hu⟩ := hl.2 _ n hn
  let f : stalk x L ⟶ m.pt := (pt x).skyscraperPresheafHomEquiv.symm g.hom
  have eg : (show L ⟶ (pt x).skyscraperSheaf m.pt from
      ⟨(pt x).skyscraperPresheafHomEquiv f⟩) = g := by
    apply Sheaf.hom_ext
    exact Equiv.apply_symm_apply _ _
  refine ⟨f,fun i ↦ ?_,fun k hk ↦ ?_⟩
  · apply (sky_fac (l i) (s := x) rfl f (m.ι.app (op i))).mp
    rw [eg]
    exact hg i
  · apply (pt x).skyscraperPresheafHomEquiv.injective
    exact congrArg (fun b ↦ b.hom) ((hu ⟨(pt x).skyscraperPresheafHomEquiv k⟩
      (fun i ↦ (sky_fac (l i) (s := x) rfl k _).mpr (hk i))).trans eg.symm)

def stalkColimit (hl : ColimitSheaf S c l) : IsColimit (stalkCocone S c x l hl.1) where
  desc m := (stalk_univ S c x l hl m).choose
  fac m i := (stalk_univ S c x l hl m).choose_spec.1 i.unop
  uniq m g hg := (stalk_univ S c x l hl m).choose_spec.2 g (fun i ↦ hg (op i))
end

/-! ### The open locus of local agreement -/

section
variable {A : Type (u+1)} [Category.{u} A]
    {FA : A → A → Type u} {CA : A → Type u}
    [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory.{u} A FA]
    {X Y : Scheme.{u}} {d : continuousChange.{u}}

variable (F : Sh X A) {U : X.Etale} (x y : ToType (F.obj.obj (op U)))

def agreement : U.left.Opens where
  carrier := {u | ∃ (V : X.Etale) (f : V ⟶ U), u ∈ Set.range f.left ∧
    F.obj.map f.op x = F.obj.map f.op y}
  is_open' := by
    rw [isOpen_iff_forall_mem_open]
    rintro u ⟨V,f,hu,e⟩
    exact ⟨_, fun _ h ↦ ⟨V,f,h,e⟩, f.left.isOpenMap.isOpen_range, hu⟩

lemma eq_of_agreement [X.smallEtaleTopology.HasSheafCompose (forget A)]
    (h : agreement F x y = ⊤) : x = y := by
  have H (u : U.left) : ∃ (V : X.Etale) (f : V ⟶ U), u ∈ Set.range f.left ∧
      F.obj.map f.op x = F.obj.map f.op y := by
    change u ∈ agreement F x y
    rw [h]
    trivial
  choose V f hf he using H
  have hc : Sieve.ofArrows V f ∈ X.smallEtaleTopology U := by
    rw [Scheme.ofArrows_mem_smallEtaleTopology_iff]
    exact Set.eq_univ_of_forall fun u ↦ Set.mem_iUnion.mpr ⟨u, hf u⟩
  apply F.isSeparated U _ hc x y
  intro W g hg
  obtain ⟨u,k,rfl⟩ := (Sieve.mem_ofArrows_iff ..).mp hg
  simp only [op_comp, Functor.map_comp, ConcreteCategory.comp_apply, he]

lemma change_range (p : Y ⟶ X) {V : X.Etale} (a : V ⟶ U) :
    Set.range ((change p).map a).left = pullback.fst U.hom p ⁻¹' Set.range a.left :=
  range_change p ((Scheme.Etale.forget X).map a)

lemma agreement_map {G : Sh Y A} {p : Y ⟶ X} (a : F ⟶ (direct A d p).obj G) :
    pullback.fst U.hom p ⁻¹ᵁ agreement F x y ≤
      agreement G (U := (change p).obj U) (a.hom.app (op U) x) (a.hom.app (op U) y) := by
  rintro u ⟨V,f,hu,e⟩
  refine ⟨_, (change p).map f, (change_range p f).symm ▸ hu, ?_⟩
  have nat := fun z ↦ ConcreteCategory.congr_hom (a.hom.naturality f.op) z
  simp only [ConcreteCategory.comp_apply] at nat
  exact (nat x).symm.trans ((congrArg (fun z ↦ a.hom.app (op V) z) e).trans (nat y))

lemma agreement_restrict {V : X.Etale} (a : V ⟶ U) :
    a.left ⁻¹ᵁ agreement F x y ≤
      agreement F (U := V) (F.obj.map a.op x) (F.obj.map a.op y) := by
  rintro u ⟨W,f,⟨w,hw⟩,e⟩
  have sq := ((IsPullback.of_hasPullback f a).map (Scheme.Etale.forget X)).map (Over.forget X)
  obtain ⟨z,_,hz⟩ := Scheme.exists_preimage_of_isPullback sq w u hw
  refine ⟨_,pullback.snd f a,⟨z,hz⟩,?_⟩
  have E := congrArg (fun b ↦ F.obj.map (pullback.fst f a).op b) e
  simpa only [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp,
    pullback.condition] using E
end

/-! ### Compactness and monotonicity of the agreement loci -/

lemma eventual_top {I : Type u} [Category.{u} I] [IsCofiltered I] (D : I ⥤ Scheme.{u})
    [∀ {i j} (a : i ⟶ j), IsAffineHom (D.map a)] [∀ i, CompactSpace (D.obj i)]
    (c : Cone D) (hc : IsLimit c) (W : ∀ i, (D.obj i).Opens)
    (hm : ∀ {i j} (a : j ⟶ i), D.map a ⁻¹ᵁ W i ≤ W j)
    (h : ∀ x : c.pt, ∃ i, c.π.app i x ∈ W i) : ∃ j, W j = ⊤ := by
  classical
  have := Scheme.compactSpace_of_isLimit D c hc
  obtain ⟨s,hs⟩ := (isCompact_univ (X := c.pt)).elim_finite_subcover
    (fun i ↦ (c.π.app i ⁻¹ᵁ W i).carrier)
    (fun i ↦ (c.π.app i ⁻¹ᵁ W i).isOpen)
    (by intro x _; obtain ⟨i,hi⟩ := h x; exact Set.mem_iUnion.mpr ⟨i,hi⟩)
  obtain ⟨k,f⟩ := IsCofiltered.inf_objs_exists s
  have hk : c.π.app k ⁻¹ᵁ W k = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨i,hi,hx⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
    apply hm (f hi).some
    change D.map _ (c.π.app k x) ∈ W i
    rw [← Scheme.Hom.comp_apply,c.w]
    exact hx
  obtain ⟨j,a,ha⟩ := exists_map_eq_top D c hc _ hk
  exact ⟨j,top_unique (ha.ge.trans (hm a))⟩

lemma cmp_projection {X Y Z : Scheme.{u}} {p : X ⟶ Y} {q : Y ⟶ Z} {r : X ⟶ Z}
    (h : r = p ≫ q) (U : Z.Etale) :
    ((cmp h).app U).left ≫ pullback.fst (pullback.snd U.hom q) p =
      pullback.lift (pullback.fst U.hom r) (pullback.snd U.hom r ≫ p)
        (by rw [Category.assoc,← h,pullback.condition]) := by
  subst r
  apply pullback.hom_ext <;> simp [cmp]

section
variable {A : Type (u+1)} [Category.{u} A]
    {FA : A → A → Type u} {CA : A → Type u}
    [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory.{u} A FA]
    {X Y : Scheme.{u}} {d : continuousChange.{u}}

variable [HasColimitsOfSize.{u,u} A] {I : Type u} [Category.{u} I] {D : I ⥤ Scheme.{u}} (S : System D A d)
  {i : I} (U : (D.obj i).Etale) (x y : ToType ((S.F i).obj.obj (op U)))

abbrev forgetU {T : Scheme.{u}} (V : T.Etale) := (Scheme.Etale.forget T).obj V

def stageOpen (j : Over i) : ((stages D (forgetU U)).obj j).Opens :=
  agreement (S.F j.left) (U := (change (D.map j.hom)).obj U)
    ((S.tr j.hom).hom.app (op U) x) ((S.tr j.hom).hom.app (op U) y)

lemma stageOpen_mono {j k : Over i} (a : k ⟶ j) :
    (stages D (forgetU U)).map a ⁻¹ᵁ stageOpen S U x y j ≤ stageOpen S U x y k := by
  have h : D.map k.hom = D.map a.left ≫ D.map j.hom := by rw [← D.map_comp, Over.w]
  have e : S.tr k.hom = S.tr j.hom ≫ push (S.tr a.left) _ _ h := by
    have aux (b : k.left ⟶ i) (hb : b = a.left ≫ j.hom) :
        S.tr b = S.tr j.hom ≫ push (S.tr a.left) _ _
          (show D.map b = _ by rw [hb,D.map_comp]) := by
      subst b
      exact S.comp _ _
    exact aux k.hom (Over.w a).symm
  have eq (z : ToType ((S.F i).obj.obj (op U))) :
      (S.tr k.hom).hom.app (op U) z =
        (S.F k.left).obj.map ((cmp h).app U).op
          ((S.tr a.left).hom.app (op ((change (D.map j.hom)).obj U))
            ((S.tr j.hom).hom.app (op U) z)) := by
    rw [e]
    change (ConcreteCategory.hom ((S.tr j.hom).hom.app (op U) ≫
      (push (S.tr a.left) _ _ h).hom.app (op U))) z = _
    rw [push_app,ConcreteCategory.comp_apply,ConcreteCategory.comp_apply]
    rfl
  unfold stageOpen
  rw [eq x,eq y]
  have H := agreement_map (S.F j.left) (U := (change (D.map j.hom)).obj U)
    ((S.tr j.hom).hom.app (op U) x) ((S.tr j.hom).hom.app (op U) y) (S.tr a.left)
  intro u hu
  apply agreement_restrict _ _ _ ((cmp h).app U)
  apply H
  have E : pullback.fst (pullback.snd U.hom (D.map j.hom)) (D.map a.left)
      (((cmp h).app U).left u) = (stages D (forgetU U)).map a u := by
    exact congrArg (fun g ↦ g u) (cmp_projection h U)
  exact (congrArg (fun z ↦ z ∈ stageOpen S U x y j) E).mpr hu
end

/-! ### Evaluation of germs along pullback -/

section
variable {Ω : Type u} [Field Ω] [IsSepClosed Ω] {X Y Z : Scheme.{u}}
    {s : Point X Ω} {t : Point Y Ω} {v : Point Z Ω}
    {p : X ⟶ Y} {q : Y ⟶ Z} {r : X ⟶ Z}

lemma pt_cover (U : X.Etale) (u : U.left) :
    ∃ (Ω : Type u) (_ : Field Ω) (_ : IsSepClosed Ω) (s : Point X Ω)
      (x : (pt s).fiber.obj U), x.left (default : Spec (.of Ω)) = u := by
  let K := SeparableClosure (X.residueField (U.hom u))
  let a : Point X K := (Scheme.SpecToEquivOfField K _).symm
    ⟨U.hom u,CommRingCat.ofHom (algebraMap (X.residueField (U.hom u)) K)⟩
  have ha : a default = U.hom u := by simp [a]
  obtain ⟨x,hx⟩ := Scheme.pointSmallEtaleFiberObjToPreimage_surjective a ha U ⟨u,rfl⟩
  exact ⟨K,_,_,a,x, congrArg Subtype.val hx⟩

lemma lift_fst (h : t = s ≫ p) (U : Y.Etale) (x : (pt t).fiber.obj U) :
    ((liftIso h).hom.app U x).left ≫ pullback.fst U.hom p = x.left := by
  subst t
  exact pullback.lift_fst _ _ _

lemma lift_proj (h : r = p ≫ q) (w : t = s ≫ p) (z : v = t ≫ q) (e : v = s ≫ r)
    (U : Z.Etale) (x : (pt v).fiber.obj U) :
    ((liftIso e).hom.app U x).left ≫ ((cmp h).app U).left ≫
        pullback.fst (pullback.snd U.hom q) p = ((liftIso z).hom.app U x).left := by
  rw [← Category.assoc]
  have E := congrArg (fun b ↦ b.left) (lift_comp h w z e U x)
  exact (congrArg (fun a ↦ a ≫ pullback.fst (pullback.snd U.hom q) p) E).trans
    (lift_fst w _ _)
end
section
variable {A : Type (u+1)} [Category.{u} A]
    {FA : A → A → Type u} {CA : A → Type u}
    [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory.{u} A FA]
    {X Y : Scheme.{u}} {d : continuousChange.{u}}

variable [HasColimitsOfSize.{u,u} A] [PreservesFilteredColimits (forget A)]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω]

lemma germ_agree (F : Sh X A) (s : Point X Ω) (U : X.Etale) (u : (pt s).fiber.obj U)
    (x y : ToType (F.obj.obj (op U)))
    (e : (pt s).toPresheafFiber U u F.obj x = (pt s).toPresheafFiber U u F.obj y) :
    u.left (default : Spec (.of Ω)) ∈ agreement F x y := by
  obtain ⟨V,f,v,rfl,h⟩ := ((pt s).toPresheafFiber_eq_iff' (P := F.obj) U u x y).mp e
  exact ⟨V,f,⟨v.left (default : Spec (.of Ω)),rfl⟩,h⟩

lemma germ_eval {F : Sh X A} {G : Sh Y A} {p : Y ⟶ X}
    (a : F ⟶ (direct A d p).obj G) {t : Point X Ω} {s : Point Y Ω}
    (h : t = s ≫ p) (U : X.Etale) (u : (pt t).fiber.obj U)
    (x : ToType (F.obj.obj (op U))) :
    onStalk a h ((pt t).toPresheafFiber U u F.obj x) =
      (pt s).toPresheafFiber _ ((liftIso h).hom.app U u) G.obj (a.hom.app (op U) x) := by
  simpa only [ConcreteCategory.comp_apply] using! ConcreteCategory.congr_hom (germ_onStalk a h U u) x
end

/-! ### Eventual equality of sections and representation of germs -/

section
variable {A : Type (u+1)} [Category.{u} A]
    {FA : A → A → Type u} {CA : A → Type u}
    [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory.{u} A FA]
    {X Y : Scheme.{u}} {d : continuousChange.{u}}

variable [HasColimitsOfSize.{u,u} A] [HasLimitsOfSize.{u,u} A]
    [PreservesFilteredColimits (forget A)]
    {I : Type u} [Category.{u} I] [IsCofiltered I] {D : I ⥤ Scheme.{u}}
    (S : System D A d) (c : Cone D) {G : Sh c.pt A} (l : Legs S c G)
    (hl : ColimitSheaf S c l)
include hl

lemma germ_eventual {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Point c.pt Ω)
    (i : I) (x y : ToType (stalk (s ≫ c.π.app i) (S.F i)))
    (e : onStalk (l i) (s := s) rfl x = onStalk (l i) (s := s) rfl y) :
    ∃ (j : I) (a : j ⟶ i), onStalk (S.tr a) (pt_w c s a) x =
      onStalk (S.tr a) (pt_w c s a) y := by
  obtain ⟨j,a,ha⟩ := ((stalkColimit S c s l hl).eq_iff' (i := op i) x y).mp e
  exact ⟨j.unop,a.unop,ha⟩

lemma germ_exists {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Point c.pt Ω)
    (x : ToType (stalk s G)) :
    ∃ (i : I) (U : (D.obj i).Etale) (u : (pt (s ≫ c.π.app i)).fiber.obj U)
      (y : ToType ((S.F i).obj.obj (op U))),
      (pt s).toPresheafFiber _ ((liftIso (p := c.π.app i) (s := s) rfl).hom.app U u)
        G.obj ((l i).hom.app (op U) y) = x := by
  obtain ⟨j,z,hz⟩ := Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves (forget A) (stalkColimit S c s l hl)) x
  obtain ⟨U,u,y,hy⟩ := (pt (s ≫ c.π.app j.unop)).toPresheafFiber_jointly_surjective
    (P := (S.F j.unop).obj) z
  refine ⟨j.unop,U,u,y,?_⟩
  erw [← germ_eval (l j.unop) (s := s) rfl U u y, hy]
  exact hz

lemma stageOpen_cover {i : I} (U : (D.obj i).Etale)
    (x y : ToType ((S.F i).obj.obj (op U)))
    (e : (l i).hom.app (op U) x = (l i).hom.app (op U) y)
    (z : (stageCone D c (forgetU U)).pt) :
    ∃ j : Over i, (stageCone D c (forgetU U)).π.app j z ∈ stageOpen S U x y j := by
  obtain ⟨Ω,_,_,s,w,hw⟩ := pt_cover ((change (c.π.app i)).obj U) z
  obtain ⟨v,rfl⟩ := (asIso ((liftIso (p := c.π.app i) (s := s) rfl).hom.app U)).toEquiv.surjective w
  let g := (pt (s ≫ c.π.app i)).toPresheafFiber U v (S.F i).obj
  obtain ⟨j,a,ha⟩ := germ_eventual S c l hl s i (g x) (g y) (by
    unfold g
    erw [germ_eval, germ_eval, e]; rfl)
  unfold g at ha
  rw [germ_eval,germ_eval] at ha
  let k : Over i := Over.mk a
  refine ⟨k,?_⟩
  have he := lift_proj (c.w a).symm (s := s) rfl (pt_w c s a) rfl U v
  rw [cmp_projection] at he
  have eq : (stageCone D c (forgetU U)).π.app k z =
      ((liftIso (pt_w c s a)).hom.app U v).left (default : Spec (.of Ω)) := by
    rw [← hw]
    exact congrArg (fun f ↦ f (default : Spec (.of Ω))) he
  rw [eq]
  exact germ_agree (S.F j) (s ≫ c.π.app j) _ _ _ _ ha

variable [∀ {i j} (a : i ⟶ j), IsAffineHom (D.map a)]
    [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)]
    [(forget A).IsCorepresentable] (hc : IsLimit c)
include hc
lemma eventual_section {i : I} (U : (D.obj i).Etale) (hu : qcqs _ U)
    (x y : ToType ((S.F i).obj.obj (op U)))
    (e : (l i).hom.app (op U) x = (l i).hom.app (op U) y) :
    ∃ (j : I) (a : j ⟶ i),
      (S.tr a).hom.app (op U) x = (S.tr a).hom.app (op U) y := by
  have : QuasiCompact (forgetU U).hom := ((good_iff U).mpr hu).1.1
  obtain ⟨j,hj⟩ := eventual_top (stages D (forgetU U)) (stageCone D c (forgetU U))
    (stageLimit D c _ hc) (stageOpen S U x y) (fun a ↦ stageOpen_mono S U x y a)
    (stageOpen_cover S c l hl U x y e)
  exact ⟨j.left,j.hom,eq_of_agreement (S.F j.left) (U := (change (D.map j.hom)).obj U) _ _ hj⟩

lemma step_eventual {i : I} (U : (D.obj i).Etale) (hu : qcqs _ U)
    (j : Over i) (x y : ToType (value S U j))
    (e : leg S c U l j x = leg S c U l j y) :
    ∃ (k : Over i) (a : k ⟶ j), step S U a x = step S U a y := by
  unfold leg at e
  simp only [ConcreteCategory.comp_apply] at e
  have H := (ConcreteCategory.bijective_of_isIso (G.obj.map
    ((cmp (c.w j.hom).symm).app U).op)).injective e
  obtain ⟨k,a,ha⟩ := eventual_section S c l hl hc _ (qcqs_change _ hu) x y H
  refine ⟨Over.mk (a ≫ j.hom),Over.homMk a rfl,?_⟩
  unfold step
  simp only [ConcreteCategory.comp_apply]
  exact congrArg (fun z ↦ (S.F k).obj.map ((cmp (D.map_comp a j.hom)).app U).op z) ha
end

/-! ### Gluing after simultaneous refinement of the overlaps -/

section
variable {A : Type (u+1)} [Category.{u} A]
    {FA : A → A → Type u} {CA : A → Type u}
    [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory.{u} A FA]
    {X Y : Scheme.{u}} {d : continuousChange.{u}}

abbrev Sec (F : Sh X A) (U : X.Etale) := ToType (F.obj.obj (op U))
abbrev res (F : Sh X A) {U V : X.Etale} (f : V ⟶ U) (x : Sec F U) : Sec F V :=
  F.obj.map f.op x
abbrev act {F H : Sh X A} (a : F ⟶ H) (U : X.Etale) (x : Sec F U) : Sec H U :=
  a.hom.app (op U) x

lemma act_comp {F H K : Sh X A} (a : F ⟶ H) (b : H ⟶ K) (U : X.Etale) (x : Sec F U) :
    act (a ≫ b) U x = act b U (act a U x) :=
  ConcreteCategory.comp_apply (a.hom.app (op U)) (b.hom.app (op U)) x

lemma act_res {F H : Sh X A} (a : F ⟶ H) {U V : X.Etale} (f : V ⟶ U) (x : Sec F U) :
    act a V (res F f x) = res H f (act a U x) := by
  simpa only [ConcreteCategory.comp_apply] using! ConcreteCategory.congr_hom (a.hom.naturality f.op) x

lemma res_comp (F : Sh X A) {U V W : X.Etale} (f : V ⟶ U) (g : W ⟶ V) (x : Sec F U) :
    res F g (res F f x) = res F (g ≫ f) x := by
  simp only [res,op_comp,Functor.map_comp,ConcreteCategory.comp_apply]

lemma glue_sections [(forget A).IsCorepresentable] {F H : Sh X A} (a : F ⟶ H)
    {U : X.Etale} {J : Type u} {V : J → X.Etale} (f : ∀ j, V j ⟶ U)
    (hf : (⋃ j, Set.range (f j).left) = Set.univ) (x : Sec H U) (y : ∀ j, Sec F (V j))
    (hy : ∀ j, act a (V j) (y j) = res H (f j) x)
    (he : ∀ i j, res F (pullback.fst (f i) (f j)) (y i) =
      res F (pullback.snd (f i) (f j)) (y j)) : ∃ z : Sec F U, act a U z = x := by
  have h := (isSheaf_iff_isSheaf_of_type _ _).mp
    ((sheafCompose X.smallEtaleTopology (forget A)).obj F).property _
    ((Scheme.ofArrows_mem_smallEtaleTopology_iff f).mpr hf)
  rw [Sieve.ofArrows,← Presieve.isSheafFor_iff_generate,
    Presieve.isSheafFor_arrows_iff_pullbacks] at h
  obtain ⟨z,hz,_⟩ := h y he
  refine ⟨z, eq_of_agreement H _ _ (top_unique ?_)⟩
  intro u _
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp (hf.symm ▸ Set.mem_univ u : u ∈ ⋃ j, Set.range (f j).left)
  exact ⟨V j,f j,hj,(act_res a (f j) z).symm.trans
    ((congrArg (act a (V j)) (hz j)).trans (hy j))⟩

variable [HasColimitsOfSize.{u,u} A] [HasLimitsOfSize.{u,u} A]
    [PreservesFilteredColimits (forget A)]
    {I : Type u} [Category.{u} I] [IsCofiltered I] {D : I ⥤ Scheme.{u}}
    (S : System D A d) (c : Cone D) {G : Sh c.pt A} (l : Legs S c G)
    (hl : ColimitSheaf S c l)
include hl

variable [∀ {i j} (a : i ⟶ j), IsAffineHom (D.map a)]
    [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)]
    [(forget A).IsCorepresentable] (hc : IsLimit c)
include hc

lemma simultaneous_eq {i : I} {J : Type u} [Finite J] (V : J → (D.obj i).Etale)
    (hv : ∀ j, qcqs _ (V j)) (x y : ∀ j, Sec (S.F i) (V j))
    (he : ∀ j, act (l i) (V j) (x j) = act (l i) (V j) (y j)) :
    ∃ (k : I) (a : k ⟶ i), ∀ j, act (S.tr a) (V j) (x j) = act (S.tr a) (V j) (y j) := by
  classical
  choose k a h using fun j ↦ eventual_section S c l hl hc (V j) (hv j) (x j) (y j) (he j)
  obtain ⟨m,p,b,hb⟩ := IsCofiltered.wideCospan a
  refine ⟨m,p,fun j ↦ ?_⟩
  have e : act (S.tr (a j)) (V j) (x j) = act (S.tr (a j)) (V j) (y j) := h j
  rw [← hb j,S.comp]
  simp only [act_comp,e]

lemma glue_later {i : I} {U : (D.obj i).Etale} (hu : qcqs _ U)
    {J : Type u} [Finite J] {V : J → (D.obj i).Etale} (hv : ∀ j, qcqs _ (V j))
    (f : ∀ j, V j ⟶ U) (hf : (⋃ j, Set.range (f j).left) = Set.univ)
    (x : Sec ((direct A d (c.π.app i)).obj G) U) (y : ∀ j, Sec (S.F i) (V j))
    (hy : ∀ j, act (l i) (V j) (y j) = res _ (f j) x) :
    ∃ (k : I) (a : k ⟶ i) (z : Sec ((direct A d (D.map a)).obj (S.F k)) U),
      act (push (l k) _ _ (c.w a).symm) U z = x := by
  let W (p : J × J) := pullback (f p.1) (f p.2)
  have hw (p : J × J) : qcqs _ (W p) :=
    EtaBasis.qcPullbacks _ ⟨_,hv p.1⟩ ⟨_,hv p.2⟩ ⟨_,hu⟩ ⟨f p.1⟩ ⟨f p.2⟩
  obtain ⟨k,a,ha⟩ := simultaneous_eq S c l hl hc W hw
    (fun p ↦ res _ (pullback.fst (f p.1) (f p.2)) (y p.1))
    (fun p ↦ res _ (pullback.snd (f p.1) (f p.2)) (y p.2)) (by
      intro p
      rw [act_res,act_res,hy,hy,res_comp,res_comp,pullback.condition])
  refine ⟨k,a,glue_sections (push (l k) _ _ (c.w a).symm) f hf x
    (fun j ↦ act (S.tr a) _ (y j)) (fun j ↦ ?_) (fun m n ↦ ?_)⟩
  · rw [← act_comp]
    exact (congrArg (fun b ↦ act b (V j) (y j)) (hl.1 a).symm).trans (hy j)
  · rw [← act_res,← act_res]
    exact ha (m,n)
end

/-! ### Transport along composites of base changes -/

section
variable {A : Type (u+1)} [Category.{u} A]
    {FA : A → A → Type u} {CA : A → Type u}
    [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory.{u} A FA]
    {X Y : Scheme.{u}} {d : continuousChange.{u}}

variable {I : Type u} [Category.{u} I] {D : I ⥤ Scheme.{u}} (S : System D A d)
    (c : Cone D) {G : Sh c.pt A} (l : Legs S c G)
    {i j k : I}


abbrev dst (d : continuousChange.{u}) (c : Cone D) (G : Sh c.pt A) (i : I) :=
  (direct A d (c.π.app i)).obj G

abbrev descentIso (d : continuousChange.{u}) (c : Cone D) (G : Sh c.pt A) (a : j ⟶ i) :
    (direct A d (D.map a)).obj (dst d c G j) ≅ dst d c G i :=
  (directComp A d _ _ _ (c.w a).symm).app G

abbrev up (d : continuousChange.{u}) (c : Cone D) (G : Sh c.pt A)
    (a : j ⟶ i) (U : (D.obj i).Etale) (x : Sec (dst d c G i) U) :
    Sec (dst d c G j) ((change (D.map a)).obj U) :=
  act (descentIso d c G a).inv U x

lemma up_down (a : j ⟶ i) (U : (D.obj i).Etale) (x : Sec (dst d c G i) U) :
    act (descentIso d c G a).hom U (up d c G a U x) = x := by
  unfold up
  rw [← act_comp,Iso.inv_hom_id]
  exact ConcreteCategory.id_apply _

lemma down_inj (a : j ⟶ i) (U : (D.obj i).Etale) :
    Function.Injective (act (descentIso d c G a).hom U) :=
  (ConcreteCategory.bijective_of_isIso ((descentIso d c G a).hom.hom.app (op U))).injective

lemma up_act (hl : Compatible S c l) (a : j ⟶ i) (U : (D.obj i).Etale) (x : Sec (S.F i) U) :
    up d c G a U (act (l i) U x) =
      act (l j) _ (act (S.tr a) U x) := by
  apply down_inj (G := G) (d := d) c a U
  rw [up_down,hl a,act_comp,act_comp]
  rfl

lemma up_res (a : j ⟶ i) {U V : (D.obj i).Etale} (f : V ⟶ U) (x : Sec (dst d c G i) U) :
    up d c G a V (res _ f x) =
      res (dst d c G j) ((change (D.map a)).map f) (up d c G a U x) :=
  act_res (descentIso d c G a).inv f x

lemma up_comp [HasColimitsOfSize.{u,u} A] (a : j ⟶ i) (b : k ⟶ j)
    (r : k ⟶ i) (hr : r = b ≫ a) (U : (D.obj i).Etale) (x : Sec (dst d c G i) U) :
    res (dst d c G k) ((cmp (show D.map r = D.map b ≫ D.map a by rw [hr,D.map_comp])).app U)
      (up d c G b _ (up d c G a U x)) = up d c G r U x := by
  have h : D.map r = D.map b ≫ D.map a := by rw [hr,D.map_comp]
  have E := EtaImages.compApp A d (c.π.app k) (D.map b) (D.map a) G
    (c.π.app j) (D.map r) (c.π.app i) (c.w b).symm h (c.w r).symm
  let z := up d c G b _ (up d c G a U x)
  have e := congrArg (fun t ↦ act t U z) E
  rw [act_comp,act_comp] at e
  apply down_inj (G := G) (d := d) c r U
  rw [up_down]
  have hh : act ((directComp A d _ _ _ h).hom.app (dst d c G k)) U z =
      res (dst d c G k) ((cmp h).app U) z := by
    simp only [directComp,Functor.sheafPushforwardContinuousComp',
      Functor.sheafPushforwardContinuousComp,Iso.trans_hom,Iso.refl_hom,NatTrans.id_app,Category.id_comp]
    rfl
  erw [← hh,← e]
  change act (descentIso d c G a).hom U
    (act (descentIso d c G b).hom ((change (D.map a)).obj U) z) = _
  unfold z
  rw [up_down,up_down]

lemma up_as_res (a : j ⟶ i) (U : (D.obj i).Etale) (x : Sec (dst d c G i) U) :
    up d c G a U x = res G (inv ((cmp (c.w a).symm).app U)) x := by
  apply down_inj (G := G) (d := d) c a U
  rw [up_down]
  have h (y : Sec (dst d c G j) ((change (D.map a)).obj U)) :
      act ((directComp A d _ _ _ (c.w a).symm).hom.app G) U y = res G ((cmp (c.w a).symm).app U) y := by
    simp only [directComp,Functor.sheafPushforwardContinuousComp',
      Functor.sheafPushforwardContinuousComp,Iso.trans_hom,Iso.refl_hom,Category.id_comp]
    rfl
  erw [h]
  rw [res_comp, IsIso.hom_inv_id]
  simp [res]
end

/-! ### Local sections which lift from a stage -/

section
variable {A : Type (u+1)} [Category.{u} A]
    {FA : A → A → Type u} {CA : A → Type u}
    [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory.{u} A FA]
    {X Y : Scheme.{u}} {d : continuousChange.{u}}

variable {I : Type u} [Category.{u} I] {D : I ⥤ Scheme.{u}} (S : System D A d)
    (c : Cone D) {G : Sh c.pt A} (l : Legs S c G)
    {i j k : I}

def localRange {F H : Sh X A} (a : F ⟶ H) (U : X.Etale) (x : Sec H U) : U.left.Opens where
  carrier := {u | ∃ (V : X.Etale) (_ : qcqs X V) (f : V ⟶ U) (y : Sec F V),
    u ∈ Set.range f.left ∧ act a V y = res H f x}
  is_open' := by
    rw [isOpen_iff_forall_mem_open]
    rintro u ⟨V,hV,f,y,hu,e⟩
    exact ⟨_, fun _ h ↦ ⟨V,hV,f,y,h,e⟩, f.left.isOpenMap.isOpen_range,hu⟩

lemma localRange_res [CompactSpace X] [QuasiSeparatedSpace X] {F H : Sh X A} (a : F ⟶ H)
    {U V : X.Etale} (hu : qcqs _ U) (hv : qcqs _ V) (f : V ⟶ U) (x : Sec H U) :
    f.left ⁻¹ᵁ localRange a U x ≤ localRange a V (res H f x) := by
  rintro z ⟨W,hw,g,y,⟨w,he⟩,e⟩
  have sq := ((IsPullback.of_hasPullback g f).map (Scheme.Etale.forget X)).map (Over.forget X)
  obtain ⟨b,_,hb⟩ := Scheme.exists_preimage_of_isPullback sq w z he
  refine ⟨_,EtaBasis.qcPullbacks _ ⟨_,hw⟩ ⟨_,hv⟩ ⟨_,hu⟩ ⟨g⟩ ⟨f⟩,
    pullback.snd g f,res F (pullback.fst g f) y,⟨b,hb⟩,?_⟩
  rw [act_res,e,res_comp,res_comp,pullback.condition]

variable [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)]
    [HasColimitsOfSize.{u,u} A]

lemma localRange_up (hl : Compatible S c l) (a : j ⟶ i) (U : (D.obj i).Etale)
    (x : Sec (dst d c G i) U) :
    pullback.fst U.hom (D.map a) ⁻¹ᵁ localRange (l i) U x ≤
      localRange (l j) ((change (D.map a)).obj U) (up d c G a U x) := by
  rintro z ⟨V,hv,f,y,hz,e⟩
  refine ⟨_,qcqs_change (D.map a) hv,(change (D.map a)).map f,act (S.tr a) V y,
    (change_range _ _).symm ▸ hz,?_⟩
  rw [← up_act S c l hl, e,up_res]

def liftOpen (U : (D.obj i).Etale) (x : Sec (dst d c G i) U) (j : Over i) :
    ((stages D (forgetU U)).obj j).Opens :=
  localRange (l j.left) ((change (D.map j.hom)).obj U) (up d c G j.hom U x)

lemma liftOpen_mono (hl : Compatible S c l) (U : (D.obj i).Etale) (hu : qcqs _ U)
    (x : Sec (dst d c G i) U) {j k : Over i} (a : k ⟶ j) :
    (stages D (forgetU U)).map a ⁻¹ᵁ liftOpen S c l U x j ≤ liftOpen S c l U x k := by
  have h : D.map k.hom = D.map a.left ≫ D.map j.hom := by rw [← D.map_comp,Over.w]
  unfold liftOpen
  rw [← up_comp c j.hom a.left k.hom (Over.w a).symm U x]
  intro u hu'
  apply localRange_res (l k.left) (qcqs_change _ (qcqs_change _ hu))
    (qcqs_change _ hu) ((cmp h).app U)
  apply localRange_up S c l hl
  have E : pullback.fst (pullback.snd U.hom (D.map j.hom)) (D.map a.left)
      (((cmp h).app U).left u) = (stages D (forgetU U)).map a u :=
    congrArg (fun g ↦ g u) (cmp_projection h U)
  exact (congrArg (fun z ↦ z ∈ liftOpen S c l U x j) E).mpr hu'

variable [HasLimitsOfSize.{u,u} A] [PreservesFilteredColimits (forget A)]
    [IsCofiltered I] [∀ {i j} (a : i ⟶ j), IsAffineHom (D.map a)]
    [(forget A).IsCorepresentable] (hc : IsLimit c) (hl : ColimitSheaf S c l)
include hc hl
lemma lift_of_top (U : (D.obj i).Etale) (hu : qcqs _ U) (x : Sec (dst d c G i) U)
    (ht : localRange (l i) U x = ⊤) :
    ∃ (k : I) (a : k ⟶ i) (z : Sec (S.F k) ((change (D.map a)).obj U)),
      act (l k) _ z = up d c G a U x := by
  classical
  have h (u : U.left) : ∃ (V : (D.obj i).Etale) (_ : qcqs _ V) (f : V ⟶ U)
      (y : Sec (S.F i) V), u ∈ Set.range f.left ∧ act (l i) V y = res _ f x := by
    change u ∈ localRange (l i) U x
    rw [ht]
    trivial
  choose V hv f y hy e using h
  have : CompactSpace U.left := hu.1
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover (fun u ↦ Set.range (f u).left)
    (fun u ↦ (f u).left.isOpenMap.isOpen_range) (by
      intro u _
      exact Set.mem_iUnion.mpr ⟨u,hy u⟩)
  have cov : (⋃ u : s, Set.range (f u).left) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro u
    obtain ⟨v,hv',h⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ u))
    exact Set.mem_iUnion.mpr ⟨⟨v,hv'⟩,h⟩
  obtain ⟨k,a,z,hz⟩ := glue_later S c l hl hc hu (fun u : s ↦ hv u)
    (fun u ↦ f u) cov x (fun u ↦ y u) (fun u ↦ e u)
  refine ⟨k,a,z,down_inj (G := G) (d := d) c a U ?_⟩
  rw [up_down]
  unfold push at hz
  rw [act_comp] at hz
  exact hz

lemma lift_of_cover (U : (D.obj i).Etale) (hu : qcqs _ U) (x : Sec (dst d c G i) U)
    (h : ∀ z : (stageCone D c (forgetU U)).pt, ∃ j : Over i,
      (stageCone D c (forgetU U)).π.app j z ∈ liftOpen S c l U x j) :
    ∃ (j : Over i) (y : ToType (value S U j)), x = leg S c U l j y := by
  have : QuasiCompact (forgetU U).hom := ((good_iff U).mpr hu).1.1
  obtain ⟨j,hj⟩ := eventual_top (stages D (forgetU U)) (stageCone D c (forgetU U))
    (stageLimit D c _ hc) (liftOpen S c l U x) (fun a ↦ liftOpen_mono S c l hl.1 U hu x a) h
  obtain ⟨k,a,y,hy⟩ := lift_of_top S c l hc hl _ (qcqs_change _ hu) (up d c G j.hom U x) hj
  let r := a ≫ j.hom
  let f := (cmp (D.map_comp a j.hom)).app U
  refine ⟨Over.mk r,res _ f y,?_⟩
  have e : act (l k) _ (res _ f y) = up d c G r U x := by
    erw [act_res,hy]
    exact up_comp c j.hom a r rfl U x
  have hh := congrArg (act (descentIso d c G r).hom U) e
  rw [up_down] at hh
  have hh' : act (push (l k) _ _ (c.w r).symm) U (res (S.F k) f y) = x := by
    unfold push
    rw [act_comp]
    exact hh
  unfold act at hh'
  rw [push_app] at hh'
  exact hh'.symm
end

/-! ### Representing a germ equality on a common neighbourhood -/

section
variable {A : Type (u+1)} [Category.{u} A]
    {FA : A → A → Type u} {CA : A → Type u}
    [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory.{u} A FA]
    {X Y : Scheme.{u}} {d : continuousChange.{u}}

lemma affine_at (U : X.Etale) (u : U.left) :
    ∃ (V : X.Etale) (f : V ⟶ U), qcqs X V ∧ u ∈ Set.range f.left := by
  obtain ⟨R,j,hj,h,_⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (x := u) (U := ⊤) (by simp)
  have : Etale U.hom := U.prop
  let V : X.Etale := MorphismProperty.Over.mk ⊤ (j ≫ U.hom) (by infer_instance)
  exact ⟨V,MorphismProperty.Over.homMk j rfl trivial,
    ⟨inferInstanceAs (CompactSpace (Spec R)),inferInstanceAs (QuasiSeparatedSpace (Spec R))⟩,h⟩

lemma germ_span [HasColimitsOfSize.{u,u} A] [PreservesFilteredColimits (forget A)]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Point X Ω)
    (F : Sh X A) (U V : X.Etale) (u : (pt s).fiber.obj U) (v : (pt s).fiber.obj V)
    (x : Sec F U) (y : Sec F V)
    (h : (pt s).toPresheafFiber U u F.obj x = (pt s).toPresheafFiber V v F.obj y) :
    ∃ (W : X.Etale) (_ : qcqs _ W) (f : W ⟶ U) (g : W ⟶ V),
      u.left (default : Spec (.of Ω)) ∈ Set.range f.left ∧ res F f x = res F g y := by
  obtain ⟨k,a,b,e⟩ := ((pt s).isColimitPresheafFiberCocone F.obj |>.eq_iff _
    (i := op ((pt s).fiber.elementsMk U u)) (j := op ((pt s).fiber.elementsMk V v))
    (xi := x) (xj := y)).mp h
  let w := k.unop.2
  let z := w.left (default : Spec (.of Ω))
  obtain ⟨W,t,hw,⟨z',hz⟩⟩ := affine_at k.unop.1 z
  refine ⟨W,hw,t ≫ a.unop.1,t ≫ b.unop.1,⟨z',?_⟩,?_⟩
  · change a.unop.1.left (t.left z') = _
    rw [hz]
    exact congrArg (fun m ↦ m.left (default : Spec (.of Ω))) a.unop.2
  · rw [← res_comp,← res_comp]
    exact congrArg (res F t) e
end

section
variable {I : Type u} [Category.{u} I] [IsCofiltered I] {D : I ⥤ Scheme.{u}}
    [∀ {i j} (a : i ⟶ j), IsAffineHom (D.map a)]
    [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)]
    (c : Cone D) (hc : IsLimit c)

variable {i : I}

abbrev bc (a : Over i) (U : (D.obj i).Etale) := ((cmp (c.w a.hom).symm).app U)

lemma bc_stage (a : Over i) (U : (D.obj i).Etale) :
    (Scheme.Etale.forget _).map (bc c a U) = (stageIso D c (forgetU U) a).hom := by
  ext
  apply pullback.hom_ext
  · exact (cmp_projection (c.w a.hom).symm U).trans (stageIso_projection D c (forgetU U) a).symm
  · exact (Over.w ((Scheme.Etale.forget _).map (bc c a U))).trans
      (Over.w (stageIso D c (forgetU U) a).hom).symm

include hc in
lemma eventual_arrow {W U : (D.obj i).Etale} (hw : qcqs _ W)
    (f : (change (c.π.app i)).obj W ⟶ (change (c.π.app i)).obj U) :
    ∃ j : Over i, ∀ (k : Over i) (_ : k ⟶ j),
    ∃ g : (change (D.map k.hom)).obj W ⟶ (change (D.map k.hom)).obj U,
      bc c k W ≫ (change (c.π.app k.left)).map g = f ≫ bc c k U := by
  obtain ⟨j,b,hb⟩ := descendArrow D c hc W U hw f
  refine ⟨j,fun k a ↦ ?_⟩
  obtain ⟨g,hg⟩ := refineMap D c (X := forgetU W) (Y := forgetU U) a
    ((Scheme.Etale.forget _).map f) ((Scheme.Etale.forget _).map b) hb
  refine ⟨MorphismProperty.Over.homMk g.left (Over.w g) trivial,?_⟩
  apply (Scheme.Etale.forget _).map_injective
  rw [Functor.map_comp,Functor.map_comp,bc_stage,bc_stage]
  exact hg
end

/-! ### Transport of the lifting condition under refinement -/

section
variable {A : Type (u+1)} [Category.{u} A]
    {FA : A → A → Type u} {CA : A → Type u}
    [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory.{u} A FA]
    {X Y : Scheme.{u}} {d : continuousChange.{u}}

variable {I : Type u} [Category.{u} I] [IsCofiltered I] {D : I ⥤ Scheme.{u}}
    [∀ {i j} (a : i ⟶ j), IsAffineHom (D.map a)]
    [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)]
    (c : Cone D) (hc : IsLimit c)

variable (S : System D A d) {G : Sh c.pt A} (l : Legs S c G)
    {i : I}

def eventuallyLocal (U : (D.obj i).Etale) (x : Sec (dst d c G i) U)
    (z : ((change (c.π.app i)).obj U).left) :=
  ∃ j : Over i, (stageCone D c (forgetU U)).π.app j z ∈ liftOpen S c l U x j

lemma stage_trans (a : Over i) (b : Over a.left) (U : (D.obj i).Etale) :
    (stageCone D c (forgetU U)).π.app (Over.mk (b.hom ≫ a.hom)) ≫
        ((cmp (D.map_comp b.hom a.hom)).app U).left =
      (bc c a U).left ≫
        (stageCone D c (forgetU ((change (D.map a.hom)).obj U))).π.app b := by
  apply pullback.hom_ext
  · apply pullback.hom_ext <;> simp [stageCone,forgetU,bc,cmp,change]
  · simp [stageCone,forgetU,bc,cmp,change]

variable [HasColimitsOfSize.{u,u} A]
lemma eventuallyLocal_down (a : Over i) (U : (D.obj i).Etale) (hu : qcqs _ U)
    (x : Sec (dst d c G i) U) (z : ((change (c.π.app i)).obj U).left)
    (h : eventuallyLocal c S l ((change (D.map a.hom)).obj U)
      (up d c G a.hom U x) ((bc c a U).left z)) :
    eventuallyLocal c S l U x z := by
  obtain ⟨b,hb⟩ := h
  let k : Over i := Over.mk (b.hom ≫ a.hom)
  refine ⟨k,?_⟩
  unfold liftOpen
  erw [← up_comp c a.hom b.hom k.hom rfl U x]
  apply localRange_res _ (qcqs_change _ (qcqs_change _ hu)) (qcqs_change _ hu)
    ((cmp (D.map_comp b.hom a.hom)).app U)
  have e := congrArg (fun f ↦ f z) (stage_trans c a b U)
  exact (congrArg (fun u ↦ u ∈ liftOpen S c l _ (up d c G a.hom U x) b) e).mpr hb

lemma stage_naturality {W U : (D.obj i).Etale} (a : Over i)
    (f : (change (c.π.app i)).obj W ⟶ (change (c.π.app i)).obj U)
    (g : (change (D.map a.hom)).obj W ⟶ (change (D.map a.hom)).obj U)
    (e : bc c a W ≫ (change (c.π.app a.left)).map g = f ≫ bc c a U) :
    (stageCone D c (forgetU W)).π.app a ≫ g.left =
      f.left ≫ (stageCone D c (forgetU U)).π.app a := by
  have h := congrArg (fun b ↦ b.left ≫ pullback.fst (pullback.snd U.hom (D.map a.hom))
    (c.π.app a.left)) e
  change ((bc c a W).left ≫ ((change (c.π.app a.left)).map g).left) ≫ _ =
    (f.left ≫ (bc c a U).left) ≫ _ at h
  rw [Category.assoc, Category.assoc, show ((change (c.π.app a.left)).map g).left ≫
    pullback.fst (pullback.snd U.hom (D.map a.hom)) (c.π.app a.left) =
      pullback.fst (pullback.snd W.hom (D.map a.hom)) (c.π.app a.left) ≫ g.left
        from pullback.lift_fst _ _ _, ← Category.assoc] at h
  unfold bc at h
  rw [cmp_projection,cmp_projection] at h
  exact h
end

/-! ### Descent of the two neighbourhood maps to a common stage -/

section
variable {A : Type (u+1)} [Category.{u} A]
    {FA : A → A → Type u} {CA : A → Type u}
    [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory.{u} A FA]
    {X Y : Scheme.{u}} {d : continuousChange.{u}}

variable {I : Type u} [Category.{u} I] [IsCofiltered I] {D : I ⥤ Scheme.{u}}
    [∀ {i j} (a : i ⟶ j), IsAffineHom (D.map a)]
    [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)]
    (c : Cone D) (hc : IsLimit c)

variable (S : System D A d) {G : Sh c.pt A} (l : Legs S c G)
    {i : I} [HasColimitsOfSize.{u,u} A]

lemma res_iso_inj (F : Sh X A) {U V : X.Etale} (f : V ⟶ U) [IsIso f] :
    Function.Injective (res F f) :=
  (ConcreteCategory.bijective_of_isIso (F.obj.map f.op)).injective

lemma up_cancel (a : Over i) (U : (D.obj i).Etale) (x : Sec (dst d c G i) U) :
    res G (bc c a U) (up d c G a.hom U x) = x := by
  rw [up_as_res,res_comp]
  unfold bc
  rw [IsIso.hom_inv_id]
  simp [res]

lemma up_square {W U : (D.obj i).Etale} (a : Over i)
    (f : (change (c.π.app i)).obj W ⟶ (change (c.π.app i)).obj U)
    (g : (change (D.map a.hom)).obj W ⟶ (change (D.map a.hom)).obj U)
    (e : bc c a W ≫ (change (c.π.app a.left)).map g = f ≫ bc c a U)
    (x : Sec (dst d c G i) U) :
    res G (bc c a W) (res (dst d c G a.left) g (up d c G a.hom U x)) = res G f x := by
  change res G _ (res G ((change (c.π.app a.left)).map g) _) = _
  rw [res_comp,e,← res_comp,up_cancel]

include hc in
lemma model_span (hl : Compatible S c l)
    {W U V : (D.obj i).Etale} (hw : qcqs _ W)
    (f : (change (c.π.app i)).obj W ⟶ (change (c.π.app i)).obj U)
    (g : (change (c.π.app i)).obj W ⟶ (change (c.π.app i)).obj V)
    (x : Sec (dst d c G i) U) (y : Sec (S.F i) V)
    (e : res G f x = res G g (act (l i) V y))
    (z : ((change (c.π.app i)).obj U).left) (hz : z ∈ Set.range f.left) :
    eventuallyLocal c S l U x z := by
  obtain ⟨j,hj⟩ := eventual_arrow c hc hw f
  obtain ⟨k,hk⟩ := eventual_arrow c hc hw g
  let a := IsCofiltered.min j k
  obtain ⟨b,hb⟩ := hj a (IsCofiltered.minToLeft _ _)
  obtain ⟨t,ht⟩ := hk a (IsCofiltered.minToRight _ _)
  obtain ⟨w,rfl⟩ := hz
  refine ⟨a,_,qcqs_change (D.map a.hom) hw,b,
    res (S.F a.left) t (act (S.tr a.hom) V y),⟨(stageCone D c (forgetU W)).π.app a w,?_⟩,?_⟩
  · exact congrArg (fun u ↦ u w) (stage_naturality c a f b hb)
  · rw [act_res]
    erw [← up_act S c l hl a.hom V y]
    apply res_iso_inj G (bc c a W)
    exact (up_square c (G := G) (d := d) a g t ht (act (l i) V y)).trans
      (e.symm.trans (up_square c (G := G) (d := d) a f b hb x).symm)

lemma res_rebase {W : c.pt.Etale} {U : (D.obj i).Etale} (a : Over i)
    (f : W ⟶ (change (c.π.app i)).obj U)
    (x : Sec (dst d c G i) U) :
    res G (f ≫ bc c a U) (up d c G a.hom U x) = res G f x := by
  rw [← res_comp, up_cancel]

lemma res_rebase_act {W : c.pt.Etale} {U : (D.obj i).Etale} (a : Over i)
    (hl : Compatible S c l) (f : W ⟶ (change (c.π.app i)).obj U) (y : Sec (S.F i) U) :
    res G (f ≫ bc c a U) (act (l a.left) _ (act (S.tr a.hom) U y)) =
      res G f (act (l i) U y) := by
  erw [← up_act S c l hl a.hom U y]
  exact res_rebase c (G := G) (d := d) a f _

include hc in
lemma arbitrary_span (hl : Compatible S c l) {j : I}
    {W : c.pt.Etale} {U : (D.obj i).Etale} {V : (D.obj j).Etale}
    (hw : qcqs _ W) (hu : qcqs _ U)
    (f : W ⟶ (change (c.π.app i)).obj U)
    (g : W ⟶ (change (c.π.app j)).obj V)
    (x : Sec (dst d c G i) U) (y : Sec (S.F j) V)
    (e : res G f x = res G g (act (l j) V y))
    (z : ((change (c.π.app i)).obj U).left) (hz : z ∈ Set.range f.left) :
    eventuallyLocal c S l U x z := by
  obtain ⟨k,T,hT,⟨u⟩⟩ := descendObject D c hc W hw
  let m := IsCofiltered.min (IsCofiltered.min i j) k
  let a : m ⟶ i := IsCofiltered.minToLeft _ _ ≫ IsCofiltered.minToLeft _ _
  let b : m ⟶ j := IsCofiltered.minToLeft _ _ ≫ IsCofiltered.minToRight _ _
  let p : m ⟶ k := IsCofiltered.minToRight _ _
  let w : (change (c.π.app m)).obj ((change (D.map p)).obj T) ⟶ W :=
    inv (bc c (Over.mk p) T) ≫ u.hom
  let F := w ≫ f ≫ bc c (Over.mk a) U
  let B := w ≫ g ≫ bc c (Over.mk b) V
  apply eventuallyLocal_down c S l (Over.mk a) U hu
  apply model_span c hc S l hl (qcqs_change (D.map p) hT) F B _ (act (S.tr b) V y)
  · exact (res_comp G (f ≫ bc c (Over.mk a) U) w _).symm.trans
      ((congrArg (res G w) ((res_rebase c (G := G) (d := d) (Over.mk a) f x).trans
      (e.trans (res_rebase_act c S l (Over.mk b) hl g y).symm))).trans
      (res_comp G (g ≫ bc c (Over.mk b) V) w _))
  · obtain ⟨v,rfl⟩ := hz
    have : IsIso w := by unfold w; infer_instance
    obtain ⟨v',hv⟩ := w.left.homeomorph.surjective v
    refine ⟨v',?_⟩
    change (bc c (Over.mk a) U).left (f.left (w.left v')) = _
    exact congrArg (fun t ↦ (bc c (Over.mk a) U).left (f.left t)) hv
end

/-! ### The section comparison -/

section
variable {A : Type (u+1)} [Category.{u} A]
    {FA : A → A → Type u} {CA : A → Type u}
    [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory.{u} A FA]
    {X Y : Scheme.{u}} {d : continuousChange.{u}}

variable {I : Type u} [Category.{u} I] [IsCofiltered I] {D : I ⥤ Scheme.{u}}
    [∀ {i j} (a : i ⟶ j), IsAffineHom (D.map a)]
    [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)]
    (c : Cone D) (hc : IsLimit c)

variable [HasColimitsOfSize.{u,u} A] [HasLimitsOfSize.{u,u} A]
  [PreservesFilteredColimits (forget A)] [(forget A).IsCorepresentable]
include hc
lemma element_test : ElementTest D c (forget A) := by
  intro d S G l hl i U hu
  refine ⟨?_,step_eventual S c l hl hc U hu⟩
  intro x
  apply lift_of_cover S c l hc hl U hu x
  intro z
  obtain ⟨Ω,_,_,s,u,hu'⟩ := pt_cover ((change (c.π.app i)).obj U) z
  obtain ⟨j,V,v,y,hy⟩ := germ_exists S c l hl s ((pt s).toPresheafFiber _ u G.obj x)
  obtain ⟨W,hw,f,g,hf,e⟩ := germ_span s G ((change (c.π.app i)).obj U)
    ((change (c.π.app j)).obj V) u _ x (act (l j) V y) hy.symm
  rw [hu'] at hf
  exact arbitrary_span c hc S l hl.1 hw hu f g x y e z hf
end

lemma moduleCorepresentable (R : Type u) [CommRing R] : (forget (ModuleCat.{u} R)).IsCorepresentable :=
  Functor.IsCorepresentable.mk' (show coyoneda.obj (op (ModuleCat.of R R)) ≅ forget (ModuleCat.{u} R) from
    NatIso.ofComponents (fun M ↦ (ModuleCat.homEquiv.trans
      (LinearMap.ringLmapEquivSelf R R M).toEquiv).toIso) (by intros; rfl))

theorem sections : Specs.GeoVolumeTwo.EtaFiniteSite.sections.{u} := by
  intro I _ _ D _ _ _ c hc
  apply sections_of_tests
  · exact element_test (A := AddCommGrpCat.{u}) c hc
  · intro R _
    have := moduleCorepresentable R
    exact element_test (A := ModuleCat.{u} R) c hc

end GeoVolumeTwo.EtaFiniteSite
