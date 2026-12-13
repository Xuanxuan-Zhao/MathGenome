import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaEmbed
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaKill
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaEmbed
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaAffineEfface
import Mathlib.CategoryTheory.Preadditive.Biproducts
open CategoryTheory Limits AlgebraicGeometry Opposite
open GeoVolumeTwo.Etale GeoVolumeTwo.Etale.Slice GeoVolumeTwo.Continuity
universe u
noncomputable section
namespace GeoVolumeTwo.EtaAffineEfface
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 850000
attribute [local instance] HasDerivedCategory.standard
variable {R : Type u} [CommRing R] {X Y Z W : Scheme.{u}} {d : continuousChange.{u}}
abbrev Γn (R : Type u) [CommRing R] (X : Scheme.{u}) (n : ℕ) :=
  classes (ModuleCat.{u} R) X n ⋙ atObject (ModuleCat.{u} R) (identityObject X)
abbrev res (R : Type u) [CommRing R] (i : Z ⟶ X) (n : ℕ) :=
  inverseImage (ModuleCat.{u} R) i ⋙ Γn R Z n

lemma isoOfCokernels {C : Type*} [Category* C] [Abelian C]
    {U V U' V' L L' : C} {a : U ⟶ V} {b : U' ⟶ V'} {p : V ⟶ L} {q : V' ⟶ L'}
    [Epi p] [Epi q] {u : U ⟶ U'} {v : V ⟶ V'} [IsIso u] [IsIso v] {r : L ⟶ L'}
    (e : ∃ w, (ShortComplex.mk a p w).Exact) (f : ∃ w, (ShortComplex.mk b q w).Exact)
    (w : a ≫ v = u ≫ b) (z : p ≫ r = v ≫ q) : IsIso r := by
  obtain ⟨ha,_⟩ := e
  obtain ⟨_,ex⟩ := f
  obtain ⟨s,hs⟩ := ex.desc' (inv v ≫ p) (by
    change b ≫ _ = _
    rw [← cancel_epi u, ← Category.assoc, ← w, Category.assoc, IsIso.hom_inv_id_assoc, ha, comp_zero])
  change q ≫ s = _ at hs
  exact ⟨s, by rw [← cancel_epi p, ← Category.assoc, z, Category.assoc, hs,
    IsIso.hom_inv_id_assoc, Category.comp_id], by rw [← cancel_epi q, ← Category.assoc,
    hs, Category.assoc, z, IsIso.inv_hom_id_assoc, Category.comp_id]⟩

open ETAA08
section Cohomology
variable {A : Type (u+1)} [Category.{u} A] [Abelian A]
  [∀ X : Scheme.{u}, HasSheafify X.smallEtaleTopology A]
  [∀ X : Scheme.{u}, EnoughInjectives (Sh X A)]
  (P : Pull A d)
  {p : W ⟶ Y} {q : Y ⟶ X} {r : W ⟶ X}
  {F : Sh X A} {G : Sh Y A} {K : Sh W A}

abbrev act (a : F ⟶ (direct A d q).obj G) (n : ℕ) :=
  along P a (identityObject X) (overIdentity q).inv n

abbrev δ {S : ShortComplex (Sh X A)} (s : S.ShortExact) (n : ℕ) :=
  (boundary s n).app (op (identityObject X))

lemma actDelta {S : ShortComplex (Sh X A)} {T : ShortComplex (Sh Y A)}
    (s : S.ShortExact) (t : T.ShortExact) (a : S ⟶ T.map (direct A d q)) (n : ℕ) :
    δ s n ≫ act P a.τ₁ (n+1) = act P a.τ₃ n ≫ δ t n := by
  have h := NatTrans.congr_app (P.delta s t a n) (op (identityObject X))
  unfold δ act along
  rw [Category.assoc, (boundary t n).naturality, ← Category.assoc, ← Category.assoc]
  exact congrArg (fun v => v ≫ ((classes A Y (n+1)).obj T.X₁).map (overIdentity q).inv.op) h

lemma deltaEpi {S : ShortComplex (Sh X A)} (s : S.ShortExact) [Injective S.X₂]
    (n : ℕ) : Epi (δ s n) := by
  have := boundary_epi s n (positive (inclusion A X) S.X₂ n)
  exact inferInstanceAs (Epi ((atObject A (identityObject X)).map (boundary s n)))

/-- The two connecting maps are cokernels, calculated with the same
injective resolution before and after exact direct image. -/
lemma actIso (q : Y ⟶ X) [(direct A d q).PreservesInjectiveObjects] [PreservesFiniteLimits (direct A d q)]
    [PreservesFiniteColimits (direct A d q)]
    (G : Sh Y A) (n : ℕ) :
    IsIso (act P (𝟙 ((direct A d q).obj G)) n) := by
  induction n generalizing G with
  | zero =>
    have h := Test.normalized P (𝟙 ((direct A d q).obj G)) (identityObject X) (overIdentity q).inv
    exact IsIso.of_isIso_fac_left h.symm
  | succ n ih =>
    let D := direct A d q
    let T := resolution G
    have t : T.ShortExact := ses G
    have s := t.map D

    have i : Injective T.X₂ := inferInstanceAs (Injective (Injective.under G))
    have j : Injective (T.map D).X₂ := inferInstanceAs (Injective (D.obj T.X₂))
    have := deltaEpi t n
    have := deltaEpi s n
    have := ih T.X₂
    have := ih T.X₃
    obtain ⟨w,h⟩ := boundary_exact s n
    obtain ⟨z,k⟩ := boundary_exact t n
    apply isoOfCokernels (p := δ s n) (q := δ t n)
      (a := coeff (D.map T.g) (identityObject X) n) (b := coeff T.g (identityObject Y) n)
      (u := act P (𝟙 (D.obj T.X₂)) n) (v := act P (𝟙 (D.obj T.X₃)) n)
    · exact ⟨_, h.map (atObject A (identityObject X))⟩
    · exact ⟨_, k.map (atObject A (identityObject Y))⟩
    · exact (coeff_nat P (D.map T.g) T.g _ (overIdentity q).inv n (𝟙 _) (𝟙 _)
        (by rw [Category.comp_id, Category.id_comp])).symm
    · exact actDelta P s t (𝟙 _) n
end Cohomology

open EtaKill
abbrev ad (R : Type u) [CommRing R] (d : continuousChange.{u}) : Adjoints (ModuleCat.{u} R) d :=
  EtaImages.adjoints (ModuleCat.{u} R) d

variable (d) (M : ModuleCat.{u} R)
abbrev tr (i : Z ⟶ X) :=
  ((ad R d i).homEquiv _ _).symm (transition d M i)

lemma tr_eq (i : Z ⟶ X) :
    (ad R d i).unit.app ((constantMod X R).obj M) ≫ (direct _ d i).map (tr d M i) =
    transition d M i :=
  ((ad R d i).homEquiv _ _).apply_symm_apply _

lemma tr_iso (i : Z ⟶ X) : IsIso (tr d M i) := by
  let e (F : ModSheaf Z R) := ((ad R d i).homEquiv ((constantMod X R).obj M) F).trans
    (descend M d i F)
  have eq (F : ModSheaf Z R) (f : (constantMod Z R).obj M ⟶ F) :
      e F (tr d M i ≫ f) = (adj R Z).homEquiv M F f := by
    change descend M d i F ((ad R d i).homEquiv _ _ (_ ≫ _)) = _
    rw [Adjunction.homEquiv_naturality_right, tr, Equiv.apply_symm_apply,
      descend_map, descend_transition, Adjunction.homEquiv_unit]
    rfl
  let L := (inverseImage (ModuleCat.{u} R) i).obj ((constantMod X R).obj M)
  obtain ⟨b,hb⟩ := ((adj R Z).homEquiv M L).surjective (e L (𝟙 _))
  have h := (e L).injective ((eq L b).trans hb)
  refine ⟨b,h,((adj R Z).homEquiv M _).injective ?_⟩
  rw [← eq, ← eq, ← Category.assoc, h, Category.id_comp, Category.comp_id]

lemma mateTransition {C D E H : Type*} [Category* C] [Category* D] [Category* E] [Category* H]
    {L : C ⥤ D} {U : D ⥤ C} {L' : E ⥤ H} {V : H ⥤ E} (a : L ⊣ U) (b : L' ⊣ V)
    {S : C ⥤ E} {T : D ⥤ H} {J : D ⥤ E} (l : U ⋙ S ≅ J) (r : T ⋙ V ≅ J)
    {X : E} {Y : C} {Z : H} {W : D}
    (f : X ⟶ S.obj Y) (p : Y ⟶ U.obj W) (i : X ⟶ V.obj Z) (q : Z ⟶ T.obj W)
    (w : f ≫ S.map p ≫ l.hom.app W = i ≫ V.map q ≫ r.hom.app W) :
    L'.map f ≫ ((mateEquiv a b).symm (l.hom ≫ r.inv)).app Y ≫ T.map ((a.homEquiv _ _).symm p) =
    (b.homEquiv _ _).symm i ≫ q := by
  apply (b.homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right,
    Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply, Adjunction.homEquiv_unit]
  have h := unit_mateEquiv_symm a b (l.hom ≫ r.inv) Y
  rw [NatTrans.comp_app] at h
  erw [← h]
  let z := (a.homEquiv _ _).symm p
  have hz : a.unit.app Y ≫ U.map z = p := (a.homEquiv _ _).apply_symm_apply p
  rw [← cancel_mono (r.hom.app W)]
  simp only [Category.assoc]
  change f ≫ _ ≫ _ ≫ _ ≫ (T ⋙ V).map z ≫ _ = _
  rw [r.hom.naturality, r.inv_hom_id_app_assoc, ← l.hom.naturality]
  change f ≫ _ ≫ S.map (U.map z) ≫ _ = _
  rw [← Category.assoc (S.map _), ← S.map_comp, hz, w]

lemma tr_square {p : W ⟶ Y} {q : W ⟶ Z} {f : Y ⟶ X} {i : Z ⟶ X}
    (w : p ≫ f = q ≫ i) :
    (inverseImage _ i).map (transition d M f) ≫
      (Etale.baseChange (c := d) (ad R d) w).app ((constantMod Y R).obj M) ≫
        (direct _ d q).map (tr d M p) =
      tr d M i ≫ transition d M q := by
  exact mateTransition (ad R d p) (ad R d i)
    (directComp _ d p f _ rfl) (directComp _ d q i _ w)
    (transition d M f) (transition d M p) (transition d M i) (transition d M q)
    ((transition_comp M d (show p ≫ f = p ≫ f from rfl)).symm.trans (transition_comp M d w))

/-- Take geometric points upstairs and use their composites as a
conservative family downstairs. The transpose is invertible upstairs. -/
lemma transitionMono (f : Y ⟶ X) [Surjective f] : Mono (transition d M f) := by
  let K := fun y : Y => AlgebraicClosure (Y.residueField y)
  let t : ∀ y : Y, Point Y (K y) := fun y =>
    Spec.map (CommRingCat.ofHom (algebraMap (Y.residueField y) (K y))) ≫ Y.fromSpecResidueField y
  have cover : (⋃ y, Set.range (t y ≫ f)) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨y,rfl⟩ := f.surjective x
    refine Set.mem_iUnion.mpr ⟨y,default,?_⟩
    change f (Y.fromSpecResidueField y _) = f y
    rw [Scheme.fromSpecResidueField_apply]
  have det : JointlyReflectIsomorphisms (fun y => stalkMod (t y ≫ f) R) := by
    constructor
    intro U V a h
    exact (EtaStalk.isoModFamily X R K (fun y => t y ≫ f) cover a).mpr h
  have lex : ∀ y, PreservesFiniteLimits (stalkMod (t y ≫ f) R) :=
    fun y => (EtaStalk.fiberMod.{u,u} X R _ (t y ≫ f)).2.1
  have mon (y : Y) : Mono ((stalkMod (t y ≫ f) R).map (transition d M f)) := by
    have := tr_iso d M f
    have h := EtaEmbed.adjointMonoAt f d (tr d M f) (t y) (by infer_instance)
    unfold tr at h
    rwa [Equiv.apply_symm_apply] at h
  exact det.mono _

section Comparison
variable {A : Type (u+1)} [Category.{u} A] [Abelian A]
  [∀ X : Scheme.{u}, HasSheafify X.smallEtaleTopology A]
  [∀ X : Scheme.{u}, EnoughInjectives (Sh X A)]
  {d : continuousChange.{u}} (P : Pull A d)

abbrev glob (A : Type (u+1)) [Category.{u} A] [Abelian A]
    [∀ X : Scheme.{u}, HasSheafify X.smallEtaleTopology A]
    [∀ X : Scheme.{u}, EnoughInjectives (Sh X A)] (X : Scheme.{u}) (n : ℕ) :=
  classes A X n ⋙ atObject A (identityObject X)

def pushMap (q : W ⟶ Z) (n : ℕ) : direct A d q ⋙ glob A Z n ⟶ glob A W n where
  app G := act P (q := q) (G := G) (𝟙 _) n
  naturality G K b :=
    (coeff_nat P ((direct A d q).map b) b _ (overIdentity q).inv n (𝟙 _) (𝟙 _)
      (by rw [Category.comp_id, Category.id_comp])).symm

lemma pushMapAct {q : W ⟶ Z} {F : Sh Z A} {G : Sh W A}
    (a : F ⟶ (direct A d q).obj G) (n : ℕ) :
    (glob A Z n).map a ≫ (pushMap P q n).app G = act P a n := by
  have v := coeff_nat P a (𝟙 G) _ (overIdentity q).inv n a (𝟙 _)
    (by rw [CategoryTheory.Functor.map_id, Category.comp_id])
  change act P a n ≫ (glob A W n).map (𝟙 G) = _ at v
  rw [CategoryTheory.Functor.map_id] at v
  exact v.symm.trans (Category.comp_id _)

variable [HasColimitsOfSize.{u,u} A] (a : Adjoints A d)
  {p : W ⟶ Y} {q : W ⟶ Z} {f : Y ⟶ X} {i : Z ⟶ X} (h : IsPullback p q f i) (n : ℕ)

/-- Base change followed by comparison with global cohomology upstairs. -/
def comparison : direct A d f ⋙ inverseImage A i ⋙ glob A Z n ⟶
    inverseImage A p ⋙ glob A W n :=
  Functor.whiskerRight (Etale.baseChange (c := d) a h.w) (glob A Z n) ≫
    Functor.whiskerLeft (inverseImage A p) (pushMap P q n)

lemma comparisonIso [(direct A d q).PreservesInjectiveObjects]
    [PreservesFiniteLimits (direct A d q)] [PreservesFiniteColimits (direct A d q)]
    [IsIso (Etale.baseChange (c := d) a h.w)] (F : Sh Y A) :
    IsIso ((comparison P a h n).app F) := by
  have : IsIso ((pushMap P q n).app ((inverseImage A p).obj F)) := actIso P q _ n
  unfold comparison
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app]
  infer_instance

lemma comparisonSquare {F : Sh X A} {G : Sh Y A} {K : Sh Z A} {L : Sh W A}
    (b : F ⟶ (direct A d f).obj G) (c : K ⟶ (direct A d q).obj L)
    (v : (inverseImage A i).obj F ⟶ K) (u : (inverseImage A p).obj G ⟶ L)
    (w : (inverseImage A i).map b ≫ (Etale.baseChange (c := d) a h.w).app G ≫
      (direct A d q).map u = v ≫ c) :
    (glob A Z n).map ((inverseImage A i).map b) ≫ (comparison P a h n).app G ≫
      (glob A W n).map u = (glob A Z n).map v ≫ act P c n := by
  have e := (pushMap P q n).naturality u
  change (glob A Z n).map ((direct A d q).map u) ≫ _ = _ ≫ (glob A W n).map u at e
  simp only [comparison, NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app]
  rw [Category.assoc, ← e, ← Category.assoc, ← Category.assoc, ← Functor.map_comp,
    ← Functor.map_comp, Category.assoc, w, Functor.map_comp, Category.assoc, pushMapAct]
end Comparison

section Compare
variable {p : W ⟶ Y} {q : W ⟶ Z} {f : Y ⟶ X} {i : Z ⟶ X}
  {d : continuousChange.{u}} (P : Pull (ModuleCat.{u} R) d)
  (h : IsPullback p q f i) (n : ℕ)

abbrev compare (F : ModSheaf Y R) :=
  (comparison P (ad R d) h n).app F

lemma compareIso [hf : IsFinite f] (F : ModSheaf Y R) : IsIso (compare P h n F) := by
  have : IsFinite q := MorphismProperty.of_isPullback h hf
  have := (ETA03.modules R d f).2.2.2 (ad R d) h
  have := (ETA03.modules R d q).1
  have := (ETA03.modules R d q).2.1
  have := (Classical.choice ((EtaDerived.systems.2.2.2 d).2 R)).inj q
  exact comparisonIso P (ad R d) h n F
end Compare

open FiniteSite EtaPresSections
lemma removeUnits {C : Type*} [Category* C] {U V : C}
    {a b : U ⟶ U} {f g : U ⟶ V} (e : a ≫ f = b ≫ g)
    (ha : a = 𝟙 _) (hb : b = 𝟙 _) : g = f := by
  rwa [ha, hb, Category.id_comp, Category.id_comp, eq_comm] at e

/-- Apply continuity over the constant diagram of schemes. -/
lemma colimitCohomology {A : Type (u+1)} [Category.{u} A] [Abelian A]
    [∀ X : Scheme.{u}, HasSheafify X.smallEtaleTopology A]
    [∀ X : Scheme.{u}, EnoughInjectives (Sh X A)]
    (cont : Continuity.statement A) [IsAffine Z] {J : Type u} [SmallCategory J] [IsFiltered J]
    {D : J ⥤ Sh Z A} {c : Cocone D} (hc : IsColimit c)
    (n : ℕ) : Nonempty (IsColimit ((glob A Z n).mapCocone c)) := by
  let d : continuousChange.{u} := EtaImages.continuity.{u}.1
  let S := constantSystem d D
  have := IsCofiltered.isConnected Jᵒᵖ
  let B := (Functor.const Jᵒᵖ).obj Z
  have : ∀ {i j : Jᵒᵖ} (a : i ⟶ j), IsAffineHom (B.map a) :=
    fun _ => inferInstanceAs (IsAffineHom (𝟙 Z))
  have : ∀ j, CompactSpace (B.obj j) := fun _ => inferInstanceAs (CompactSpace Z)
  have : ∀ j, QuasiSeparatedSpace (B.obj j) := fun _ => inferInstanceAs (QuasiSeparatedSpace Z)
  obtain ⟨P,h⟩ := cont d
  have hG := ((h B (constCone Jᵒᵖ Z) (isLimitConstCone _ _) S).2 c.pt
    (constantLegs d c) (constantColimit d c hc) n).1
  let L := glob A Z n
  have norm (j : J) : act P (unitMap d (D.obj j)) n = 𝟙 _ := by
    have e := hG.1 (op j)
    change act P (D.map (𝟙 j) ≫ unitMap d (D.obj j)) n = 𝟙 _ at e
    rwa [D.map_id, Category.id_comp] at e
  have step (j : J) {F : Sh Z A} (a : D.obj j ⟶ F) :
      act P (a ≫ unitMap d F) n = L.map a := by
    have v := coeff_nat P (𝟙 (D.obj j)) a (identityObject Z) (overIdentity (𝟙 Z)).inv n
      (unitMap d _) (a ≫ unitMap d _) (by rw [Category.id_comp, unit_nat])
    exact removeUnits v (norm j) (L.map_id (D.obj j))
  have col : IsColimit (L.mapCocone c) := by
    apply IsColimit.ofExistsUnique
    intro s
    obtain ⟨g,hg,u⟩ := hG.2.2.2 s.pt (fun j => s.ι.app j.unop) (by
      intro j k a
      change act P (D.map a.unop ≫ unitMap d _) n ≫ _ = _
      rw [step]
      exact s.w a.unop)
    refine ⟨g,fun j => ?_,fun b hb => u b (fun j => ?_)⟩
    · change L.map (c.ι.app j) ≫ _ = _
      rw [← step]
      exact hg (op j)
    · change act P (c.ι.app j.unop ≫ unitMap d _) n ≫ _ = _
      rw [step]
      exact hb j.unop
  exact ⟨col⟩

lemma represent [IsAffine Z] {J : Type u} [SmallCategory J] [IsFiltered J]
    {D : J ⥤ ModSheaf Z R} {c : Cocone D} (hc : IsColimit c)
    (n : ℕ) (x : (Γn R Z n).obj c.pt) :
    ∃ (j : J) (y : (Γn R Z n).obj (D.obj j)), (Γn R Z n).map (c.ι.app j) y = x := by
  obtain ⟨col⟩ := colimitCohomology (ETAA08.modules R) hc n
  exact Types.jointly_surjective_of_isColimit (isColimitOfPreserves (forget (ModuleCat.{u} R)) col) x
open Presentation

def Efface {C : Type (u+1)} [Category* C] (H : C ⥤ ModuleCat.{u} R) (F : C) : Prop :=
  ∀ x : H.obj F, ∃ (G : C) (m : F ⟶ G), Mono m ∧ H.map m x = 0

lemma effaceFan {C : Type (u+1)} [Category* C] [Abelian C] (H : C ⥤ ModuleCat.{u} R) [H.Additive] {F : C}
    {k : ℕ} {B : Fin k → C} {P : Fan B} (h : IsLimit P)
    (e : F ⟶ P.pt) [Mono e] (kill : ∀ j, Efface H (B j)) : Efface H F := by
  intro x
  choose G m hm hx using fun j => kill j (H.map (e ≫ P.proj j) x)
  let Q : Fan G := limit.cone (Discrete.functor G)
  let l : IsLimit Q := limit.isLimit (Discrete.functor G)
  let a := l.lift (Fan.mk F fun j => e ≫ P.proj j ≫ m j)
  have w (j) : a ≫ Q.proj j = e ≫ P.proj j ≫ m j := l.fac _ ⟨j⟩
  refine ⟨Q.pt, a, ⟨?_⟩, ?_⟩
  · intro T b c eq
    apply (cancel_mono e).mp
    apply h.hom_ext
    rintro ⟨j⟩
    change (b ≫ e) ≫ P.proj j = (c ≫ e) ≫ P.proj j
    rw [← cancel_mono (m j), Category.assoc, Category.assoc, Category.assoc, Category.assoc,
      ← w, ← Category.assoc, eq, Category.assoc]
  · have : PreservesLimit (Discrete.functor G) H := preservesProduct_of_preservesBiproduct H
    let t := isLimitOfPreserves (forget (ModuleCat.{u} R)) (isLimitOfPreserves H l)
    have eq : (TypeCat.ofHom fun _ : PUnit.{u+1} => H.map a x) = (TypeCat.ofHom fun _ : PUnit.{u+1} => (0 : H.obj Q.pt)) := by
      apply t.hom_ext
      rintro ⟨j⟩
      ext
      change H.map (Q.proj j) (H.map a x) = H.map (Q.proj j) 0
      rw [map_zero, ← ConcreteCategory.comp_apply, ← H.map_comp, w,
        ← Category.assoc, H.map_comp, ConcreteCategory.comp_apply]
      exact hx j
    exact ConcreteCategory.congr_hom eq PUnit.unit

lemma injectiveZero (H : ModSheaf X R ⥤ ModuleCat.{u} R) (I : ModSheaf X R) [Injective I]
    (rep : ∀ x : H.obj I, ∃ (F : ModSheaf X R) (a : F ⟶ I) (y : H.obj F),
      H.map a y = x ∧ Efface H F) : IsZero (H.obj I) := by
  have zero (x : H.obj I) : x = 0 := by
    obtain ⟨F,a,y,rfl,kill⟩ := rep x
    obtain ⟨G,m,hm,z⟩ := kill y
    rw [← Injective.comp_factorThru a m, H.map_comp, ConcreteCategory.comp_apply, z, map_zero]
  exact ModuleCat.isZero_iff_subsingleton.mpr ⟨fun x y => (zero x).trans (zero y).symm⟩

lemma zeroOfSquare {A B C D : ModuleCat.{u} R} {f : A ⟶ B} {g : B ⟶ D}
    {a : A ⟶ C} {b : C ⟶ D} (w : f ≫ g = a ≫ b) [Mono g] (x : A)
    (h : b (a x) = 0) : f x = 0 :=
  (ModuleCat.mono_iff_injective g).mp inferInstance
    ((ConcreteCategory.congr_hom w x).trans (h.trans (map_zero _).symm))

lemma effaceConstant [IsAffine X] [IsAffine Z] (i : Z ⟶ X) [IsClosedImmersion i]
    [Finite M] (n : ℕ) (hn : 0 < n) (x : (res R i n).obj ((constantMod X R).obj M)) :
    ∃ (Y : Scheme.{u}) (f : Y ⟶ X), IsFinite f ∧ Surjective f ∧
      (res R i n).map (transition d M f) x = 0 := by
  obtain ⟨P,kill⟩ := EtaKill.kill R d
  obtain ⟨Y,f,hf,hs,_,W,q,p,s,z⟩ :=
    kill i M n hn ((Γn R Z n).map (tr d M i) x)
  refine ⟨Y,f,hf,hs,?_⟩
  have h := s.flip
  have := compareIso P h n ((constantMod Y R).obj M)
  have := tr_iso d M p
  exact zeroOfSquare (comparisonSquare P (ad R d) h n (transition d M f) (transition d M q)
    (tr d M i) (tr d M p) (tr_square d M h.w)) x z

lemma effaceImage [IsAffine X] [IsAffine Z] (i : Z ⟶ X) [IsClosedImmersion i]
    (n : ℕ) (hn : 0 < n) (B : FiniteImage X R) :
    Efface (res R i n) (B.sheaf d) := by
  intro x
  have := B.finite
  have := B.small
  have : IsAffine B.Y := isAffine_of_isAffineHom B.f
  let p := pullback.fst B.f i
  have : IsClosedImmersion p := inferInstanceAs (IsClosedImmersion (pullback.fst B.f i))
  have : IsAffine (pullback B.f i) := isAffine_of_isAffineHom p
  let h := IsPullback.of_hasPullback B.f i
  obtain ⟨P,_⟩ := EtaKill.kill R d
  obtain ⟨Y,f,_,hs,z⟩ := effaceConstant d B.M p n hn
    (compare P h n ((constantMod B.Y R).obj B.M) x)
  let D := direct (ModuleCat.{u} R) d B.f
  have := transitionMono d B.M f
  have : PreservesFiniteLimits D := (ETA03.modules R d B.f).1
  refine ⟨_, D.map (transition d B.M f), by infer_instance, ?_⟩
  have := compareIso P h n ((direct _ d f).obj ((constantMod Y R).obj B.M))
  exact zeroOfSquare ((comparison P (ad R d) h n).naturality (transition d B.M f)) x z

/-- Present over Spec of global sections, then transport through
the affine isomorphism. -/
lemma represented [IsAffine X] [IsAffine Z] [Finite R] (i : Z ⟶ X) (n : ℕ)
    (I : ModSheaf X R) (x : (res R i n).obj I) :
    ∃ (F : ModSheaf X R) (a : F ⟶ I) (y : (res R i n).obj F),
      (res R i n).map a y = x ∧ Embeddable F d := by
  let e := X.isoSpec
  let U := pull R e.hom
  let V := pull R e.inv
  let L := pull R i
  have : U.IsLeftAdjoint := (ad R d e.hom).isLeftAdjoint
  have : L.IsLeftAdjoint := (ad R d i).isLeftAdjoint
  obtain ⟨J,cj,fj,D,c,hD,⟨hc⟩,⟨a⟩⟩ := EtaPresent.generation _ R (V.obj I)
  let b : U.obj c.pt ≅ I := U.mapIso a ≪≫
    (inverseComp (c := d) (ad R d) e.hom e.inv _ e.hom_inv_id.symm).symm.app I ≪≫
    (EtaImages.inverseId _ (c := d) (ad R d) X).symm.app I
  let H := res R i n
  obtain ⟨j,y,hj⟩ := represent (isColimitOfPreserves L (isColimitOfPreserves U hc)) n (H.map b.inv x)
  refine ⟨U.obj (D.obj j), U.map (c.ι.app j) ≫ b.hom, y, ?_, ?_⟩
  · change H.map (U.map (c.ι.app j)) y = H.map b.inv x at hj
    rw [H.map_comp, ConcreteCategory.comp_apply, hj]
    exact ConcreteCategory.congr_hom (H.mapIso b).inv_hom_id x
  · exact EtaEmbed.transport e.hom (Iso.refl _) d
      (EtaEmbed.embedding (𝟭 _) (.inl rfl) _ R (D.obj j) (hD j) d)

theorem vanishing : Specs.GeoVolumeTwo.EtaAffineEfface.vanishing.{u} := by
  intro R _ _ Z X _ _ i hi I hI n hn
  let d : continuousChange.{u} := EtaImages.continuity.1
  have := (Classical.choice ((EtaDerived.systems.2.2.2 d).2 R)).add i
  apply injectiveZero (res R i n) I
  intro x
  obtain ⟨F,a,y,e,k,B,P,m,⟨h⟩,hm⟩ := represented d i n I x
  exact ⟨F,a,y,e,effaceFan _ h m (fun j => effaceImage d i n hn (B j))⟩

end GeoVolumeTwo.EtaAffineEfface
