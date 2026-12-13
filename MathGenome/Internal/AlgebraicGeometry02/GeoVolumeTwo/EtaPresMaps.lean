import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaPresMaps
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaFiniteSite
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaPresSections

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite GeoVolumeTwo
open GeoVolumeTwo.Etale GeoVolumeTwo.FiniteSite GeoVolumeTwo.EtaFiniteSite
universe u
noncomputable section
namespace GeoVolumeTwo.EtaPresMaps
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

set_option backward.defeqAttrib.useBackward true
section
variable {A : Type (u+1)} [Category.{u} A] [HasColimitsOfSize.{u,u} A]
  [∀ T : Scheme.{u}, HasSheafify T.smallEtaleTopology A]
  {d : continuousChange.{u}} (a : Adjoints A d)
  {X Y Z W : Scheme.{u}} (G : Sh Z A)
  {p : X ⟶ Y} {q : Y ⟶ Z} {r : X ⟶ Z}

/-- Transpose the inverse of the pullback comparison along the first map. -/
def transMap (h : r = p ≫ q) :
    (inverseImage A q).obj G ⟶ (direct A d p).obj ((inverseImage A r).obj G) :=
  (a p).homEquiv _ _ ((inverseComp (c := d) a _ _ _ h).inv.app G)

/-- Express the chosen inverse-image comparison using the direct-image comparison. -/
lemma mate (h : r = p ≫ q) {H : Sh X A}
    (g : (inverseImage A p).obj ((inverseImage A q).obj G) ⟶ H) :
    (a q).unit.app G ≫ push ((a p).homEquiv _ _ g) q r h =
      (a r).homEquiv _ _ ((inverseComp (c := d) a _ _ _ h).hom.app G ≫ g) := by
  let b := (a q).comp (a p)
  let e := directComp A d p q r h
  have he : (a q).unit.app G ≫ push ((a p).homEquiv _ _ g) q r h =
      b.homEquiv G H g ≫ e.hom.app H := by
    unfold push
    rw [← Category.assoc]
    rw [show b = (a q).comp (a p) from rfl, Adjunction.comp_homEquiv]
    dsimp only
    rfl
  rw [he, Adjunction.homEquiv_unit, Category.assoc, e.hom.naturality,
    ← Category.assoc, unit_conjugateEquiv_symm b (a r) e.hom G]
  simp only [Adjunction.homEquiv_unit, Functor.map_comp, Category.assoc, inverseComp,
    conjugateIsoEquiv_symm_apply_hom]
  rfl

lemma trans_unit (h : r = p ≫ q) :
    (a q).unit.app G ≫ push (transMap (d := d) a G h) q r h = (a r).unit.app G := by
  unfold transMap
  rw [mate, Iso.hom_inv_id_app, Adjunction.homEquiv_unit, (direct A d r).map_id]
  exact Category.comp_id _

lemma push_inj (h : r = p ≫ q) {H : Sh X A}
    {f g : (inverseImage A q).obj G ⟶ (direct A d p).obj H}
    (he : (a q).unit.app G ≫ push f q r h = (a q).unit.app G ≫ push g q r h) :
    f = g := by
  unfold push at he
  rw [← Category.assoc, ← Category.assoc, cancel_mono] at he
  exact ((a q).homEquiv _ _).injective he

lemma trans_comp {s : W ⟶ X} {t : W ⟶ Y} {v : W ⟶ Z}
    (h : r = p ≫ q) (k : v = s ≫ r) (l : t = s ≫ p) (m : v = t ≫ q) :
    transMap (d := d) a G m =
      transMap (d := d) a G h ≫ push (transMap (d := d) a G k) p t l := by
  apply push_inj (d := d) a G m
  rw [push_comp _ _ l q r v h k, ← Category.assoc, trans_unit, trans_unit, trans_unit]

lemma trans_id (p : Y ⟶ Y) (h : p = 𝟙 Y) (k : q = p ≫ q) (U : Y.Etale) :
    (transMap (d := d) a G k).hom.app (op U) =
      ((inverseImage A q).obj G).obj.map (idProjection p h U).op := by
  subst p
  have e : transMap (d := d) a G k =
      (EtaImages.directId A d Y).inv.app ((inverseImage A q).obj G) := by
    apply push_inj (d := d) a G k
    rw [trans_unit]
    unfold push
    have w := NatTrans.congr_app (EtaImages.directUnits A d q).1 ((inverseImage A q).obj G)
    simp only [NatTrans.comp_app, Functor.leftUnitor_inv_app, Functor.whiskerRight_app,
      Category.id_comp] at w
    rw [← w, Iso.inv_hom_id_app]
    exact (Category.comp_id _).symm
  rw [e]
  simp only [EtaImages.directId, Functor.sheafPushforwardContinuousId',
    Functor.sheafPushforwardContinuousId, Iso.trans_inv, Iso.refl_inv, NatTrans.id_app,
    NatTrans.comp_app]
  erw [Category.id_comp]
  rfl


omit [HasColimitsOfSize.{u,u} A] [∀ T : Scheme.{u}, HasSheafify T.smallEtaleTopology A] in
lemma push_post (h : r = p ≫ q) {B : Sh Y A} {H K : Sh X A}
    (x : B ⟶ (direct A d p).obj H) (f : H ⟶ K) :
    push (x ≫ (direct A d p).map f) q r h =
      push x q r h ≫ (direct A d r).map f := by
  unfold push
  rw [Functor.map_comp, Category.assoc, Category.assoc]
  exact congrArg (fun t => (direct A d q).map x ≫ t)
    ((directComp A d p q r h).hom.naturality f)
end

section
variable {A : Type (u+1)} [Category.{u} A] [HasColimitsOfSize.{u,u} A]
  [∀ T : Scheme.{u}, HasSheafify T.smallEtaleTopology A]
  {d : continuousChange.{u}} (a : Adjoints A d)
  {I : Type u} [Category.{u} I] (D : I ⥤ Scheme.{u}) (c : Cone D)
  {i : I} (t : IsTerminal i) (G : Sh (D.obj i) A)

lemma arrow {j k : I} (b : k ⟶ j) :
    D.map (t.from k) = D.map b ≫ D.map (t.from j) := by
  rw [← D.map_comp, t.hom_ext (t.from k) (b ≫ t.from j)]

/-- Pull G back from a terminal stage, with the transitions written as direct-image maps. -/
def sys : System D A d where
  F j := (inverseImage A (D.map (t.from j))).obj G
  tr b := transMap (d := d) a G (arrow D t b)
  unit j U := trans_id (d := d) a G _ (D.map_id j) _ U
  comp b e := trans_comp (d := d) a G (arrow D t b) (arrow D t e)
    (D.map_comp e b) (arrow D t (e ≫ b))

abbrev legs : Legs (sys (d := d) a D t G) c ((inverseImage A (c.π.app i)).obj G) :=
  fun j => transMap (d := d) a G (c.w (t.from j)).symm

/-- Compatible legs are determined by their common transpose out of G. -/
lemma universal : ColimitSheaf (sys (d := d) a D t G) c (legs (d := d) a D c t G) := by
  constructor
  · intro j k b
    exact trans_comp (d := d) a G (arrow D t b) (c.w (t.from k)).symm
      (c.w b).symm (c.w (t.from j)).symm
  intro H m hm
  let z (j : I) := (a (D.map (t.from j))).unit.app G ≫
    push (m j) _ _ (c.w (t.from j)).symm
  have hz (j : I) : z i = z j := by
    dsimp only [z]
    rw [hm (t.from j)]
    change _ ≫ push (transMap (d := d) a G (arrow D t (t.from j)) ≫
      push (m j) _ _ (c.w (t.from j)).symm) _ _ _ = _
    rw [push_comp _ _ _ _ _ _ (arrow D t (t.from j)) (c.w (t.from j)).symm,
      ← Category.assoc, trans_unit]
  let e := (a (c.π.app i)).homEquiv G H
  have test (j : I) (f : (inverseImage A (c.π.app i)).obj G ⟶ H) :
      (legs (d := d) a D c t G j ≫ (direct A d (c.π.app j)).map f = m j) ↔
        e f = z j := by
    have eq : (a (D.map (t.from j))).unit.app G ≫
        push (legs (d := d) a D c t G j ≫ (direct A d (c.π.app j)).map f)
          _ _ (c.w (t.from j)).symm = e f := by
      unfold legs
      rw [push_post, ← Category.assoc, trans_unit]
      exact ((a _).homEquiv_unit _ _ _).symm
    rw [← eq]
    exact ⟨fun h => by rw [h], push_inj (d := d) a G _⟩
  exact ⟨e.symm (z i), fun j => (test j _).mpr ((e.apply_symm_apply _).trans (hz j)),
    fun f hf => e.eq_symm_apply.mpr ((test i _).mp (hf i))⟩

end

/-- The colimit comparison is an isomorphism if it is one on every qcqs object. -/
lemma detect {X : Scheme.{u}} [CompactSpace X] [QuasiSeparatedSpace X]
    {R : Type u} [CommRing R] {J : Type u} [Category.{u} J] [IsFiltered J]
    {B : J ⥤ ModSheaf X R} (s : Cocone B)
    (pres : Specs.GeoVolumeTwo.EtaPresSections.sections.{u})
    (h : ∀ U : X.Etale, qcqs X U → IsColimit
      (((sheafSections X.smallEtaleTopology (ModuleCat.{u} R)).obj (op U)).mapCocone s)) :
    Nonempty (IsColimit s) := by
  let hc := colimit.isColimit B
  apply hc.nonempty_isColimit_iff_isIso_desc.mpr
  obtain ⟨hd,he⟩ := EtaBasis.qcComparison X
  let Q := (qcqs X).ι.sheafPushforwardContinuous (ModuleCat.{u} R)
    (qcTopology X) X.smallEtaleTopology
  have : Q.IsEquivalence := he _
  refine @isIso_of_reflects_iso _ _ _ _ _ _ _ Q ?_ inferInstance
  refine @isIso_of_reflects_iso _ _ _ _ _ _ _ (sheafToPresheaf _ _) ?_ inferInstance
  apply +allowSynthFailures NatIso.isIso_of_isIso_app
  rintro ⟨U⟩
  let E := (sheafSections X.smallEtaleTopology (ModuleCat.{u} R)).obj (op U.obj)
  have := pres X R U.obj U.property
  let hec := isColimitOfPreserves E hc
  change IsIso (E.map (hc.desc s))
  have ee : E.map (hc.desc s) = hec.desc (E.mapCocone s) := by
    apply hec.hom_ext
    intro j
    rw [hec.fac]
    change E.map _ ≫ E.map _ = E.map _
    rw [← E.map_comp, hc.fac]
  rw [ee]
  exact (hec.nonempty_isColimit_iff_isIso_desc).mp ⟨h _ U.property⟩


section
variable {A : Type (u+1)} [Category.{u} A] [HasColimitsOfSize.{u,u} A]
  [∀ T : Scheme.{u}, HasSheafify T.smallEtaleTopology A]
  {d : continuousChange.{u}} (a : Adjoints A d)
  {X Y Z : Scheme.{u}} {F G : Sh Z A}
  {p : X ⟶ Y} {q : Y ⟶ Z} {r : X ⟶ Z}

/-- Translate a factorization of the adjoint map into the pullback square. -/
lemma descendOne (h : r = p ≫ q)
    (f : (inverseImage A r).obj F ⟶ (inverseImage A r).obj G)
    (x : F ⟶ (direct A d q).obj ((inverseImage A q).obj G))
    (hx : x ≫ push (transMap (d := d) a G h) q r h = (a r).homEquiv _ _ f) :
    ∃ g : (inverseImage A q).obj F ⟶ (inverseImage A q).obj G,
      f ≫ (inverseComp (c := d) a _ _ _ h).hom.app G =
        (inverseComp (c := d) a _ _ _ h).hom.app F ≫ (inverseImage A p).map g := by
  obtain ⟨g,rfl⟩ := ((a q).homEquiv _ _).surjective x
  refine ⟨g,?_⟩
  let e := inverseComp (c := d) a _ _ _ h
  have z := mate (d := d) a F h ((inverseImage A p).map g ≫ e.inv.app G)
  rw [Adjunction.homEquiv_naturality_left] at z
  unfold push at z hx
  rw [Functor.map_comp, Category.assoc, ← Category.assoc ((a q).unit.app F),
    ← (a q).homEquiv_unit _ _ g] at z
  unfold transMap at hx
  have eq := ((a r).homEquiv _ _).injective (z.symm.trans hx)
  rw [← eq]
  change (_ ≫ _ ≫ e.inv.app G) ≫ e.hom.app G = _
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id_app]
  erw [Category.comp_id]
end


section
variable {A : Type (u+1)} [Category.{u} A] [HasColimitsOfSize.{u,u} A]
  [∀ T : Scheme.{u}, HasSheafify T.smallEtaleTopology A]
  {d : continuousChange.{u}} (a : Adjoints A d)
  {I : Type u} [Category.{u} I] (D : I ⥤ Scheme.{u}) (c : Cone D)
  {i : I} (t : IsTerminal i) (G : Sh (D.obj i) A)

/-- The unit at an arbitrary arrow to the terminal stage. -/
def eta {j : I} (b : j ⟶ i) : G ⟶
    (direct A d (D.map b)).obj ((sys (d := d) a D t G).F j) := by
  rw [t.hom_ext b (t.from j)]
  exact (a _).unit.app G

lemma eta_step {j k : I} (b : j ⟶ i) (e : k ⟶ i) (u : k ⟶ j)
    (w : D.map e = D.map u ≫ D.map b) :
    eta (d := d) a D t G b ≫ push ((sys (d := d) a D t G).tr u) _ _ w =
      eta (d := d) a D t G e := by
  have hb := t.hom_ext b (t.from j)
  have he := t.hom_ext e (t.from k)
  subst b e
  exact trans_unit (d := d) a G w

lemma eta_leg {j : I} (b : j ⟶ i) :
    eta (d := d) a D t G b ≫ push (legs (d := d) a D c t G j) _ _ (c.w b).symm =
      (a (c.π.app i)).unit.app G := by
  have hb := t.hom_ext b (t.from j)
  subst b
  exact trans_unit (d := d) a G _

lemma eta_eq {j : I} (b : j ⟶ i) {F : Sh (D.obj i) A} (f g : F ⟶ G)
    (h : f ≫ eta (d := d) a D t G b = g ≫ eta (d := d) a D t G b) :
    (inverseImage A (D.map b)).map f = (inverseImage A (D.map b)).map g := by
  have hb := t.hom_ext b (t.from j)
  subst b
  apply ((a _).homEquiv _ _).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  exact ((a _).unit.naturality f).symm.trans (h.trans ((a _).unit.naturality g))

lemma atStage {j : I} (b : j ⟶ i) {F : Sh (D.obj i) A}
    (f : (inverseImage A (c.π.app i)).obj F ⟶ (inverseImage A (c.π.app i)).obj G)
    (x : F ⟶ (direct A d (D.map b)).obj ((sys (d := d) a D t G).F j))
    (hx : x ≫ push (legs (d := d) a D c t G j) _ _ (c.w b).symm =
      (a (c.π.app i)).homEquiv _ _ f) :
    ∃ g : (inverseImage A (D.map b)).obj F ⟶ (inverseImage A (D.map b)).obj G,
      let e := inverseComp (c := d) a _ _ _ (c.w b).symm
      f ≫ e.hom.app G = e.hom.app F ≫ (inverseImage A (c.π.app j)).map g := by
  have hb := t.hom_ext b (t.from j)
  subst b
  exact descendOne (d := d) a (c.w (t.from j)).symm f x hx
end


open GeoVolumeTwo.EtaLimitAcyclic

/-- Apply finite presentability to the direct images on the terminal stage. -/
lemma terminalMaps (pres : Specs.GeoVolumeTwo.EtaPresSections.sections.{u})
    {I : Type u} [Category.{u} I] [IsCofiltered I] (D : I ⥤ Scheme.{u})
    (c : Cone D) {i : I} (t : IsTerminal i)
    [CompactSpace (D.obj i)] [QuasiSeparatedSpace (D.obj i)]
    {R : Type u} [CommRing R] (F G : ModSheaf (D.obj i) R)
    [IsFinitelyPresentable.{u} F] (form : Formula D c (ModuleCat.{u} R))
    (d : continuousChange.{u}) (a : Adjoints (ModuleCat.{u} R) d) :
    (∀ f : (inverseImage (ModuleCat.{u} R) (c.π.app i)).obj F ⟶
        (inverseImage (ModuleCat.{u} R) (c.π.app i)).obj G,
      ∃ (j : I) (b : j ⟶ i) (g : (inverseImage (ModuleCat.{u} R) (D.map b)).obj F ⟶
          (inverseImage (ModuleCat.{u} R) (D.map b)).obj G),
        let e := inverseComp (c := d) a _ _ _ (c.w b).symm
        f ≫ e.hom.app G = e.hom.app F ≫ (inverseImage (ModuleCat.{u} R) (c.π.app j)).map g) ∧
    ∀ f g : F ⟶ G, (inverseImage (ModuleCat.{u} R) (c.π.app i)).map f =
        (inverseImage (ModuleCat.{u} R) (c.π.app i)).map g →
      ∃ (j : I) (b : j ⟶ i), (inverseImage (ModuleCat.{u} R) (D.map b)).map f =
        (inverseImage (ModuleCat.{u} R) (D.map b)).map g := by
  let S := sys (d := d) a D t G
  let l := legs (d := d) a D c t G
  have hl := universal (d := d) a D c t G
  let s := stageCocone S c l hl.1 i
  obtain ⟨hs⟩ := detect s pres (fun U hu => stageColimit S c l form hl U hu)
  constructor
  · intro f
    obtain ⟨j,x,hx⟩ := IsFinitelyPresentable.exists_hom_of_isColimit hs
      ((a (c.π.app i)).homEquiv _ _ f)
    exact ⟨j.unop.left,j.unop.hom,atStage (d := d) a D c t G j.unop.hom f x hx⟩
  intro f g h
  let j : (Over i)ᵒᵖ := op (Over.mk (𝟙 i))
  let u (k : (Over i)ᵒᵖ) : G ⟶ (diagram S i).obj k := eta (d := d) a D t G k.unop.hom
  -- Both arrows supplied by eventual equality carry the unit to the same unit.
  have hu (k : (Over i)ᵒᵖ) (b : j ⟶ k) : u j ≫ (diagram S i).map b = u k :=
    eta_step (d := d) a D t G _ _ b.unop.left (by rw [← D.map_comp, Over.w])
  have he : (f ≫ u j) ≫ s.ι.app j = (g ≫ u j) ≫ s.ι.app j := by
    have hj : u j ≫ s.ι.app j = (a (c.π.app i)).unit.app G :=
      eta_leg (d := d) a D c t G _
    rw [Category.assoc, Category.assoc, hj]
    exact ((a _).unit.naturality f).trans
      ((congrArg (fun z => (a (c.π.app i)).unit.app F ≫ (direct _ d (c.π.app i)).map z) h).trans
        ((a _).unit.naturality g).symm)
  obtain ⟨k,b,e,hk⟩ := IsFinitelyPresentable.exists_eq_of_isColimit hs (f ≫ u j) (g ≫ u j) he
  rw [Category.assoc, Category.assoc, hu, hu] at hk
  exact ⟨k.unop.left,k.unop.hom,eta_eq (d := d) a D t G _ f g hk⟩


/-- Pass to the initial functor Over.forget i so the chosen stage becomes terminal. -/
theorem maps : Specs.GeoVolumeTwo.EtaPresMaps.maps.{u} := by
  intro I _ _ D _ _ _ c hc R _ i F G hf
  let E := Over.forget i ⋙ D
  let C := c.whisker (Over.forget i)
  let t : Over i := Over.mk (𝟙 i)
  have (j : Over i) : CompactSpace (E.obj j) := inferInstanceAs (CompactSpace (D.obj j.left))
  have (j : Over i) : QuasiSeparatedSpace (E.obj j) :=
    inferInstanceAs (QuasiSeparatedSpace (D.obj j.left))
  have {j k : Over i} (b : j ⟶ k) : IsAffineHom (E.map b) :=
    inferInstanceAs (IsAffineHom (D.map b.left))
  let hC : IsLimit C := (Functor.Initial.isLimitWhiskerEquiv (Over.forget i) c).symm hc
  have form := (EtaFiniteSite.sections E C hC).2 R
  let ht : IsTerminal t := Over.mkIdTerminal
  constructor
  · intro d a f
    obtain ⟨j,b,g,hg⟩ := (terminalMaps EtaPresSections.sections E C ht F G form d a).1 f
    exact ⟨j.left,b.left,g,hg⟩
  intro f g h
  let d : continuousChange.{u} := EtaImages.continuity.1
  obtain ⟨a⟩ := (EtaImages.modules R).1.1 d
  obtain ⟨j,b,hb⟩ := (terminalMaps EtaPresSections.sections E C ht F G form d a).2 f g h
  exact ⟨j.left,b.left,hb⟩
end GeoVolumeTwo.EtaPresMaps

