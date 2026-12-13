import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EllipticOpenDescent
import Mathlib.AlgebraicGeometry.RelativeGluing
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SerreVanishingFiniteness
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open GeoVolumeTwo.Elliptic GeoVolumeTwo.Elliptic.Object
open SchemeFoundations.LineBundleSpecs (unit)
open private pushforwardCohomology from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SerreVanishingFiniteness
open private unit_isQuasicoherent from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SectionDenominators
universe u
noncomputable section
namespace GeoVolumeTwo.EllipticOpenDescent

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option linter.unusedSimpArgs false

/-- Transport H¹ of the structure sheaf using the affine pushforward comparison. -/
lemma genus_iso {K : Type u} [Field K] {X Y : Scheme.{u}} (i : X ⟶ Y) [IsIso i]
    (p : Y ⟶ Spec (CommRingCat.of K)) : genus p = genus (i ≫ p) := by
  let h : unit Y ⟶ (Scheme.Modules.pushforward i).obj (unit X) :=
    SheafOfModules.unitToPushforwardObjUnit i.toRingCatSheafHom
  have : IsIso h := by
    apply Scheme.Modules.Hom.isIso_iff_isIso_app.mpr
    intro U
    have ht : i.opensRange = ⊤ := by
      ext y
      exact iff_true_intro ((ConcreteCategory.bijective_of_isIso i.base).surjective y)
    have : IsIso (i.app U) := i.isIso_app U (ht ▸ le_top)
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    exact ConcreteCategory.bijective_of_isIso (i.app U)
  let := unit_isQuasicoherent X
  exact ((baseCohomology p ⊤ 1).mapIso (asIso h) ≪≫
    pushforwardCohomology i p (unit X) 1).toLinearEquiv.finrank_eq

variable {T P : Over base.{u}} {f : P ⟶ T} {y : Object P}
structure Datum (f : P ⟶ T) (y : Object P) where
  d : ∀ (V : Over base) (p q : V ⟶ P), p ≫ f = q ≫ f → Arrow (pull p y) (pull q y)
  nat : ∀ V p q e (W : Over base) (k : W ⟶ V),
    HEq ((d V p q e).pre k) (d W (k ≫ p) (k ≫ q) (by simp [e]))
  coc : ∀ V p q r (e : p ≫ f = q ≫ f) (e' : q ≫ f = r ≫ f),
    (d V p q e).trans (d V q r e') = d V p r (e.trans e')

namespace Datum
variable (D : Datum f y) {W Z : Scheme.{u}}
abbrev overP (p : W ⟶ P.left) : Over.mk (p ≫ P.hom) ⟶ P := Over.homMk p rfl
abbrev other (p q : W ⟶ P.left) : Over.mk (p ≫ P.hom) ⟶ P :=
  Over.homMk q (base_unique _ _)

/-- Transport a generalized point between two lifts of the same test map to T. -/
def move (p q : W ⟶ P.left) (e : p ≫ f.left = q ≫ f.left)
    (a : W ⟶ y.family.E) (ha : a ≫ y.family.π = p ≫ y.along.left) : W ⟶ y.family.E :=
  ((D.d _ (overP p) (other p q) (Over.OverMorphism.ext e)).hom.app (𝟙 _) a
    (by rw [Category.id_comp]; exact ha))

lemma above (p q : W ⟶ P.left) (e : p ≫ f.left = q ≫ f.left) a ha :
    D.move p q e a ha ≫ y.family.π = q ≫ y.along.left := by
  unfold move
  rw [Map.above, Category.id_comp]
  rfl

lemma marked (p q : W ⟶ P.left) (e : p ≫ f.left = q ≫ f.left) :
    D.move p q e ((p ≫ y.along.left) ≫ y.family.origin) (by simp [y.family.section_eq]) =
      (q ≫ y.along.left) ≫ y.family.origin := by
  unfold move
  have H :=
    (D.d _ (overP p) (other p q) (Over.OverMorphism.ext e)).hom.pointed (𝟙 _)
  simp only [Category.id_comp] at H
  exact H

lemma eval {V : Over base} (p q : V ⟶ P) (e : p ≫ f = q ≫ f) a ha :
    D.move p.left q.left (congrArg (fun g => g.left) e) a ha =
      (D.d V p q e).hom.app (𝟙 _) a (by rw [Category.id_comp]; exact ha) := by
  obtain ⟨W, b, rfl⟩ := Over.mk_surjective V
  obtain ⟨p, hp, rfl⟩ := Over.homMk_surjective p
  change W ⟶ P.left at p
  change p ≫ P.hom = b at hp
  subst b
  rfl

lemma same (p : W ⟶ P.left) a ha : D.move p p rfl a ha = a := by
  let t := overP p
  let b := D.d _ t t rfl
  have h : b.trans b = b := D.coc _ t t t rfl rfl
  have h' : b.hom = .refl _ := by
    calc
      _ = b.hom.thenMap (b.hom.thenMap b.inv) := by rw [b.left]; rfl
      _ = (b.trans b).hom.thenMap b.inv := rfl
      _ = _ := by rw [h, b.left]
  unfold move
  change b.hom.app _ _ _ = _
  rw [h']
  rfl

lemma twice (p q r : W ⟶ P.left) (e : p ≫ f.left = q ≫ f.left)
    (e' : q ≫ f.left = r ≫ f.left) a ha :
    D.move q r e' (D.move p q e a ha) (D.above _ _ _ _ _) =
    D.move p r (e.trans e') a ha := by
  have h := D.coc _ (overP p) (other p q) (other p r)
    (Over.OverMorphism.ext e) (Over.OverMorphism.ext e')
  refine (D.eval (other p q) (other p r) (Over.OverMorphism.ext e') _ _).trans ?_
  exact congrArg (fun b => Arrow.hom b |>.app (𝟙 _) a
    (by rw [Category.id_comp]; exact ha)) h

lemma appHEq {V : Over base.{u}} {l l' m m' : V ⟶ y.B}
    {a : Arrow ⟨y.B,y.family,l⟩ ⟨y.B,y.family,m⟩}
    {b : Arrow ⟨y.B,y.family,l'⟩ ⟨y.B,y.family,m'⟩}
    (hl : l = l') (hm : m = m') (h : HEq a b) (k : W ⟶ V.left) x hx :
    a.hom.app k x hx = b.hom.app k x (by subst l'; exact hx) := by
  subst l' m'; cases h; rfl

/-- Identify transport with the given descent arrow evaluated on any test scheme. -/
lemma evalAt {V : Over base} (p q : V ⟶ P) (e : p ≫ f = q ≫ f)
    (k : W ⟶ V.left) a ha :
    (D.d V p q e).hom.app k a ha =
    D.move (k ≫ p.left) (k ≫ q.left)
      (by simp only [Category.assoc]; rw [show p.left ≫ f.left = q.left ≫ f.left from
        congrArg (fun g => g.left) e]) a (by rw [Category.assoc]; exact ha) := by
  let j : Over.mk (k ≫ V.hom) ⟶ V := Over.homMk k rfl
  have h := appHEq (y := y) (Category.assoc j p y.along) (Category.assoc j q y.along)
    (D.nat V p q e _ j) (𝟙 _) a (by rw [Category.id_comp]; exact ha)
  refine Eq.trans ?_ (h.trans (D.eval (j ≫ p) (j ≫ q) _ a _).symm)
  exact eq_of_heq (Map.app_eq _ (Category.id_comp k).symm HEq.rfl)

lemma pre (k : Z ⟶ W) (p q : W ⟶ P.left) (e : p ≫ f.left = q ≫ f.left) a ha :
    k ≫ D.move p q e a ha = D.move (k ≫ p) (k ≫ q) (by simp [e])
      (k ≫ a) (by simp [ha]) := by
  conv => lhs; rhs; unfold move
  rw [Map.natural]
  simp only [Category.comp_id]
  exact D.evalAt (overP p) (other p q) _ k _ _

variable {X Y R : Scheme.{u}}
abbrev piece (y : Object P) (p : X ⟶ P.left) :=
  pullback y.family.π (p ≫ y.along.left)
abbrev pt (y : Object P) (p : X ⟶ P.left) : piece y p ⟶ y.family.E :=
  pullback.fst _ _
abbrev pr (y : Object P) (p : X ⟶ P.left) : piece y p ⟶ X :=
  pullback.snd _ _

lemma cond (y : Object P) (p : X ⟶ P.left) :
    pt y p ≫ y.family.π = (pr y p ≫ p) ≫ y.along.left :=
  pullback.condition.trans (Category.assoc ..).symm

/-- The restriction map between local pullbacks, corrected by the descent arrow. -/
def changeMap (p : X ⟶ P.left) (q : Y ⟶ P.left) (g : X ⟶ Y)
    (e : p ≫ f.left = g ≫ q ≫ f.left) : piece y p ⟶ piece y q :=
  pullback.lift (D.move (pr y p ≫ p) ((pr y p ≫ g) ≫ q) (by simp [e])
    (pt y p) (cond y p)) (pr y p ≫ g) ((D.above ..).trans (Category.assoc ..))

lemma ch_pr (p : X ⟶ P.left) (q : Y ⟶ P.left) (g : X ⟶ Y) e :
    D.changeMap p q g e ≫ pr y q = pr y p ≫ g := pullback.lift_snd ..

lemma ch_pt (p : X ⟶ P.left) (q : Y ⟶ P.left) (g : X ⟶ Y) e (k : W ⟶ piece y p) :
    (k ≫ D.changeMap p q g e) ≫ pt y q =
    D.move ((k ≫ pr y p) ≫ p) (((k ≫ pr y p) ≫ g) ≫ q) (by simp [e])
      (k ≫ pt y p) (by rw [Category.assoc, cond]; simp) := by
  simp only [changeMap, Category.assoc, pt, pullback.lift_fst, pre]

lemma ch_id (p : X ⟶ P.left) :
    D.changeMap p p (𝟙 _) (by simp) = 𝟙 _ := by
  apply pullback.hom_ext
  · simp only [changeMap, pullback.lift_fst, Category.comp_id, same, Category.id_comp]
  · simp [changeMap, pr]

lemma ch_comp (p : X ⟶ P.left) (q : Y ⟶ P.left) (r : R ⟶ P.left)
    (g : X ⟶ Y) (h : Y ⟶ R) e e' :
    D.changeMap p q g e ≫ D.changeMap q r h e' =
    D.changeMap p r (g ≫ h) (by simp [e,e']) := by
  apply pullback.hom_ext
  · change _ ≫ pt y r = _ ≫ pt y r
    rw [ch_pt]
    simp only [ch_pr]
    simp only [changeMap, pt, pullback.lift_fst, Category.assoc, twice]
  · change _ ≫ pr y r = _ ≫ pr y r
    rw [Category.assoc, ch_pr, ← Category.assoc, ch_pr, ch_pr, Category.assoc]

lemma cart (p : X ⟶ P.left) (q : Y ⟶ P.left) (g : X ⟶ Y) e :
    IsPullback (D.changeMap p q g e) (pr y p) (pr y q) g := by
  let L (s : PullbackCone (pr y q) g) : s.pt ⟶ piece y p :=
    pullback.lift (D.move ((s.fst ≫ pr y q) ≫ q) (s.snd ≫ p)
      (by rw [s.condition]; simp [e]) (s.fst ≫ pt y q) (by rw [Category.assoc,cond]; simp))
      s.snd ((D.above ..).trans (Category.assoc ..))
  refine ⟨⟨D.ch_pr ..⟩, ⟨PullbackCone.IsLimit.mk _ L ?_ ?_ ?_⟩⟩
  · intro s
    apply pullback.hom_ext
    · change _ ≫ pt y q = _
      rw [ch_pt]
      simp only [L, pr, pullback.lift_snd, pt, pullback.lift_fst, ← s.condition, twice, same]
    · change _ ≫ pr y q = _
      rw [Category.assoc, ch_pr, ← Category.assoc]
      exact (congrArg (fun z => z ≫ g) (show L s ≫ pr y p = s.snd from pullback.lift_snd ..)).trans s.condition.symm
  · intro s
    exact pullback.lift_snd ..
  · intro s m h1 h2
    change m ≫ D.changeMap p q g e = s.fst at h1
    change m ≫ pr y p = s.snd at h2
    apply pullback.hom_ext
    · change _ = L s ≫ pt y p
      simp only [L, pt, pullback.lift_fst]
      change m ≫ pt y p = D.move _ _ _ (s.fst ≫ pt y q) _
      simp only [← h1, ← h2, ch_pt]
      simp only [Category.assoc, ch_pr, twice, same]
    · exact h2.trans (pullback.lift_snd ..).symm

end Datum
open Datum
structure Sections (f : P ⟶ T) (C : T.left.OpenCover) where
  s : ∀ i, C.X i ⟶ P.left
  fac : ∀ i, s i ≫ f.left = C.f i

namespace Datum
variable (D : Datum f y) {C : T.left.OpenCover} [Category C.I₀] [C.LocallyDirected]
  (S : Sections f C)

/-- Relative gluing on a directed basis, as in Stacks Project Tag 01LH. -/
def glue : C.RelativeGluingData where
  functor := {
    obj := fun i => piece y (S.s i)
    map := fun {i j} g => D.changeMap (S.s i) (S.s j) (C.trans g) (by simp [S.fac])
    map_id := by intro i; simp only [Scheme.Cover.trans_id, ch_id]
    map_comp := by intros; simp only [Scheme.Cover.trans_comp, ch_comp] }
  natTrans := {
    app := fun i => pr y (S.s i)
    naturality := fun _ _ g => D.ch_pr _ _ _ (by simp [S.fac]) }
  equifibered := fun _ _ g => D.cart _ _ _ (by simp [S.fac])

variable [Small.{u} C.I₀] [Quiver.IsThin C.I₀]
abbrev total := (D.glue S).glued
abbrev proj : D.total S ⟶ T.left := (D.glue S).toBase
abbrev inc (i : C.I₀) : piece y (S.s i) ⟶ D.total S :=
  colimit.ι (D.glue S).functor i

lemma square (i : C.I₀) : IsPullback (pr y (S.s i)) (D.inc S i) (C.f i) (D.proj S) :=
  (D.glue S).isPullback_natTrans_ι_toBase i

lemma inc_proj (i : C.I₀) : D.inc S i ≫ D.proj S = pr y (S.s i) ≫ C.f i :=
  (D.square S i).w.symm

lemma compat {i j : C.I₀} (g : i ⟶ j) :
    D.changeMap (S.s i) (S.s j) (C.trans g) (by simp [S.fac]) ≫ D.inc S j =
      D.inc S i := colimit.w (D.glue S).functor g

lemma localProp (Q : MorphismProperty Scheme.{u}) [IsZariskiLocalAtTarget Q]
    [Q.IsStableUnderBaseChange] (h : Q y.family.π) : Q (D.proj S) := by
  apply IsZariskiLocalAtTarget.of_openCover C
  intro i
  change Q (pullback.snd (D.proj S) (C.f i))
  rw [← (D.square S i).flip.isoPullback_inv_snd, Q.cancel_left_of_respectsIso]
  exact Q.pullback_snd _ _ h

/-- A geometric point factors through one chart. Pasting the two pullback squares
identifies its fibre with a geometric fibre of the original family. -/
lemma geometric (K : Type u) [Field K] [IsAlgClosed K] (b : Spec (CommRingCat.of K) ⟶ T.left) :
    ConnectedSpace ↥(pullback (D.proj S) b : Scheme.{u}) ∧ genus (pullback.snd (D.proj S) b) = 1 := by
  let x := Classical.arbitrary (Spec (CommRingCat.of K))
  obtain ⟨i,z,hz⟩ := C.exists_eq (b x)
  have hr : Set.range b ⊆ Set.range (C.f i) := by
    rintro _ ⟨w,rfl⟩
    exact ⟨z,hz.trans (congrArg b (Subsingleton.elim _ _))⟩
  let l := IsOpenImmersion.lift (C.f i) b hr
  have hl : l ≫ C.f i = b := IsOpenImmersion.lift_fac ..
  rw [← hl]
  have A := IsPullback.of_hasPullback (pr y (S.s i)) l
  have B := A.paste_horiz (D.square S i).flip
  have H := A.paste_horiz (IsPullback.of_hasPullback y.family.π (S.s i ≫ y.along.left))
  let j := B.isoPullback.symm ≪≫ H.isoPullback
  have hj : j.hom ≫ pullback.snd y.family.π (l ≫ S.s i ≫ y.along.left) =
      pullback.snd (D.proj S) (l ≫ C.f i) := by
    dsimp only [j,Iso.trans_hom,Iso.symm_hom]
    rw [Category.assoc, H.isoPullback_hom_snd, B.isoPullback_inv_snd]
  obtain ⟨hc,hg⟩ := y.family.geometric K (l ≫ S.s i ≫ y.along.left)
  exact ⟨j.hom.homeomorph.connectedSpace_iff.mpr hc,
    by rw [← hj, ← genus_iso]; exact hg⟩

variable {W Z : Scheme.{u}}

omit [Category C.I₀] [C.LocallyDirected] [Small.{u} C.I₀] [Quiver.IsThin C.I₀] in
lemma local_ext (t : W ⟶ T.left) {a b : W ⟶ Z}
    (h : ∀ (i : C.I₀) {V : Scheme.{u}} (k : V ⟶ W) (l : V ⟶ C.X i),
      k ≫ t = l ≫ C.f i → k ≫ a = k ≫ b) : a = b := by
  apply Scheme.Cover.hom_ext (C.pullback₁ t)
  intro i
  exact h i (pullback.fst _ _) (pullback.snd _ _) pullback.condition

omit [Small.{u} C.I₀] [Quiver.IsThin C.I₀] in
/-- Glue formulas on tests over the charts. Compatibility with restriction of charts
and arbitrary precomposition gives the formula on every test by the pullback property. -/
lemma assemble (t : W ⟶ T.left)
    (F : ∀ (i : C.I₀) {V : Scheme.{u}} (k : V ⟶ W) (l : V ⟶ C.X i),
      k ≫ t = l ≫ C.f i → (V ⟶ Z))
    (nat : ∀ i {V} k l (e : k ≫ t = l ≫ C.f i) {R : Scheme.{u}} (m : R ⟶ V),
      m ≫ F i k l e = F i (m ≫ k) (m ≫ l) (by simp [e]))
    (comp : ∀ {i j : C.I₀} (g : i ⟶ j) {V : Scheme.{u}} (k : V ⟶ W) l
      (e : k ≫ t = l ≫ C.f i), F j k (l ≫ C.trans g) (by simp [e]) = F i k l e) :
    ∃ a : W ⟶ Z, ∀ i {V : Scheme.{u}} (k : V ⟶ W) l (e : k ≫ t = l ≫ C.f i),
      k ≫ a = F i k l e := by
  let G (i : C.I₀) := F i (pullback.fst t (C.f i)) (pullback.snd _ _) pullback.condition
  have H : ∀ {i j : (C.pullback₁ t : W.OpenCover).I₀} (g : i ⟶ j),
      Scheme.Cover.trans (C.pullback₁ t) g ≫ G j = G i := by
    intro i j g
    unfold G
    rw [nat]
    let m := pullback.map t (C.f i) t (C.f j) (𝟙 _) (C.trans g) (𝟙 _) (by simp) (by simp)
    change F j (m ≫ pullback.fst _ _) (m ≫ pullback.snd _ _) _ = _
    unfold m
    simp only [pullback.map, pullback.lift_fst, pullback.lift_snd, Category.comp_id, comp]
    exact comp g _ _ pullback.condition
  refine ⟨Scheme.OpenCover.glueMorphismsOfLocallyDirected (C.pullback₁ t) G H, ?_⟩
  intro i V k l e
  have h := Scheme.OpenCover.map_glueMorphismsOfLocallyDirected (C.pullback₁ t) G H i
  change pullback.fst t (C.f i) ≫ _ = _ at h
  have h' := congrArg (fun a => pullback.lift k l e ≫ a) h
  simp only [G,nat,pullback.lift_fst,pullback.lift_snd,← Category.assoc] at h'
  exact h'

/-- Transport to the lift chosen on one chart and include the resulting local point. -/
def put (p : W ⟶ P.left) (a : W ⟶ y.family.E) (ha : a ≫ y.family.π = p ≫ y.along.left)
    (i : C.I₀) (l : W ⟶ C.X i) (e : p ≫ f.left = l ≫ C.f i) : W ⟶ D.total S :=
  pullback.lift (D.move p (l ≫ S.s i) (by simp [S.fac,e]) a ha)
    l ((D.above ..).trans (Category.assoc ..)) ≫ D.inc S i

lemma put_proj (p : W ⟶ P.left) a ha i l e :
    D.put S p a ha i l e ≫ D.proj S = p ≫ f.left := by
  simp only [put,Category.assoc,inc_proj,pr,pullback.lift_snd_assoc,e]

lemma put_pre (p : W ⟶ P.left) a ha i l e (m : Z ⟶ W) :
    m ≫ D.put S p a ha i l e =
      D.put S (m ≫ p) (m ≫ a) (by simp [ha]) i (m ≫ l) (by simp [e]) := by
  unfold put
  rw [← Category.assoc]
  congr 1
  apply pullback.hom_ext <;> simp only [Category.assoc, pullback.lift_fst,
    pullback.lift_snd, pre]

lemma put_comp (p : W ⟶ P.left) a ha {i j : C.I₀} (g : i ⟶ j) (l : W ⟶ C.X i) (e : p ≫ f.left = l ≫ C.f i) :
    D.put S p a ha j (l ≫ C.trans g) (by simp [e]) = D.put S p a ha i l e := by
  unfold put
  conv => rhs; rw [← D.compat S g, ← Category.assoc]
  congr 1
  apply pullback.hom_ext
  · change _ = (_ ≫ _) ≫ pt y (S.s j)
    rw [ch_pt]
    simp only [pr, pt, pullback.lift_fst, pullback.lift_snd, twice]
  · change _ = (_ ≫ _) ≫ pr y (S.s j)
    conv => rhs; rw [Category.assoc, ch_pr]
    simp only [pr, pullback.lift_snd_assoc, pullback.lift_snd]

lemma put_inj (p : W ⟶ P.left) (a b : W ⟶ y.family.E) ha hb i l e
    (h : D.put S p a ha i l e = D.put S p b hb i l e) : a = b := by
  unfold put at h
  have he : D.move p (l ≫ S.s i) (by simp [S.fac,e]) a ha =
      D.move p (l ≫ S.s i) (by simp [S.fac,e]) b hb := by
    have : Mono (D.inc S i) := (D.square S i).mono_snd_of_mono
    simpa only [pt,pullback.lift_fst] using
      congrArg (fun k => k ≫ pt y (S.s i)) ((cancel_mono (D.inc S i)).mp h)
  have t := D.twice p (l ≫ S.s i) p (by simp [S.fac,e]) (by simp [S.fac,e]) a ha
  simpa only [he,twice,same] using t.symm

lemma put_surj (p : W ⟶ P.left) (b : W ⟶ D.total S) (hb : b ≫ D.proj S = p ≫ f.left)
    i (l : W ⟶ C.X i) (e : p ≫ f.left = l ≫ C.f i) :
    ∃ a ha, D.put S p a ha i l e = b := by
  let k := (D.square S i).lift l b (e.symm.trans hb.symm)
  have hk : k ≫ pr y (S.s i) = l := IsPullback.lift_fst ..
  have hc : (k ≫ pt y (S.s i)) ≫ y.family.π = (l ≫ S.s i) ≫ y.along.left := by
    rw [Category.assoc,cond,← hk]; simp
  refine ⟨D.move (l ≫ S.s i) p (by simp [S.fac,e]) _ hc, D.above .., ?_⟩
  unfold put
  refine Eq.trans ?_ (show k ≫ D.inc S i = b from IsPullback.lift_snd ..)
  congr 1
  apply pullback.hom_ext
  · simp only [pullback.lift_fst,twice,same]
  · exact (pullback.lift_snd ..).trans hk.symm

lemma pack_exists (p : W ⟶ P.left) (a : W ⟶ y.family.E) (ha : a ≫ y.family.π = p ≫ y.along.left) :
    ∃ b : W ⟶ D.total S, ∀ i {V : Scheme.{u}} (k : V ⟶ W) l
      (e : k ≫ p ≫ f.left = l ≫ C.f i),
      k ≫ b = D.put S (k ≫ p) (k ≫ a) (by simp [ha]) i l (by rw [Category.assoc,e]) := by
  apply assemble (C := C)
  · intro i V k l e R m
    simp only [put_pre,Category.assoc]
  · intro i j g V k l e
    exact D.put_comp S _ _ _ g l (by rw [Category.assoc,e])

/-- Glue the local points to a point of the total scheme above the image of p. -/
def pack (p : W ⟶ P.left) a ha := (D.pack_exists S p a ha).choose

lemma pack_eq (p : W ⟶ P.left) a ha i (k : Z ⟶ W) l
    (e : k ≫ p ≫ f.left = l ≫ C.f i) :
    k ≫ D.pack S p a ha = D.put S (k ≫ p) (k ≫ a) (by simp [ha]) i l
      (by rw [Category.assoc,e]) :=
  (D.pack_exists S p a ha).choose_spec i k l e

lemma pack_proj (p : W ⟶ P.left) a ha :
    D.pack S p a ha ≫ D.proj S = p ≫ f.left := by
  apply local_ext (C := C) (p ≫ f.left)
  intro i V k l e
  rw [← Category.assoc,D.pack_eq S p a ha i k l e, put_proj, Category.assoc]

lemma pack_pre (p : W ⟶ P.left) a ha (m : Z ⟶ W) :
    m ≫ D.pack S p a ha = D.pack S (m ≫ p) (m ≫ a) (by simp [ha]) := by
  apply local_ext (C := C) ((m ≫ p) ≫ f.left)
  intro i V k l e
  rw [← Category.assoc,D.pack_eq S p a ha i (k ≫ m) l (by simp [Category.assoc] at e ⊢; exact e),
    D.pack_eq S _ _ _ i k l e]
  simp only [Category.assoc]

lemma pack_inj (p : W ⟶ P.left) {a b : W ⟶ y.family.E} {ha hb}
    (h : D.pack S p a ha = D.pack S p b hb) : a = b := by
  apply local_ext (C := C) (p ≫ f.left)
  intro i V k l e
  apply D.put_inj S (k ≫ p) _ _ (by simp [ha]) (by simp [hb]) i l (by rw [Category.assoc,e])
  rw [← D.pack_eq S p a ha i k l e, ← D.pack_eq S p b hb i k l e, h]

/-- Changing lifts by the descent datum gives the same point of the glued scheme. -/
lemma pack_move (p q : W ⟶ P.left) (e : p ≫ f.left = q ≫ f.left) a ha :
    D.pack S q (D.move p q e a ha) (D.above ..) = D.pack S p a ha := by
  apply local_ext (C := C) (p ≫ f.left)
  intro i V k l h
  rw [D.pack_eq S _ _ _ i k l (by rw [← e,h]), D.pack_eq S p a ha i k l h]
  simp only [put,pre,twice]

lemma pack_local (p : W ⟶ P.left) (b : W ⟶ D.total S) (hb : b ≫ D.proj S = p ≫ f.left)
    i (l : W ⟶ C.X i) (e : p ≫ f.left = l ≫ C.f i) :
    ∃ a ha, D.pack S p a ha = b := by
  obtain ⟨a,ha,rfl⟩ := D.put_surj S p b hb i l e
  refine ⟨a,ha,?_⟩
  have h := D.pack_eq S p a ha i (𝟙 W) l (by simp [e])
  simp only [Category.id_comp] at h
  exact h

/-- The unique local preimages agree under restriction and therefore glue. -/
lemma pack_surj (p : W ⟶ P.left) (b : W ⟶ D.total S) (hb : b ≫ D.proj S = p ≫ f.left) :
    ∃ a ha, D.pack S p a ha = b := by
  have L (i : C.I₀) {V : Scheme.{u}} (k : V ⟶ W) (l : V ⟶ C.X i)
      (e : k ≫ p ≫ f.left = l ≫ C.f i) : ∃ a ha, D.pack S (k ≫ p) a ha = k ≫ b :=
    D.pack_local S _ _ (by simp [hb]) i l (by rw [Category.assoc,e])
  let F := fun i {V} k l e => (L i (V := V) k l e).choose
  have H (i : C.I₀) {V : Scheme.{u}} (k : V ⟶ W) l (e : k ≫ p ≫ f.left = l ≫ C.f i) :
      ∃ ha, D.pack S (k ≫ p) (F i k l e) ha = k ≫ b := (L i k l e).choose_spec
  have G : ∃ a : W ⟶ y.family.E, ∀ i {V : Scheme.{u}} (k : V ⟶ W) l
      (e : k ≫ p ≫ f.left = l ≫ C.f i), k ≫ a = F i k l e := by
    apply assemble (C := C)
    · intro i V k l e R m
      obtain ⟨ha,h⟩ := H i k l e
      obtain ⟨hc,h'⟩ := H i (m ≫ k) (m ≫ l) (by simp [e])
      apply D.pack_inj S ((m ≫ k) ≫ p) (ha := by simp [ha]) (hb := hc)
      have z := congrArg (fun a => m ≫ a) h
      simp only [pack_pre,Category.assoc] at z
      rw [h']
      simp only [Category.assoc]
      exact z
    · intro i j g V k l e
      obtain ⟨ha,h⟩ := H i k l e
      obtain ⟨hc,h'⟩ := H j k (l ≫ C.trans g) (by simp [e])
      exact D.pack_inj S (k ≫ p) (h'.trans h.symm)
  obtain ⟨a,h⟩ := G
  have ha : a ≫ y.family.π = p ≫ y.along.left := by
    apply local_ext (C := C) (p ≫ f.left)
    intro i V k l e
    rw [← Category.assoc,h i k l e,← Category.assoc]
    exact (H i k l e).choose
  refine ⟨a,ha,?_⟩
  apply local_ext (C := C) (p ≫ f.left)
  intro i V k l e
  simp only [pack_pre,h i k l e]
  exact (H i k l e).choose_spec

def mark (p : W ⟶ P.left) :=
  D.pack S p ((p ≫ y.along.left) ≫ y.family.origin) (by simp [y.family.section_eq])

lemma mark_eq (p q : W ⟶ P.left) (e : p ≫ f.left = q ≫ f.left) :
    D.mark S p = D.mark S q := by
  unfold mark
  have h := D.pack_move S p q e ((p ≫ y.along.left) ≫ y.family.origin)
    (by simp [y.family.section_eq])
  simp only [marked] at h
  exact h.symm

lemma mark_pre (p : W ⟶ P.left) (m : Z ⟶ W) :
    m ≫ D.mark S p = D.mark S (m ≫ p) := by
  simp only [mark, pack_pre, Category.assoc]

lemma mark_compat {i j : C.I₀} (g : i ⟶ j) :
    C.trans g ≫ D.mark S (S.s j) = D.mark S (S.s i) := by
  rw [mark_pre]
  apply mark_eq
  simp [S.fac]

def origin : T.left ⟶ D.total S :=
  C.glueMorphismsOfLocallyDirected (fun i => D.mark S (S.s i)) (D.mark_compat S)

lemma origin_eq (i : C.I₀) : C.f i ≫ D.origin S = D.mark S (S.s i) :=
  C.map_glueMorphismsOfLocallyDirected (fun i => D.mark S (S.s i)) (D.mark_compat S) i

lemma origin_proj : D.origin S ≫ D.proj S = 𝟙 _ := by
  apply C.hom_ext
  intro i
  rw [← Category.assoc, origin_eq, mark, pack_proj, S.fac, Category.comp_id]

lemma origin_pack (p : W ⟶ P.left) : (p ≫ f.left) ≫ D.origin S = D.mark S p := by
  apply local_ext (C := C) (p ≫ f.left)
  intro i V k l e
  rw [← Category.assoc,e,Category.assoc,origin_eq,mark_pre,mark_pre]
  apply mark_eq
  simp [S.fac,e]

def obj : Object T where
  B := T
  along := 𝟙 _
  family := {
    E := D.total S
    π := D.proj S
    smooth := D.localProp S (@SmoothOfRelativeDimension 1) y.family.smooth
    proper := D.localProp S (@IsProper) y.family.proper
    geometric := D.geometric S
    origin := D.origin S
    section_eq := D.origin_proj S }

def unpack (p : W ⟶ P.left) b hb := (D.pack_surj S p b hb).choose

lemma unpack_above (p : W ⟶ P.left) b hb :
    D.unpack S p b hb ≫ y.family.π = p ≫ y.along.left :=
  (D.pack_surj S p b hb).choose_spec.choose

lemma pack_unpack (p : W ⟶ P.left) b hb :
    D.pack S p (D.unpack S p b hb) (D.unpack_above ..) = b :=
  (D.pack_surj S p b hb).choose_spec.choose_spec

lemma unpack_pack (p : W ⟶ P.left) a ha :
    D.unpack S p (D.pack S p a ha) (D.pack_proj ..) = a :=
  D.pack_inj S p (D.pack_unpack S p _ _)

lemma unpack_pre (p : W ⟶ P.left) b hb (m : Z ⟶ W) :
    m ≫ D.unpack S p b hb = D.unpack S (m ≫ p) (m ≫ b) (by simp [hb]) := by
  apply D.pack_inj S (m ≫ p) (ha := by rw [Category.assoc,unpack_above,Category.assoc])
    (hb := D.unpack_above ..)
  rw [← pack_pre,pack_unpack,pack_unpack]
  exact D.unpack_above S p b hb

lemma along_eq : (pull f (D.obj S)).along.left = f.left := by
  change (f ≫ 𝟙 T).left = _
  rw [Category.comp_id]

def comparison : Arrow (pull f (D.obj S)) y where
  hom := {
    app := fun p b hb => D.unpack S p b (by rw [along_eq] at hb; exact hb)
    above := fun _ _ _ => D.unpack_above ..
    natural := fun m p b hb => D.unpack_pre S p b _ m
    pointed := by
      intro W p
      simp only [along_eq]
      change D.unpack S p ((p ≫ f.left) ≫ D.origin S) _ = _
      simp only [origin_pack, mark, unpack_pack] }
  inv := {
    app := fun p a ha => D.pack S p a ha
    above := by intro W p a ha; rw [along_eq]; exact D.pack_proj S p a ha
    natural := fun m p a ha => D.pack_pre S p a ha m
    pointed := by
      intro W p
      rw [along_eq]
      exact (D.origin_pack S p).symm }
  left := Map.ext fun p b hb => D.pack_unpack S p b (by rw [along_eq] at hb; exact hb)
  right := Map.ext fun p a ha => D.unpack_pack S p a ha

lemma arrow_heq {V : Over base.{u}} {x x' z : Object V}
    (hx : x = x') {a : Arrow x z} {b : Arrow x' z}
    (h : ∀ {W} (i : W ⟶ V.left) p p' e e', HEq p p' →
      a.hom.app i p e = b.hom.app i p' e') : HEq a b := by
  subst x'
  have H : a.hom = b.hom := Map.ext fun i p e => h i p p e e HEq.rfl
  apply heq_of_eq
  refine Arrow.ext H ?_
  calc
    a.inv = a.inv.thenMap (b.hom.thenMap b.inv) := by rw [b.left]; rfl
    _ = (a.inv.thenMap a.hom).thenMap b.inv := by rw [H]; rfl
    _ = b.inv := by rw [a.right]; rfl

lemma comparison_eq (V : Over base) (p q : V ⟶ P) (e : p ≫ f = q ≫ f) :
    HEq (((D.comparison S).pre p).trans (D.d V p q e)) ((D.comparison S).pre q) := by
  apply arrow_heq (by rw [pullComp,pullComp,e])
  intro W k b b' hb hb' h
  have he : (k ≫ p.left) ≫ f.left = (k ≫ q.left) ≫ f.left := by
    simp only [Category.assoc]
    exact congrArg (fun a => k ≫ a.left) e
  have L : b ≫ D.proj S = (k ≫ p.left) ≫ f.left := by
    change b ≫ D.proj S = k ≫ p.left ≫ (pull f (D.obj S)).along.left at hb
    rw [along_eq] at hb
    exact hb.trans (Category.assoc ..).symm
  have r : b = b' := eq_of_heq h
  subst b'
  change (D.d V p q e).hom.app k (D.unpack S (k ≫ p.left) b L) _ =
    D.unpack S (k ≫ q.left) b (L.trans he)
  rw [evalAt]
  apply D.pack_inj S (k ≫ q.left) (ha := D.above ..) (hb := D.unpack_above ..)
  rw [pack_move,pack_unpack,pack_unpack]

end Datum

/-- Effective object descent for pointed elliptic families along any map with
Zariski-local sections. The opens admitting sections form a basis even on a non-affine T. -/
theorem effective :
  ∀ {T P : Over base.{u}} (f : P ⟶ T),
    (∀ t : T.left, ∃ O : T.left.Opens, t ∈ O ∧
      ∃ s : Over.mk (O.ι ≫ T.hom) ⟶ P, s ≫ f = Over.homMk O.ι rfl) →
    ∀ (y : Object P)
    (d : ∀ (V : Over base) (p q : V ⟶ P), p ≫ f = q ≫ f →
      Arrow (pull p y) (pull q y)),
    (∀ V p q e (W : Over base) (k : W ⟶ V),
      HEq ((d V p q e).pre k) (d W (k ≫ p) (k ≫ q) (by simp [e]))) →
    (∀ V p q r (e : p ≫ f = q ≫ f) (e' : q ≫ f = r ≫ f),
      (d V p q e).trans (d V q r e') = d V p r (e.trans e')) →
    ∃ (x : Object T) (a : Arrow (pull f x) y),
      ∀ V p q e, HEq ((a.pre p).trans (d V p q e)) (a.pre q) := by
  intro T P f hs y d hn hc
  let D : Datum f y := ⟨d,hn,hc⟩
  let I := {O : T.left.Opens // ∃ s : (O : Scheme) ⟶ P.left, s ≫ f.left = O.ι}
  let U : I → T.left.Opens := Subtype.val
  have cov : TopologicalSpace.IsOpenCover U := by
    apply top_unique
    intro t _
    obtain ⟨O,ht,s,h⟩ := hs t
    exact TopologicalSpace.Opens.mem_iSup.mpr
      ⟨⟨O,s.left,congrArg (fun g => g.left) h⟩,ht⟩
  let C := T.left.openCoverOfIsOpenCover U cov
  let : Preorder C.I₀ := (inferInstance : Preorder I)
  let : C.LocallyDirected := by
    apply Scheme.Cover.LocallyDirected.ofIsBasisOpensRange
    · intro i j
      change i ≤ j ↔ (U i).ι.opensRange ≤ (U j).ι.opensRange
      rw [Scheme.Opens.opensRange_ι,Scheme.Opens.opensRange_ι]
      rfl
    · apply TopologicalSpace.Opens.isBasis_iff_nbhd.mpr
      intro V t ht
      obtain ⟨O,hO,s,h⟩ := hs t
      have hh : s.left ≫ f.left = O.ι := congrArg (fun g => g.left) h
      let i : I := ⟨O ⊓ V,T.left.homOfLE inf_le_left ≫ s.left,
        by rw [Category.assoc, hh, Scheme.homOfLE_ι]⟩
      refine ⟨O ⊓ V, ⟨i,?_⟩, ⟨hO,ht⟩, inf_le_right⟩
      exact Scheme.Opens.opensRange_ι _
  let S : Sections f C := {
    s := fun i => (show I from i).property.choose
    fac := fun i => (show I from i).property.choose_spec }
  exact ⟨D.obj S, D.comparison S, D.comparison_eq S⟩

end GeoVolumeTwo.EllipticOpenDescent
