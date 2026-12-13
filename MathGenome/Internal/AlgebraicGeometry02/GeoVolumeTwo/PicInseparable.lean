import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.PicFunctor
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MODA02
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.RigidPic
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.DES02
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.PolarOpen
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.PicInseparable
import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective

/-!
## Descent of a geometric Picard component through a purely inseparable extension

For MOD09, paper.tex 2915–2928. We use the graph of the descent datum on
generalized points (compare Stacks Project, tag 023U). Equality of classes
over the common base defines this graph. Its lifting property follows from
the geometric fibre criterion, even on nonreduced tests.

We descend all affine opens by DES02. Their inclusions descend by the
effective epimorphism property and remain open immersions by flat descent.
The underlying bijections preserve local directedness, so the colimit of
this diagram is a scheme. The comparison to its base change is bijective
and locally an open immersion. Finally we descend the universal rigidified
class and the clopen incidence loci.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Specs.GeoVolumeTwo.RelSpec GeoVolumeTwo.DES02
universe u
noncomputable section
namespace GeoVolumeTwo.PicInseparable
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

section
variable {Y B S : Scheme.{u}}

abbrev O (i : Y.affineOpens) : Scheme.{u} := i.val.toScheme
abbrev inc (i : Y.affineOpens) : O i ⟶ Y := i.val.ι
abbrev sub {i j : Y.affineOpens} (f : i ⟶ j) : O i ⟶ O j := Y.homOfLE (leOfHom f)

lemma sub_inc {i j : Y.affineOpens} (f : i ⟶ j) : sub f ≫ inc j = inc i :=
  Scheme.homOfLE_ι _ _

lemma refineOpen {i j : Y.affineOpens} (x : O i) (y : O j) (e : inc i x = inc j y) :
    ∃ (l : Y.affineOpens) (f : l ⟶ i) (g : l ⟶ j) (z : O l), sub f z = x ∧ sub g z = y := by
  have hx : inc i x ∈ i.val ⊓ j.val := ⟨x.2, by rw [e]; exact y.2⟩
  obtain ⟨_,⟨V,hV,rfl⟩,hz,h⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open hx
    (i.val ⊓ j.val).isOpen
  have hh : V ≤ i.val ⊓ j.val := h
  refine ⟨⟨V,hV⟩, homOfLE (hh.trans inf_le_left), homOfLE (hh.trans inf_le_right),
    ⟨_,hz⟩, ?_, ?_⟩
  · apply (inc i).isOpenEmbedding.injective
    rw [← Scheme.Hom.comp_apply,sub_inc]; rfl
  apply (inc j).isOpenEmbedding.injective
  rw [← Scheme.Hom.comp_apply,sub_inc]; exact e

lemma allCover (x : Y) : ∃ i : Y.affineOpens, x ∈ Set.range (inc i) := by
  obtain ⟨_,⟨V,hV,rfl⟩,hx,_⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ x) isOpen_univ
  exact ⟨⟨V,hV⟩,⟨x,hx⟩,rfl⟩

def opensCover (Y : Scheme.{u}) : Y.OpenCover :=
  .mkOfCovers Y.affineOpens O inc allCover (fun _ => inferInstance)

lemma directed (F : Y.affineOpens ⥤ Scheme.{u}) (q : ∀ i, O i ⟶ F.obj i)
    (bij : ∀ i, Function.Bijective (q i))
    (nat : ∀ {i j} (f : i ⟶ j), sub f ≫ q j = q i ≫ F.map f) :
    (F ⋙ Scheme.forget).IsLocallyDirected := by
  constructor
  intro i j k f g x y e
  obtain ⟨a,rfl⟩ := (bij i).2 x
  obtain ⟨b,rfl⟩ := (bij j).2 y
  change F.map f (q i a) = F.map g (q j b) at e
  rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ← nat, ← nat,
    Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at e
  have eq := congrArg (inc k) ((bij k).1 e)
  rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, sub_inc, sub_inc] at eq
  obtain ⟨l,v,w,z,rfl,rfl⟩ := refineOpen a b eq
  refine ⟨l,v,w,q l z,?_,?_⟩
  · exact congrArg (fun m : O l ⟶ F.obj i => m z) (nat v).symm
  · exact congrArg (fun m : O l ⟶ F.obj j => m z) (nat w).symm

lemma glueCompatible {X : Scheme.{u}} (g : ∀ i : Y.affineOpens, O i ⟶ X)
    (nat : ∀ {i j} (f : i ⟶ j), sub f ≫ g j = g i) :
    ∃ p : Y ⟶ X, ∀ i, inc i ≫ p = g i := by
  have H (i j : Y.affineOpens) : pullback.fst (inc i) (inc j) ≫ g i =
      pullback.snd (inc i) (inc j) ≫ g j := by
    let a := pullback.fst (inc i) (inc j)
    let b := pullback.snd (inc i) (inc j)
    let W := pullback (inc i) (inc j)
    let I := Σ l : Y.affineOpens, (l ⟶ i) × (l ⟶ j)
    let t (l : I) : O l.1 ⟶ W := pullback.lift (sub l.2.1) (sub l.2.2) (by rw [sub_inc,sub_inc])
    have op (l : I) : IsOpenImmersion (t l) := by
      have : IsOpenImmersion (t l ≫ a) := by rw [show t l ≫ a = sub l.2.1 from pullback.lift_fst ..]; infer_instance
      exact IsOpenImmersion.of_comp _ a
    have cov (x : W) : ∃ l, x ∈ Set.range (t l) := by
      obtain ⟨l,f,h,z,hz,_⟩ := refineOpen (a x) (b x) (by
        rw [← Scheme.Hom.comp_apply,← Scheme.Hom.comp_apply]; exact congrArg
          (fun m : W ⟶ Y => m x) pullback.condition)
      refine ⟨⟨l,f,h⟩,z,a.isOpenEmbedding.injective ?_⟩
      rw [← Scheme.Hom.comp_apply]; simpa [t,a] using hz
    let C : W.OpenCover := .mkOfCovers I (fun l => O l.1) t cov op
    apply C.hom_ext
    intro l
    change t l ≫ a ≫ g i = t l ≫ b ≫ g j
    simp [t,a,b,nat]
  exact ⟨(opensCover Y).glueMorphisms g H,(opensCover Y).ι_glueMorphisms g H⟩

/-- The descended affine pieces glue compatibly with base change. -/
lemma glueBase (F : Y.affineOpens ⥤ Scheme.{u}) [∀ {i j} (f : i ⟶ j), IsOpenImmersion (F.map f)]
    (q : ∀ i, O i ⟶ F.obj i) (bij : ∀ i, Function.Bijective (q i))
    (nat : ∀ {i j} (f : i ⟶ j), sub f ≫ q j = q i ≫ F.map f)
    (d : Y ⟶ B) (p : B ⟶ S) [UniversallyInjective p]
    (s : ∀ i, F.obj i ⟶ S) (sn : ∀ {i j} (f : i ⟶ j), F.map f ≫ s j = s i)
    (sq : ∀ i, IsPullback (q i) (inc i ≫ d) (s i) p) :
    ∃ (X : Scheme.{u}) (r : Y ⟶ X) (t : X ⟶ S), IsPullback r d t p ∧
      ∀ i, ∃ m : F.obj i ⟶ X, IsOpenImmersion m ∧ inc i ≫ r = q i ≫ m := by
  have := directed F q bij nat
  let X := colimit F
  let t : X ⟶ S := colimit.desc F ⟨S, ⟨s,by intros; simp [sn]⟩⟩
  have ht (i) : colimit.ι F i ≫ t = s i := colimit.ι_desc _ _
  obtain ⟨r,hr⟩ := glueCompatible (fun i => q i ≫ colimit.ι F i) (by
    intro i j f
    rw [← Category.assoc,nat,Category.assoc,colimit.w])
  have e : r ≫ t = d ≫ p := by
    apply (opensCover Y).hom_ext
    intro i
    change inc i ≫ r ≫ t = inc i ≫ d ≫ p
    rw [← Category.assoc,hr,Category.assoc,ht,(sq i).w,Category.assoc]
  refine ⟨X,r,t,?_,fun i => ⟨_,inferInstance,hr i⟩⟩
  have inj : Function.Injective r := by
    intro x y he
    obtain ⟨i,a,rfl⟩ := allCover x
    obtain ⟨j,b,rfl⟩ := allCover y
    rw [← Scheme.Hom.comp_apply,← Scheme.Hom.comp_apply,hr,hr,
      Scheme.Hom.comp_apply,Scheme.Hom.comp_apply] at he
    obtain ⟨l,f,g,z,hz,hz'⟩ := (Scheme.IsLocallyDirected.ι_eq_ι_iff F).mp he
    obtain ⟨w,rfl⟩ := (bij l).2 z
    rw [← Scheme.Hom.comp_apply,← nat,Scheme.Hom.comp_apply] at hz hz'
    rw [← (bij i).1 hz, ← (bij j).1 hz',← Scheme.Hom.comp_apply,← Scheme.Hom.comp_apply,
      sub_inc,sub_inc]
  have sur : Function.Surjective r := by
    intro x
    obtain ⟨i,a,rfl⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective F x
    obtain ⟨z,rfl⟩ := (bij i).2 a
    exact ⟨inc i z,by rw [← Scheme.Hom.comp_apply,hr,Scheme.Hom.comp_apply]⟩
  let w := pullback.lift r d e
  have wf : w ≫ pullback.fst t p = r := pullback.lift_fst ..
  have winj : Function.Injective w := fun x y h => inj (by
    rw [← wf,Scheme.Hom.comp_apply,Scheme.Hom.comp_apply,h])
  have ws : Surjective w := by
    constructor
    intro x
    obtain ⟨y,hy⟩ := sur (pullback.fst t p x)
    have : UniversallyInjective (pullback.fst t p) := MorphismProperty.pullback_fst (P := @UniversallyInjective) _ _ inferInstance
    exact ⟨y,(pullback.fst t p).injective (by rw [← Scheme.Hom.comp_apply,wf,hy])⟩
  have wo : IsOpenImmersion w := by
    apply IsOpenImmersion.of_openCover_source w (opensCover Y) winj
    intro i
    change IsOpenImmersion (inc i ≫ w)
    have h : IsPullback (q i) (inc i ≫ d) (colimit.ι F i ≫ t) p := by rw [ht]; exact sq i
    have hh := IsPullback.of_bot (show IsPullback (q i)
        ((inc i ≫ w) ≫ pullback.snd t p) (colimit.ι F i ≫ t) p by
          rw [Category.assoc,show w ≫ pullback.snd t p = d from pullback.lift_snd ..]; exact h)
      (by rw [Category.assoc,wf,hr] : q i ≫ colimit.ι F i = (inc i ≫ w) ≫ pullback.fst t p)
      (IsPullback.of_hasPullback _ _)
    exact MorphismProperty.of_isPullback (P := @IsOpenImmersion) hh inferInstance
  have : IsIso w := (isIso_iff_isOpenImmersion_and_surjective _).mpr ⟨wo,ws⟩
  exact IsPullback.of_iso_pullback ⟨e⟩ (asIso w) wf (pullback.lift_snd ..)

/-- A descent datum on Y over B, preserving the underlying point of Y. -/
structure Action (d : Y ⟶ B) (p : B ⟶ S) where
  rel {Z : Scheme.{u}} : (Z ⟶ Y) → (Z ⟶ Y) → Prop
  base {Z : Scheme.{u}} {x y : Z ⟶ Y} : rel x y → x ≫ d ≫ p = y ≫ d ≫ p
  lift {Z : Scheme.{u}} (x : Z ⟶ Y) (b : Z ⟶ B) :
    x ≫ d ≫ p = b ≫ p → ∃! y : Z ⟶ Y, y ≫ d = b ∧ rel x y
  natural {Z W : Scheme.{u}} {x y : Z ⟶ Y} : rel x y → ∀ a : W ⟶ Z, rel (a ≫ x) (a ≫ y)
  symm {Z : Scheme.{u}} {x y : Z ⟶ Y} : rel x y → rel y x
  trans {Z : Scheme.{u}} {x y z : Z ⟶ Y} : rel x y → rel y z → rel x z
  points {Z : Scheme.{u}} {x y : Z ⟶ Y} : rel x y → ∀ z : Z, x z = y z

variable {d : Y ⟶ B} {p : B ⟶ S} (R : Action d p)

def patch [IsAffine B] (d : Y ⟶ B) (i : Y.affineOpens) : Aff B :=
  have : IsAffine (O i) := i.property
  ⟨Over.mk (inc i ≫ d),inferInstanceAs (IsAffineHom (inc i ≫ d))⟩

/-- Restrict the graph to an affine open. Point invariance ensures the lift stays in the open. -/
def datum [IsAffine B] (i : Y.affineOpens) :
    Datum (fun _ : PUnit.{1} => p) (fun _ => patch d i) where
  rel := fun {_ _ _} x y => R.rel (x ≫ inc i) (y ≫ inc i)
  base := by
    intro Z _ _ x y h
    simpa only [patch,Over.mk_hom,Category.assoc] using R.base h
  lift := by
    intro Z _ _ x b h
    obtain ⟨y,⟨hy,hr⟩,hu⟩ := R.lift (x ≫ inc i) b (by simpa only [patch,Over.mk_hom,Category.assoc] using h)
    have hyi : Set.range y ⊆ Set.range (inc i) := by
      rintro _ ⟨z,rfl⟩
      exact ⟨x z,R.points hr z⟩
    let l := IsOpenImmersion.lift (inc i) y hyi
    have hl : l ≫ inc i = y := IsOpenImmersion.lift_fac ..
    refine ⟨l,⟨?_,by rw [hl]; exact hr⟩,?_⟩
    · change l ≫ inc i ≫ d = b
      rw [← Category.assoc,hl,hy]
    · rintro w ⟨hw,hw'⟩
      apply (cancel_mono (inc i)).mp
      rw [hl]
      exact hu _ ⟨by rw [Category.assoc]; exact hw,hw'⟩
  natural := by
    intro Z W _ _ x y h a
    rw [Category.assoc,Category.assoc]
    exact R.natural h a
  symm := by intro _ _ _ _ _ h; exact R.symm h
  trans := by intro _ _ _ _ _ _ _ h l; exact R.trans h l

lemma singleton {U V : Scheme.{u}} (f : U ⟶ V) [Flat f] [Surjective f] [QuasiCompact f] :
    Presieve.ofArrows (fun _ : PUnit.{1} => U) (fun _ => f) ∈ Scheme.fpqcPrecoverage V := by
  rw [Presieve.ofArrows_pUnit]
  exact f.singleton_mem_fpqcPrecoverage

structure Piece (R : Action d p) (i : Y.affineOpens) where
  X : Scheme.{u}
  q : O i ⟶ X
  s : X ⟶ S
  sq : IsPullback q (inc i ≫ d) s p
  exactRel {Z : Scheme.{u}} (x y : Z ⟶ O i) :
    R.rel (x ≫ inc i) (y ≫ inc i) ↔ x ≫ q = y ≫ q

include R in
lemma pieces [IsAffine B] [Flat p] [Surjective p] [QuasiCompact p]
    (eff : Specs.GeoVolumeTwo.DES02.effective.{u,0}) (i : Y.affineOpens) :
    Nonempty (Piece R i) := by
  obtain ⟨A,⟨h⟩⟩ := (eff.2.2.2.2.2 _ (singleton p)).2.1 _ (datum R i)
  exact ⟨A.obj.left,h.p PUnit.unit,A.obj.hom,h.square _,fun x y =>
    h.exactRel (i := PUnit.unit) (j := PUnit.unit) x y⟩

variable [Flat p] [Surjective p] [QuasiCompact p] [UniversallyInjective p]
variable {R} (C : ∀ i, Piece R i)

instance Piece.flat {i} (c : Piece R i) : Flat c.q :=
  MorphismProperty.of_isPullback (P := @Flat) c.sq.flip inferInstance
instance Piece.surj {i} (c : Piece R i) : Surjective c.q :=
  MorphismProperty.of_isPullback (P := @Surjective) c.sq.flip inferInstance
instance Piece.qc {i} (c : Piece R i) : QuasiCompact c.q :=
  MorphismProperty.of_isPullback (P := @QuasiCompact) c.sq.flip inferInstance
instance Piece.inj {i} (c : Piece R i) : UniversallyInjective c.q :=
  MorphismProperty.of_isPullback (P := @UniversallyInjective) c.sq.flip inferInstance

omit [UniversallyInjective p] in
section
lemma changePiece {i j : Y.affineOpens} (f : i ⟶ j) :
    ∃ a : (C i).X ⟶ (C j).X, (C i).q ≫ a = sub f ≫ (C j).q := by
  suffices h : ∀ {Z : Scheme.{u}} (x y : Z ⟶ O i), x ≫ (C i).q = y ≫ (C i).q →
      x ≫ sub f ≫ (C j).q = y ≫ sub f ≫ (C j).q from
    ⟨EffectiveEpi.desc _ _ h,EffectiveEpi.fac _ _ h⟩
  intro Z x y h
  rw [← Category.assoc,← Category.assoc,← (C j).exactRel,Category.assoc,Category.assoc,
    sub_inc]
  exact ((C i).exactRel ..).mpr h

def diagram : Y.affineOpens ⥤ Scheme.{u} where
  obj i := (C i).X
  map f := (changePiece C f).choose
  map_id i := by
    apply (cancel_epi (C i).q).mp
    rw [(changePiece C _).choose_spec,Category.comp_id]
    have e : sub (𝟙 i) = 𝟙 _ := (cancel_mono (inc i)).mp (by rw [sub_inc,Category.id_comp])
    rw [e,Category.id_comp]
  map_comp {i j l} f g := by
    apply (cancel_epi (C i).q).mp
    rw [(changePiece C _).choose_spec,← Category.assoc,(changePiece C _).choose_spec,
      Category.assoc,(changePiece C _).choose_spec,← Category.assoc]
    have e : sub (f ≫ g) = sub f ≫ sub g :=
      (cancel_mono (inc l)).mp (by rw [Category.assoc,sub_inc,sub_inc,sub_inc])
    rw [e]

lemma changeNat {i j : Y.affineOpens} (f : i ⟶ j) :
    sub f ≫ (C j).q = (C i).q ≫ (diagram C).map f := (changePiece C f).choose_spec.symm

lemma changeBase {i j : Y.affineOpens} (f : i ⟶ j) :
    (diagram C).map f ≫ (C j).s = (C i).s := by
  apply (cancel_epi (C i).q).mp
  rw [← Category.assoc,← changeNat,Category.assoc,(C j).sq.w,(C i).sq.w,
    ← Category.assoc,← Category.assoc,sub_inc]

instance changeOpen {i j : Y.affineOpens} (f : i ⟶ j) :
    IsOpenImmersion ((diagram C).map f) := by
  have h : IsPullback (C i).q (sub f ≫ inc j ≫ d) ((diagram C).map f ≫ (C j).s) p := by
    rw [changeBase,← Category.assoc,sub_inc]
    exact (C i).sq
  have hh := IsPullback.of_bot h (changeNat C f).symm (C j).sq
  exact MorphismProperty.of_isPullback_of_descendsAlong (P := @IsOpenImmersion)
    (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) hh.flip
    ⟨⟨inferInstance,inferInstance⟩,inferInstance⟩ inferInstance

end

include C in
lemma gluePieces :
    ∃ (X : Scheme.{u}) (r : Y ⟶ X) (t : X ⟶ S), IsPullback r d t p ∧
      ∀ (i : Y.affineOpens) {Z : Scheme.{u}} (x y : Z ⟶ O i),
        R.rel (x ≫ inc i) (y ≫ inc i) ↔ x ≫ inc i ≫ r = y ≫ inc i ≫ r := by
  obtain ⟨X,r,t,h,m⟩ := glueBase (diagram C) (fun i => (C i).q)
    (fun i => ⟨(C i).q.injective,(C i).q.surjective⟩) (changeNat C) d p
    (fun i => (C i).s) (changeBase C) (fun i => (C i).sq)
  refine ⟨X,r,t,h,fun i Z x y => ?_⟩
  obtain ⟨l,hl,el⟩ := m i
  rw [el,← Category.assoc,← Category.assoc,cancel_mono,(C i).exactRel]

end

open GeoVolumeTwo.PicDeformation GeoVolumeTwo.Rigid GeoVolumeTwo.TranslationKernel
open scoped MonObj GrpObj
variable {k : Type u} [Field k] {A D T U V Y B S X : SchemeOverRing k} [GrpObj A]
variable (law : Specs.GeoVolumeTwo.PicFunctor.functorial.{u})

def UniqueClass (d : Y ⟶ B) (L : P A Y) : Prop :=
  ∀ (T : SchemeOverRing k) (x y : T ⟶ Y), x ≫ d = y ≫ d → pull x L = pull y L → x = y

def Transfer (d : Y ⟶ B) (L : P A Y) (p : B ⟶ S) : Prop :=
  ∀ (T : SchemeOverRing k) (x : T ⟶ Y) (b : T ⟶ B), x ≫ d ≫ p = b ≫ p →
    ∃ y : T ⟶ Y, y ≫ d = b ∧ pull x L = pull y L

/-- Compare pullbacks on the slice over k, allowing an arbitrary scheme as the test source. -/
def Graph (d : Y ⟶ B) (L : P A Y) (p : B ⟶ S) {Z : Scheme.{u}} (x y : Z ⟶ Y.left) :=
  x ≫ d.left ≫ p.left = y ≫ d.left ≫ p.left ∧
    ∀ (T : SchemeOverRing k) (f : T.left ⟶ Z) (a b : T ⟶ Y),
      a.left = f ≫ x → b.left = f ≫ y → pull a L = pull b L

variable {d : Y ⟶ B} {L : P A Y} {p : B ⟶ S}

lemma overBase {Z : Scheme.{u}} {x y : Z ⟶ Y.left} (e : x ≫ d.left ≫ p.left =
    y ≫ d.left ≫ p.left) : x ≫ Y.hom = y ≫ Y.hom := by
  simpa only [Category.assoc,Over.w] using congrArg (fun m => m ≫ S.hom) e

include law in
lemma graphOf {x y : T ⟶ Y} (e : x ≫ d ≫ p = y ≫ d ≫ p) (h : pull x L = pull y L) :
    Graph d L p x.left y.left := by
  refine ⟨congrArg Over.Hom.left e,?_⟩
  intro U f a b ha hb
  let g : U ⟶ T := Over.homMk f (by rw [← Over.w x,← Category.assoc,← ha,Over.w])
  rw [show a = g ≫ x from Over.OverMorphism.ext ha,show b = g ≫ y from Over.OverMorphism.ext hb,
    (law _ _ _).2,(law _ _ _).2,h]

lemma fieldInj (p : B ⟶ S) [UniversallyInjective p.left] (K : Type u) [Field K] :
    Function.Injective (fun x : Spec (CommRingCat.of K) ⟶ B.left => x ≫ p.left) :=
  by
    have h : ∀ (K : Type u) [Field K], Function.Injective (fun x : Spec (CommRingCat.of K) ⟶ B.left => x ≫ p.left) :=
      ((tfae_universallyInjective p.left).out 1 2).mp (inferInstance : UniversallyInjective p.left)
    exact h K

def action (law : Specs.GeoVolumeTwo.PicFunctor.functorial.{u}) [UniversallyInjective p.left]
    (hu : UniqueClass d L) (ht : Transfer d L p) : Action d.left p.left where
  rel := Graph d L p
  base h := h.1
  natural := by
    intro Z W x y h a
    refine ⟨by rw [Category.assoc,Category.assoc,h.1],fun T f b c hb hc =>
      h.2 T (f ≫ a) b c (by rw [Category.assoc,hb]) (by rw [Category.assoc,hc])⟩
  symm := by
    intro Z x y h
    exact ⟨h.1.symm,fun T f a b ha hb => (h.2 T f b a hb ha).symm⟩
  trans := by
    intro Z x y z h l
    refine ⟨h.1.trans l.1,?_⟩
    intro T f a c ha hc
    let b : T ⟶ Y := Over.homMk (f ≫ y) (by
      rw [Category.assoc,← overBase h.1,← Category.assoc,← ha,Over.w])
    exact (h.2 T f a b ha rfl).trans (l.2 T f b c rfl hc)
  lift := by
    intro Z x b h
    let T : SchemeOverRing k := Over.mk (x ≫ Y.hom)
    let a : T ⟶ Y := Over.homMk x
    let c : T ⟶ B := Over.homMk b (by
      simpa only [T,Over.mk_hom,Category.assoc,Over.w] using congrArg (fun m => m ≫ S.hom) h.symm)
    obtain ⟨y,hy,ey⟩ := ht T a c (Over.OverMorphism.ext h)
    refine ⟨y.left,⟨congrArg Over.Hom.left hy,graphOf law
      (show a ≫ d ≫ p = y ≫ d ≫ p by rw [← Category.assoc y,hy]; exact Over.OverMorphism.ext h) ey⟩,?_⟩
    rintro z ⟨hz,ez⟩
    let w : T ⟶ Y := Over.homMk z (overBase ez.1.symm)
    exact congrArg Over.Hom.left (hu T w y (by rw [hy]; exact Over.OverMorphism.ext hz)
      ((ez.2 T (𝟙 _) a w (Category.id_comp _).symm (Category.id_comp _).symm).symm.trans ey))
  points := by
    intro Z x y h z
    let f := Z.fromSpecResidueField z
    let T : SchemeOverRing k := Over.mk ((f ≫ x) ≫ Y.hom)
    let a : T ⟶ Y := Over.homMk (f ≫ x)
    let b : T ⟶ Y := Over.homMk (f ≫ y) (by rw [Category.assoc,← overBase h.1,← Category.assoc]; rfl)
    have e : a ≫ d = b ≫ d := by
      apply Over.OverMorphism.ext
      apply fieldInj p (Z.residueField z)
      change ((f ≫ x) ≫ d.left) ≫ p.left = ((f ≫ y) ≫ d.left) ≫ p.left
      simp only [Category.assoc,h.1]
    have eq : f ≫ x = f ≫ y := congrArg Over.Hom.left (hu T a b e (h.2 T f a b rfl rfl))
    have h0 := congrArg (fun m : T.left ⟶ Y.left => m (IsLocalRing.closedPoint _)) eq
    change x (f (IsLocalRing.closedPoint _)) = y (f (IsLocalRing.closedPoint _)) at h0
    rw [show f (IsLocalRing.closedPoint _) = z from Z.fromSpecResidueField_apply z _] at h0
    exact h0

universe v
include law in
lemma separated (desc : Specs.GeoVolumeTwo.RigidPic.descent.{u,v}) (hA : IsAbelianVariety A)
    {I : Type v} {W : I → SchemeOverRing k} (f : ∀ i, W i ⟶ T)
    (hf : Presieve.ofArrows (fun i => (W i).left) (fun i => (f i).left) ∈
      Scheme.fpqcPrecoverage T.left)
    (a b : P A T) (h : ∀ i, pull (f i) a = pull (f i) b) : a = b := by
  have := hA.1
  have := hA.2
  have H (i j : I) (V : SchemeOverRing k) (r : V ⟶ W i) (s : V ⟶ W j)
      (e : r ≫ f i = s ≫ f j) : pull r (pull (f i) b) = pull s (pull (f j) b) := by
    rw [← (law _ _ _).2,← (law _ _ _).2,e]
  exact (desc (groupUnit A) f hf (fun i => pull (f i) b) H).unique h (fun _ => rfl)

variable (desc : Specs.GeoVolumeTwo.RigidPic.descent.{u,0}) (hA : IsAbelianVariety A)

include law desc hA in
/-- Check compatibility locally on the inverse images of affine opens of Y, then use fpqc descent. -/
lemma descendClass (big : Specs.GeoVolumeTwo.RigidPic.descent.{u,u})
    (r : Y ⟶ X) [Flat r.left] [Surjective r.left] [QuasiCompact r.left]
    [UniversallyInjective r.left] (L : P A Y)
    (he : ∀ (i : Y.left.affineOpens) {Z : Scheme.{u}} (x y : Z ⟶ O i),
      x ≫ inc i ≫ r.left = y ≫ inc i ≫ r.left → Graph d L p (x ≫ inc i) (y ≫ inc i)) :
    ∃ M : P A X, pull r M = L := by
  have := hA.1
  have := hA.2
  suffices H : ∀ (T : SchemeOverRing k) (a b : T ⟶ Y), a ≫ r = b ≫ r → pull a L = pull b L by
    obtain ⟨M,hM,_⟩ := desc (groupUnit A) (U := fun _ : PUnit.{1} => Y) (fun _ => r)
      (singleton r.left) (fun _ => L) (fun _ _ => H)
    exact ⟨M,hM PUnit.unit⟩
  intro T a b e
  let C := (opensCover Y.left).pullback₁ a.left
  let W (i : C.I₀) : SchemeOverRing k := Over.mk (C.f i ≫ T.hom)
  let f (i : C.I₀) : W i ⟶ T := Over.homMk (C.f i)
  apply separated law big hA f (Scheme.zariskiPrecoverage_le_fpqcPrecoverage _ C.mem₀)
  intro i
  let x := (opensCover Y.left).pullbackHom a.left i
  have hx : x ≫ inc i = C.f i ≫ a.left := (opensCover _).pullbackHom_map _ _
  have eq : a.left ≫ r.left = b.left ≫ r.left := congrArg Over.Hom.left e
  have subr : Set.range (C.f i ≫ b.left) ⊆ Set.range (inc i) := by
    rintro _ ⟨z,rfl⟩
    refine ⟨x z,r.left.injective ?_⟩
    have ee : (x ≫ inc i) ≫ r.left = (C.f i ≫ b.left) ≫ r.left := by rw [hx,Category.assoc,Category.assoc,eq]
    exact congrArg (fun g : C.X i ⟶ X.left => g z) ee
  let y := IsOpenImmersion.lift (inc i) _ subr
  have hy : y ≫ inc i = C.f i ≫ b.left := IsOpenImmersion.lift_fac ..
  have h := he i x y (by rw [← Category.assoc,hx,← Category.assoc y,hy,
    Category.assoc,Category.assoc,eq])
  rw [← (law _ _ _).2,← (law _ _ _).2]
  exact h.2 (W i) (𝟙 _) (f i ≫ a) (f i ≫ b) (by rw [Category.id_comp,hx]; rfl)
    (by rw [Category.id_comp,hy]; rfl)

def InClass (s : X ⟶ S) (M : P A X) (t : T ⟶ S) (N : P A T) : Prop :=
  ∃ x : T ⟶ X, x ≫ s = t ∧ pull x M = N

def ClopenClass (s : X ⟶ S) (M : P A X) : Prop :=
  ∀ (T : SchemeOverRing k) (t : T ⟶ S) (N : P A T),
    ∃ (Z : SchemeOverRing k) (r : Z ⟶ T), IsOpenImmersion r.left ∧
      IsClosedImmersion r.left ∧ ∀ (U : SchemeOverRing k) (f : U ⟶ T),
        (∃ l, l ≫ r = f) ↔ InClass s M (f ≫ t) (pull f N)

variable {s : X ⟶ S} {M : P A X} {r : Y ⟶ X}

lemma liftOver (sq : IsPullback r.left d.left s.left p.left)
    (x : T ⟶ X) (b : T ⟶ B) (e : x ≫ s = b ≫ p) :
    ∃ y : T ⟶ Y, y ≫ r = x ∧ y ≫ d = b := by
  have h : x.left ≫ s.left = b.left ≫ p.left := congrArg Over.Hom.left e
  refine ⟨Over.homMk (sq.lift _ _ h) ?_,Over.OverMorphism.ext (sq.lift_fst ..),
    Over.OverMorphism.ext (sq.lift_snd ..)⟩
  rw [← Over.w r,← Category.assoc,sq.lift_fst,Over.w]

include law in
lemma after (sq : IsPullback r.left d.left s.left p.left) (h : pull r M = L)
    (b : T ⟶ B) (N : P A T) : InClass s M (b ≫ p) N ↔ InClass d L b N := by
  constructor
  · rintro ⟨x,hx,ex⟩
    obtain ⟨y,hy,ey⟩ := liftOver sq x b hx
    exact ⟨y,ey,by rw [← h,← (law _ _ _).2,hy,ex]⟩
  · rintro ⟨y,rfl,hy⟩
    have e : r ≫ s = d ≫ p := Over.OverMorphism.ext sq.w
    exact ⟨y ≫ r,by rw [Category.assoc,e,Category.assoc],by rw [(law _ _ _).2,h,hy]⟩

lemma coverBase (t : T ⟶ S) (p : B ⟶ S) [Flat p.left] [Surjective p.left]
    [IsFinite p.left] [UniversallyInjective p.left] :
    ∃ (U : SchemeOverRing k) (a : U ⟶ T) (b : U ⟶ B), a ≫ t = b ≫ p ∧
      Flat a.left ∧ Surjective a.left ∧ IsFinite a.left ∧ UniversallyInjective a.left := by
  let U : SchemeOverRing k := Over.mk (pullback.fst t.left p.left ≫ T.hom)
  let a : U ⟶ T := Over.homMk (pullback.fst _ _)
  let b : U ⟶ B := Over.homMk (pullback.snd t.left p.left) (by
    change _ = pullback.fst t.left p.left ≫ T.hom
    rw [← Over.w p,← Over.w t,← Category.assoc,← pullback.condition,Category.assoc])
  refine ⟨U,a,b,Over.OverMorphism.ext pullback.condition,?_,?_,?_,?_⟩
  · exact MorphismProperty.pullback_fst (P := @Flat) t.left p.left inferInstance
  · exact MorphismProperty.pullback_fst (P := @Surjective) t.left p.left inferInstance
  · exact MorphismProperty.pullback_fst (P := @IsFinite) t.left p.left inferInstance
  · exact MorphismProperty.pullback_fst (P := @UniversallyInjective) t.left p.left inferInstance

include law in
lemma uniqueDown [Flat p.left] [Surjective p.left] [IsFinite p.left] [UniversallyInjective p.left]
    (sq : IsPullback r.left d.left s.left p.left) (h : pull r M = L)
    (hu : UniqueClass d L) : UniqueClass s M := by
  intro T x y e l
  obtain ⟨U,a,b,ea,ha,hs,hf,_⟩ := coverBase (x ≫ s) p
  obtain ⟨v,hv,ev⟩ := liftOver sq (a ≫ x) b (by rw [Category.assoc,ea])
  obtain ⟨w,hw,ew⟩ := liftOver sq (a ≫ y) b (by rw [Category.assoc,← e,ea])
  have eq : v = w := hu U v w (ev.trans ew.symm) (by
    rw [← h,← (law _ _ _).2,← (law _ _ _).2,hv,hw,(law _ _ _).2,(law _ _ _).2,l])
  apply Over.OverMorphism.ext
  apply (cancel_epi a.left).mp
  exact congrArg Over.Hom.left (show a ≫ x = a ≫ y by rw [← hv,eq,hw])

include law desc hA in
lemma localMember (hu : UniqueClass s M) (t : T ⟶ S) (N : P A T)
    (f : U ⟶ T) [Flat f.left] [Surjective f.left] [QuasiCompact f.left]
    (h : InClass s M (f ≫ t) (pull f N)) : InClass s M t N := by
  obtain ⟨x,hx,ex⟩ := h
  have co {Z : Scheme.{u}} (a b : Z ⟶ U.left) (e : a ≫ f.left = b ≫ f.left) :
      a ≫ x.left = b ≫ x.left := by
    let V : SchemeOverRing k := Over.mk (a ≫ U.hom)
    let v : V ⟶ U := Over.homMk a
    let w : V ⟶ U := Over.homMk b (by
      change _ = a ≫ U.hom
      rw [← Over.w f,← Category.assoc,← e,Category.assoc])
    have l : v ≫ f = w ≫ f := Over.OverMorphism.ext e
    exact congrArg Over.Hom.left (hu V (v ≫ x) (w ≫ x) (by
      rw [Category.assoc,Category.assoc,hx,← Category.assoc,l,Category.assoc]) (by
      rw [(law _ _ _).2,(law _ _ _).2,ex,← (law _ _ _).2,← (law _ _ _).2,l]))
  let y := EffectiveEpi.desc f.left x.left co
  have hy : f.left ≫ y = x.left := EffectiveEpi.fac ..
  let z : T ⟶ X := Over.homMk y ((cancel_epi f.left).mp (by
    rw [← Category.assoc,hy,Over.w,Over.w]))
  have hz : f ≫ z = x := Over.OverMorphism.ext hy
  refine ⟨z,Over.OverMorphism.ext ((cancel_epi f.left).mp ?_),?_⟩
  · exact congrArg Over.Hom.left (show f ≫ z ≫ s = f ≫ t by rw [← Category.assoc,hz,hx])
  · apply separated law desc hA (W := fun _ : PUnit.{1} => U) (fun _ => f) (singleton f.left)
    intro _
    rw [← (law _ _ _).2,hz,ex]

lemma factors (i : U ⟶ T) [IsOpenImmersion i.left] (f : V ⟶ T) :
    (∃ l, l ≫ i = f) ↔ Set.range f.left ⊆ Set.range i.left := by
  constructor
  · rintro ⟨l,rfl⟩ _ ⟨x,rfl⟩
    exact ⟨l.left x,rfl⟩
  · intro h
    exact ⟨Over.homMk (IsOpenImmersion.lift _ _ h) (by
      rw [← Over.w i,← Category.assoc,IsOpenImmersion.lift_fac,Over.w]),
      Over.OverMorphism.ext (IsOpenImmersion.lift_fac ..)⟩

include law desc hA in
/-- The finite radicial cover carries the incidence locus homeomorphically to its image. -/
lemma clopenDown [Flat p.left] [Surjective p.left] [IsFinite p.left] [UniversallyInjective p.left]
    (sq : IsPullback r.left d.left s.left p.left) (h : pull r M = L)
    (hu : UniqueClass s M) (hc : ClopenClass d L) : ClopenClass s M := by
  intro T t N
  obtain ⟨U,a,b,ea,ha,hs,hf,hi⟩ := coverBase t p
  obtain ⟨Z,i,ho,hcl,loc⟩ := hc U b (pull a N)
  let E := a.left '' Set.range i.left
  have ec : IsClosed E := a.left.isClosedMap _ i.left.isClosedMap.isClosed_range
  have eo : IsOpen E := by
    rw [← (a.left.isClosedMap.isQuotientMap a.left.continuous a.left.surjective).isOpen_preimage]
    unfold E
    rw [Set.preimage_image_eq _ a.left.injective]
    exact i.left.isOpenMap.isOpen_range
  let W : T.left.Opens := ⟨E,eo⟩
  let V : SchemeOverRing k := Over.mk (W.ι ≫ T.hom)
  let j : V ⟶ T := Over.homMk W.ι
  have oj : IsOpenImmersion j.left := inferInstanceAs (IsOpenImmersion W.ι)
  have ej : Set.range j.left = E := W.range_ι
  refine ⟨V,j,oj,.of_isPreimmersion _ (ej.symm ▸ ec),?_⟩
  intro R f
  obtain ⟨H,g,l,eg,hg,sg,fg,_⟩ := coverBase f a
  have ee : g.left ≫ f.left = l.left ≫ a.left := congrArg Over.Hom.left eg
  have iff : Set.range f.left ⊆ E ↔ Set.range l.left ⊆ Set.range i.left := by
    constructor
    · rintro h' _ ⟨z,rfl⟩
      obtain ⟨x,hx,ex⟩ := h' (show a.left (l.left z) ∈ Set.range f.left from
        ⟨g.left z,congrArg (fun m : H.left ⟶ T.left => m z) ee⟩)
      exact a.left.injective ex ▸ hx
    · rintro h' _ ⟨x,rfl⟩
      obtain ⟨z,rfl⟩ := g.left.surjective x
      exact ⟨l.left z,h' ⟨z,rfl⟩,congrArg (fun m : H.left ⟶ T.left => m z) ee.symm⟩
  rw [factors,ej,iff,← factors,loc,← after law sq h,Category.assoc,← ea,
    ← Category.assoc,← eg,Category.assoc,← (law _ _ _).2,← eg,(law _ _ _).2]
  refine ⟨localMember law desc hA hu _ _ g,?_⟩
  rintro ⟨x,hx,ex⟩
  exact ⟨g ≫ x,by rw [Category.assoc,hx],by rw [(law _ _ _).2,ex]⟩

include law desc hA in
lemma effective [IsAffine B.left] [Flat p.left] [Surjective p.left] [IsFinite p.left]
    [UniversallyInjective p.left] (eff : Specs.GeoVolumeTwo.DES02.effective.{u,0})
    (big : Specs.GeoVolumeTwo.RigidPic.descent.{u,u})
    (hu : UniqueClass d L) (ht : Transfer d L p) (hc : ClopenClass d L) :
    ∃ (X : SchemeOverRing k) (s : X ⟶ S) (M : P A X),
      UniqueClass s M ∧ ClopenClass s M ∧
      ∀ (T : SchemeOverRing k) (b : T ⟶ B) (N : P A T),
        InClass s M (b ≫ p) N ↔ InClass d L b N := by
  let R := action law hu ht
  obtain ⟨Z,a,t,sq,he⟩ := gluePieces (fun i => Classical.choice (pieces R eff i))
  let X : SchemeOverRing k := Over.mk (t ≫ S.hom)
  let s : X ⟶ S := Over.homMk t
  let r : Y ⟶ X := Over.homMk a (by
    change a ≫ t ≫ S.hom = _
    rw [← Category.assoc,sq.w,Category.assoc,Over.w,Over.w])
  have hr : Flat r.left := MorphismProperty.of_isPullback (P := @Flat) sq.flip inferInstance
  have hs : Surjective r.left := MorphismProperty.of_isPullback (P := @Surjective) sq.flip inferInstance
  have hf : IsFinite r.left := MorphismProperty.of_isPullback (P := @IsFinite) sq.flip inferInstance
  have hi : UniversallyInjective r.left :=
    MorphismProperty.of_isPullback (P := @UniversallyInjective) sq.flip inferInstance
  obtain ⟨M,hM⟩ := descendClass law desc hA big (d := d) (p := p) r L
    (fun i _ x y => (he i x y).mpr)
  have q : IsPullback r.left d.left s.left p.left := sq
  have u := uniqueDown law q hM hu
  exact ⟨X,s,M,u,clopenDown law desc hA q hM u hc,fun _ => after law q hM⟩

lemma sepProperties (k E : Type u) [Field k] [Field E] [Algebra k E] [Module.Finite k E] :
    Flat (sepMap k E).left ∧ Surjective (sepMap k E).left ∧
    IsFinite (sepMap k E).left ∧ UniversallyInjective (sepMap k E).left := by
  let K := separableClosure k E
  let φ := CommRingCat.ofHom (algebraMap K E)
  have ff : Flat (Spec.map φ) ∧ Surjective (Spec.map φ) :=
    (flat_and_surjective_SpecMap_iff φ).mpr
      (show (algebraMap K E).FaithfullyFlat from RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance)
  have : Module.Finite K E := Module.Finite.of_restrictScalars_finite k K E
  refine ⟨ff.1,ff.2,(IsFinite.SpecMap_iff φ).mpr
    (show (algebraMap K E).Finite from RingHom.finite_algebraMap.mpr inferInstance),?_⟩
  change UniversallyInjective (Spec.map φ)
  apply ((tfae_universallyInjective (Spec.map φ)).out 1 2).mpr
  intro F _ x y e
  obtain ⟨a,rfl⟩ := Spec.map_surjective x
  obtain ⟨b,rfl⟩ := Spec.map_surjective y
  change Spec.map a ≫ Spec.map φ = Spec.map b ≫ Spec.map φ at e
  rw [← Spec.map_comp,← Spec.map_comp] at e
  have h : a.hom.comp (algebraMap K E) = b.hom.comp (algebraMap K E) :=
    congrArg CommRingCat.Hom.hom (Spec.map_injective e)
  have eq := IsPurelyInseparable.injective_comp_algebraMap K E F h
  exact congrArg Spec.map (show a = b by ext z; exact DFunLike.congr_fun eq z)

abbrev Chart (A D : SchemeOverRing k) [GrpObj A] :=
  ∀ T : SchemeOverRing k, (T ⟶ D) → P A T

def Loci (j : Chart A D) :=
  ∀ (T : SchemeOverRing k) (N : P A T),
    (∃ (Z : SchemeOverRing k) (i : Z ⟶ T) (d : Z ⟶ D),
      IsClosedImmersion i.left ∧ IsOpenImmersion i.left ∧
      ∀ (U : SchemeOverRing k) (f : U ⟶ T) (b : U ⟶ D),
        (∃ l : U ⟶ Z, l ≫ i = f ∧ l ≫ d = b) ↔ pull f N = j U b) ∧
    ((∃ b : T ⟶ D, N = j T b) ↔
      ∀ (F : Type u) [Field F] [Algebra k F] [IsAlgClosed F] (f : test k F ⟶ T),
        ∃ b : test k F ⟶ D, pull f N = j _ b)

include law in
/-- Translation on B × D and transport between two lifts of a test to B. -/
lemma translated (groups : Specs.GeoVolumeTwo.RigidPic.groups.{u}) (j : Chart A D)
    (hi : ∀ T, Function.Injective (j T))
    (hn : ∀ T U (f : U ⟶ T) b, j U (f ≫ b) = pull f (j T b))
    (ho : Loci j) (p : B ⟶ S) [UniversallyInjective p.left] (a : P A B) :
    ∃ (Y : SchemeOverRing k) (d : Y ⟶ B) (L : P A Y),
      UniqueClass d L ∧ Transfer d L p ∧ ClopenClass d L ∧
      ∀ (T : SchemeOverRing k) (t : T ⟶ B) (N : P A T),
        InClass d L t N ↔ ∃ b : T ⟶ D, N = product (pull t a) (j T b) := by
  obtain ⟨G,_,mul,_,_,_,_,nat,_⟩ := groups (groupUnit A)
  let := G
  let Y := B ⨯ D
  let d : Y ⟶ B := prod.fst
  let c : Y ⟶ D := prod.snd
  let L := pull d a * j Y c
  have form {T : SchemeOverRing k} (x : T ⟶ Y) :
      pull x L = pull (x ≫ d) a * j T (x ≫ c) := by
    rw [hn,(law _ _ a).2]; exact (nat x).2 _ _
  have mem {T : SchemeOverRing k} (t : T ⟶ B) (N : P A T) :
      InClass d L t N ↔ ∃ b, N / pull t a = j T b := by
    constructor
    · rintro ⟨x,rfl,rfl⟩
      exact ⟨x ≫ c,by rw [form,mul_comm,mul_div_cancel_right]⟩
    · rintro ⟨b,h⟩
      refine ⟨prod.lift t b,prod.lift_fst ..,?_⟩
      rw [form,show prod.lift t b ≫ d = t from prod.lift_fst ..,
        show prod.lift t b ≫ c = b from prod.lift_snd ..,← h,mul_comm,div_mul_cancel]
  have div {T U : SchemeOverRing k} (f : U ⟶ T) (t : T ⟶ B) (N : P A T) :
      pull f (N / pull t a) = pull f N / pull (f ≫ t) a := by
    let g : P A T →* P A U := ⟨⟨pull f,(nat f).1⟩,(nat f).2⟩
    rw [(law _ _ _).2]
    exact map_div g _ _
  refine ⟨Y,d,L,?_,?_,?_,?_⟩
  · intro T x y e h
    rw [form,form,e] at h
    exact prod.hom_ext e (hi T (mul_left_cancel h))
  · intro T x b e
    suffices h : InClass d L b (pull x L) by
      obtain ⟨y,hy,ey⟩ := h
      exact ⟨y,hy,ey.symm⟩
    rw [mem,(ho ..).2]
    intro F _ _ _ f
    have eq : f ≫ x ≫ d = f ≫ b := by
      apply Over.OverMorphism.ext
      apply fieldInj p F
      exact congrArg Over.Hom.left (show (f ≫ x ≫ d) ≫ p = (f ≫ b) ≫ p by
        simp only [Category.assoc,e])
    exact ⟨(f ≫ x) ≫ c,by rw [div,← (law _ _ _).2,form,Category.assoc f x d,eq,
      mul_comm,mul_div_cancel_right]⟩
  · intro T t N
    obtain ⟨Z,i,z,hc,hop,H⟩ := (ho T (N / pull t a)).1
    refine ⟨Z,i,hop,hc,fun U f => ?_⟩
    rw [mem,← div]
    constructor
    · rintro ⟨l,rfl⟩
      exact ⟨l ≫ z,(H ..).mp ⟨l,rfl,rfl⟩⟩
    · rintro ⟨b,h⟩
      obtain ⟨l,hl,_⟩ := (H ..).mpr h
      exact ⟨l,hl⟩
  · intro T t N
    rw [mem]
    apply exists_congr
    intro b
    rw [div_eq_iff_eq_mul,mul_comm,mul]

open Specs.GeoVolumeTwo.MODA02 in
/-- A finitely generated subalgebra of the algebraic closure is already a finite extension. -/
lemma finiteModel (pointed : Specs.GeoVolumeTwo.MODA02.pointedDescent.{u})
    (hA : IsAbelianVariety A) (F : Type u) [Field F] [Algebra k F] [IsAlgClosure k F]
    (z : P A (test k F)) :
    ∃ (E : Type u) (_ : Field E) (_ : Algebra k E) (_ : Module.Finite k E)
      (i : E →ₐ[k] F) (a : P A (test k E)), pull (arrow i) a = z := by
  have := hA.1
  refine Quotient.inductionOn (s := relation _ _) z fun L => ?_
  let e := groupUnit A
  obtain ⟨R,hR,M,iso,t,_⟩ := pointed k F A e.left (Over.w e) L.line L.frame
  have : Algebra.IsIntegral k F := Algebra.IsAlgebraic.isIntegral
  have hint : Algebra.IsIntegral k R := Algebra.IsIntegral.of_injective R.val Subtype.val_injective
  have fin : Module.Finite k R := Algebra.finite_iff_isIntegral_and_finiteType.mpr
    ⟨hint,R.fg_iff_finiteType.mp hR⟩
  let : Field R := (isField_of_isIntegral_of_isField' (S := R) (Field.toIsField k)).toField
  let N : Pair e (test k R) := ⟨M,t⟩
  refine ⟨R,inferInstance,inferInstance,fin,R.val,classOfPair N,?_⟩
  rw [(PicFunctor.onPairs (arrow R.val) N N).1]
  have h : testMap A (arrow R.val) = change A R := by
    apply pullback.hom_ext <;> simp [testMap,change,proj,arrow,inclusion]
  exact PicFunctor.sameClass ((Scheme.Modules.pullbackCongr h).app M.val ≪≫ iso)

lemma assemble (pointed : Specs.GeoVolumeTwo.MODA02.pointedDescent.{u})
    (polar : Specs.GeoVolumeTwo.PolarOpen.result.{u})
    (eff : Specs.GeoVolumeTwo.DES02.effective.{u,0})
    (groups : Specs.GeoVolumeTwo.RigidPic.groups.{u})
    (small : Specs.GeoVolumeTwo.RigidPic.descent.{u,0})
    (big : Specs.GeoVolumeTwo.RigidPic.descent.{u,u}) :
    Specs.GeoVolumeTwo.PicInseparable.result.{u} := by
  intro k _ A D _ _ hA q hq hs hp hg hd j hi h1 hn hm F _ _ _ z
  obtain ⟨E,_,_,fin,i,a,ha⟩ := finiteModel pointed hA F z
  refine ⟨E,inferInstance,inferInstance,fin,i,a,ha,?_⟩
  obtain ⟨flat,surj,finit,inj⟩ := sepProperties k E
  have aff : IsAffine (test k E).left := inferInstanceAs (IsAffine (Spec (CommRingCat.of E)))
  obtain ⟨Y,d,L,hu,ht,hc,hm'⟩ := translated PicFunctor.functorial groups j hi hn
    (polar A D hA q hq hs hp hg hd j hi h1 hn hm) (sepMap k E) a
  obtain ⟨X,s,M,u,c,m⟩ := effective PicFunctor.functorial small hA eff big hu ht hc
  exact ⟨X,s,M,u,c,fun T t N => (m T t N).trans (hm' T t N)⟩

theorem result : Specs.GeoVolumeTwo.PicInseparable.result.{u} :=
  assemble MODA02.pointedDescent PolarOpen.result DES02.effective RigidPic.groups
    RigidPic.descent RigidPic.descent

end GeoVolumeTwo.PicInseparable
