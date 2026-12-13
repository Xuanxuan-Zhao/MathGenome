import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.GmOpenSections
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EllipticOpenDescent
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ShortChanges
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.DES03
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RelativeProjectiveSpace
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MOD08
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ShortCubic
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits GeoVolumeTwo.Elliptic
universe u
noncomputable section
namespace GeoVolumeTwo.MOD08
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

lemma smoothG : Smooth G.{u}.hom := by
  let R := ULift.{u} ℤ
  let φ := (algebraMap (Polynomial R) (LaurentPolynomial R)).comp
    (algebraMap R (Polynomial R))
  have h : φ.Smooth :=
    RingHom.Smooth.comp (RingHom.smooth_algebraMap.mpr
      (show Algebra.Smooth R (Polynomial R) from ⟨inferInstance, inferInstance⟩))
      (RingHom.smooth_algebraMap.mpr (Algebra.Smooth.of_isLocalization_Away Polynomial.X))
  have hs : Smooth (Spec.map (CommRingCat.ofHom φ)) :=
    (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr h
  have sq := (IsPullback.of_is_product (prodIsProd base.{u} (Spec laurentRing))
    specULiftZIsTerminal).flip
  rw [specULiftZIsTerminal.hom_ext (specULiftZIsTerminal.from (Spec laurentRing))
    (Spec.map (CommRingCat.ofHom φ))] at sq
  rw [show G.{u}.hom = _ from Over.star_obj_hom _ _]
  exact MorphismProperty.of_isPullback (P := @Smooth) sq hs

lemma affineG : IsAffineHom G.{u}.hom := by
  rw [show G.{u}.hom = _ from Over.star_obj_hom _ _]
  exact MorphismProperty.of_isPullback (P := @IsAffineHom)
    (IsPullback.of_is_product (prodIsProd base.{u} (Spec laurentRing))
      specULiftZIsTerminal).flip (by infer_instance)

lemma separatedU : IsSeparated U.{u}.hom := by
  unfold U
  dsimp
  infer_instance

namespace Comparison
variable (F : Comparison.{u}) {T V W : Over base.{u}}
  {x x' z z' : moduli.Obj T} {y y' w w' : Q.Obj T}

lemma unique {m : F.Match x y} {n : F.Match x' y'} {p : F.Match z w} {q : F.Match z' w'}
    {a b c d} (r : F.Related m n a b) (s : F.Related p q c d)
    (hx : x = z) (hx' : x' = z') (hy : y = w) (hy' : y' = w')
    (hm : HEq m p) (hn : HEq n q) : HEq a c ↔ HEq b d := by
  subst z z' w w'
  cases hm
  cases hn
  constructor
  · intro h
    cases h
    exact heq_of_eq ((F.liftE m n a).unique r s)
  · intro h
    cases h
    exact heq_of_eq ((F.liftQ m n b).unique r s)

lemma overlap {x : moduli.Obj T} {y : Q.Obj T} (m : F.Match x y)
    {V' : Over base.{u}} {f : V ⟶ T} {f' : V' ⟶ T}
    {g : W ⟶ V} {h : W ⟶ V'} (e : g ≫ f = h ≫ f') :
    HEq (F.pull g (F.pull f m)) (F.pull h (F.pull f' m)) :=
  (F.pull_comp g f m).trans ((show HEq (F.pull (g ≫ f) m) (F.pull (h ≫ f') m) by
    rw [e]).trans (F.pull_comp h f' m).symm)

lemma stack (F : Comparison.{u}) (hq : Q.{u}.Fppf) : moduli.{u}.Fppf := by
  intro T I B f hf
  obtain ⟨maps, objs⟩ := hq f hf
  constructor
  · intro x z a ha
    obtain ⟨y, ⟨m⟩⟩ := F.forward x
    obtain ⟨w, ⟨n⟩⟩ := F.forward z
    choose b hb using fun i => (F.liftE (F.pull (f i) m) (F.pull (f i) n) (a i)).exists
    obtain ⟨d, hd, ud⟩ := maps y w b (by
      intro i j V g h e
      apply (F.unique (F.res g (hb i)) (F.res h (hb j))
        (by rw [moduli.pull_comp, moduli.pull_comp, e])
        (by rw [moduli.pull_comp, moduli.pull_comp, e])
        (by rw [Q.pull_comp, Q.pull_comp, e])
        (by rw [Q.pull_comp, Q.pull_comp, e])
        (F.overlap m e) (F.overlap n e)).mp
      exact ha i j V g h e)
    obtain ⟨c, hc, uc⟩ := F.liftQ m n d
    refine ⟨c, fun i => ?_, fun c' hc' => ?_⟩
    · exact (F.liftQ _ _ _).unique (F.res (f i) hc) (by rw [hd]; exact hb i)
    · obtain ⟨d', hd', _⟩ := F.liftE m n c'
      have ed : d' = d := ud d' fun i =>
        (F.liftE _ _ _).unique (F.res (f i) hd') (by rw [hc']; exact hb i)
      exact uc c' (ed ▸ hd')
  · intro x a ha ca
    choose y my using fun i => F.forward (x i)
    let m := fun i => (my i).some
    choose b hb using fun i j V g h e =>
      (F.liftE (F.pull g (m i)) (F.pull h (m j)) (a i j V g h e)).exists
    obtain ⟨w, d, hd⟩ := objs y b (by
      intro i j V g h e W k
      exact (F.unique (F.res k (hb i j V g h e)) (hb i j W (k ≫ g) (k ≫ h) _)
        (moduli.pull_comp _ _ _) (moduli.pull_comp _ _ _)
        (Q.pull_comp _ _ _) (Q.pull_comp _ _ _)
        (F.pull_comp _ _ _) (F.pull_comp _ _ _)).mp (ha i j V g h e W k))
      (by
        intro i j k V g h l e e'
        apply (F.liftE _ _ _).unique (F.comp (hb i j V g h e) (hb j k V h l e'))
        rw [ca]
        exact hb _ _ _ _ _ _)
    obtain ⟨z, ⟨n⟩⟩ := F.backward w
    choose c hc using fun i => (F.liftQ (F.pull (f i) n) (m i) (d i)).exists
    refine ⟨z, c, ?_⟩
    intro i j V g h e
    exact (F.unique (F.comp (F.res g (hc i)) (hb i j V g h e)) (F.res h (hc j))
      (by rw [moduli.pull_comp, moduli.pull_comp, e]) rfl
      (by rw [Q.pull_comp, Q.pull_comp, e]) rfl
      (F.overlap n e) HEq.rfl).mpr (hd i j V g h e)

end Comparison

open Elliptic.Object
variable {T : Over base.{u}} {x y z : Object T}

/-- A concrete pointed representative of a formal base change. -/
structure Model (x : Object T) where
  space : Over T.left
  zero : Over.mk (𝟙 T.left) ⟶ space
  proj : space.left ⟶ x.family.E
  sq : IsPullback proj space.hom x.family.π x.along.left
  mark : zero.left ≫ proj = x.along.left ≫ x.family.origin

namespace Model
variable (A : Model x) (B : Model y) (C : Model z)
variable {W Z : Scheme.{u}}

def lift (h : W ⟶ T.left) (p : W ⟶ x.family.E) (e : p ≫ x.family.π = h ≫ x.along.left) :
    W ⟶ A.space.left := A.sq.lift p h e

@[simp, reassoc] lemma first (h : W ⟶ T.left) p e : A.lift h p e ≫ A.proj = p :=
  A.sq.lift_fst _ _ _
@[simp, reassoc] lemma second (h : W ⟶ T.left) p e : A.lift h p e ≫ A.space.hom = h :=
  A.sq.lift_snd _ _ _

def ofHom (a : A.space ⟶ B.space) (ha : A.zero ≫ a = B.zero) : Map x y where
  app h p e := A.lift h p e ≫ a.left ≫ B.proj
  above h p e := by rw [Category.assoc, Category.assoc, B.sq.w, Over.w_assoc, second_assoc]
  natural k h p e := by
    rw [← Category.assoc]
    congr 1
    apply A.sq.hom_ext <;> simp
  pointed h := by
    have hz : A.lift h ((h ≫ x.along.left) ≫ x.family.origin) (by simp [x.family.section_eq]) =
        h ≫ A.zero.left := by
      apply A.sq.hom_ext <;> simp [A.mark, Over.w]
    rw [hz, Category.assoc, ← Category.assoc A.zero.left, ← Over.comp_left, ha,
      B.mark, Category.assoc]

def toHom (a : Map x y) : A.space ⟶ B.space :=
  Over.homMk (B.lift A.space.hom (a.app _ A.proj A.sq.w) (a.above _ _ _)) (by simp)

lemma toHom_eval (a : Map x y) (k : W ⟶ A.space.left) :
    k ≫ (A.toHom B a).left ≫ B.proj =
      a.app (k ≫ A.space.hom) (k ≫ A.proj) (by rw [Category.assoc, A.sq.w, Category.assoc]) := by
  simp only [toHom, Over.homMk_left, first, a.natural]

lemma toHom_mark (a : Map x y) : A.zero ≫ A.toHom B a = B.zero := by
  apply Over.OverMorphism.ext
  apply B.sq.hom_ext
  · rw [Over.comp_left, Category.assoc, toHom_eval, B.mark]
    have h : A.zero.left ≫ A.space.hom = 𝟙 _ := Over.w A.zero
    simp only [h, A.mark]
    simpa using a.pointed (𝟙 T.left)
  · rw [Over.w, Over.w]

lemma toHom_ofHom (a : A.space ⟶ B.space) (ha : A.zero ≫ a = B.zero) :
    A.toHom B (A.ofHom B a ha) = a := by
  have h : A.lift A.space.hom A.proj A.sq.w = 𝟙 _ := by apply A.sq.hom_ext <;> simp
  apply Over.OverMorphism.ext
  apply B.sq.hom_ext
  · simp [toHom, ofHom, h]
  · rw [Over.w, Over.w]

lemma ofHom_toHom (a : Map x y) :
    A.ofHom B (A.toHom B a) (A.toHom_mark B a) = a := by
  apply Map.ext
  intro W h p e
  simp only [ofHom, toHom_eval, first, second]

lemma toHom_comp (a : Map x y) (b : Map y z) :
    A.toHom C (a.thenMap b) = A.toHom B a ≫ B.toHom C b := by
  apply Over.OverMorphism.ext
  apply C.sq.hom_ext
  · rw [Over.comp_left, Category.assoc, toHom_eval]
    simp [Map.thenMap, toHom]
  · rw [Over.w, Over.w]

lemma toHom_id : A.toHom A (.refl x) = 𝟙 _ := by
  apply Over.OverMorphism.ext
  apply A.sq.hom_ext
  · simp [toHom, Map.refl]
  · rw [Over.w, Over.w]

lemma toHom_injective : Function.Injective (A.toHom B) := by
  intro a b hab
  rw [← A.ofHom_toHom B a, ← A.ofHom_toHom B b]
  congr 1

def arrows : Arrow x y ≃ {a : A.space ≅ B.space // A.zero ≫ a.hom = B.zero} where
  toFun a := ⟨⟨A.toHom B a.hom, B.toHom A a.inv,
    by rw [← toHom_comp, a.left, toHom_id],
    by rw [← toHom_comp, a.right, toHom_id]⟩, A.toHom_mark B a.hom⟩
  invFun e := {
    hom := A.ofHom B e.val.hom e.property
    inv := B.ofHom A e.val.inv (by exact (Iso.comp_inv_eq _).mpr e.property.symm)
    left := by
      apply A.toHom_injective A
      rw [toHom_comp A B A, toHom_ofHom, toHom_ofHom, toHom_id, Iso.hom_inv_id]
    right := by
      apply B.toHom_injective B
      rw [toHom_comp B A B, toHom_ofHom, toHom_ofHom, toHom_id, Iso.inv_hom_id] }
  left_inv a := Arrow.ext (A.ofHom_toHom B _) (B.ofHom_toHom A _)
  right_inv e := Subtype.ext (Iso.ext (A.toHom_ofHom B e.val.hom e.property))

def canonical (x : Object T) : Model x where
  space := x.scheme
  zero := Over.homMk x.zero (by simp [Object.scheme, Object.zero])
  proj := pullback.fst _ _
  sq := IsPullback.of_hasPullback _ _
  mark := by simp [Object.zero]

def direct (F : Family T.left) : Model (T := T) ⟨T, F, 𝟙 T⟩ where
  space := Over.mk F.π
  zero := Over.homMk F.origin F.section_eq
  proj := 𝟙 _
  sq := by
    apply IsPullback.of_horiz_isIso
    exact ⟨by simp⟩
  mark := by simp

end Model

open Specs.SchemeFoundations.RelativeProjectiveSpace (StandardCharts)
open ShortChanges
section Cubics
variable {p q r : T ⟶ U} {C D E : StandardCharts T.left 2}
  (fam : Specs.GeoVolumeTwo.ShortCubic.families.{u})
  (cls : Specs.GeoVolumeTwo.ShortChanges.classification.{u})
  (X : PointedCubic p C) (Y : PointedCubic q D) (Z : PointedCubic r E)

def curveObj (fam : Specs.GeoVolumeTwo.ShortCubic.families.{u}) (X : PointedCubic p C) :
    Object T :=
  cubicObject X (fam T p C X).1 (fam T p C X).2.1 (by
    intro K _ _ b
    obtain ⟨hi, hg⟩ := (fam T p C X).2.2 K b
    exact ⟨show ConnectedSpace ((baseChange b).obj X.curve).left from inferInstance, hg⟩)

def curveModel (fam : Specs.GeoVolumeTwo.ShortCubic.families.{u}) (X : PointedCubic p C) :
    Model (curveObj fam X) :=
  Model.direct (T := T) (curveObj fam X).family

def pointedEquiv (fam : Specs.GeoVolumeTwo.ShortCubic.families.{u})
    (X : PointedCubic p C) (Y : PointedCubic q D) :
    Arrow (curveObj fam X) (curveObj fam Y) ≃ Pointed X Y :=
  (curveModel fam X).arrows (curveModel fam Y)

lemma pointed_comp (a : Arrow (curveObj fam X) (curveObj fam Y))
    (b : Arrow (curveObj fam Y) (curveObj fam Z)) :
    (pointedEquiv fam X Z (a.trans b)).val =
      (pointedEquiv fam X Y a).val.trans (pointedEquiv fam Y Z b).val :=
  Iso.ext ((curveModel fam X).toHom_comp (curveModel fam Y) (curveModel fam Z) a.hom b.hom)

def unitsEquiv (cls : Specs.GeoVolumeTwo.ShortChanges.classification.{u})
    (X : PointedCubic p C) (Y : PointedCubic q D) :
    Pointed X Y ≃ {v : Γ(T.left,⊤)ˣ // Carries p q v} where
  toFun e := ⟨((cls X Y).1 e).choose, ((cls X Y).1 e).choose_spec.1.1⟩
  invFun v := ((cls X Y).2 v.val v.property).choose
  left_inv e := by
    obtain ⟨h, k⟩ := ((cls X Y).1 e).choose_spec.1
    exact (((cls X Y).2 _ h).choose_spec.2 e k).symm
  right_inv v := by
    let h := (cls X Y).2 v.val v.property
    exact Subtype.ext ((((cls X Y).1 h.choose).choose_spec.2 v.val
      ⟨v.property, h.choose_spec.1⟩).symm)

def rescaling (fam : Specs.GeoVolumeTwo.ShortCubic.families.{u})
    (cls : Specs.GeoVolumeTwo.ShortChanges.classification.{u})
    (X : PointedCubic p C) (Y : PointedCubic q D) :=
  (pointedEquiv fam X Y).trans (unitsEquiv cls X Y)

lemma rescaling_comp (comp : Specs.GeoVolumeTwo.ShortChanges.composition.{u})
    (a : Arrow (curveObj fam X) (curveObj fam Y))
    (b : Arrow (curveObj fam Y) (curveObj fam Z)) :
    (rescaling fam cls X Z (a.trans b)).val =
      (rescaling fam cls Y Z b).val * (rescaling fam cls X Y a).val := by
  symm
  apply ((cls X Z).1 (pointedEquiv fam X Z (a.trans b))).choose_spec.2
  rw [pointed_comp]
  have ha := ((cls X Y).1 (pointedEquiv fam X Y a)).choose_spec.1
  have hb := ((cls Y Z).1 (pointedEquiv fam Y Z b)).choose_spec.1
  exact comp X Y Z _ _ _ _ ha.1 ha.2 hb.1 hb.2

end Cubics

def actual (T : Over base.{u}) (F : Family T.left) : Object T := ⟨T, F, 𝟙 T⟩

lemma localPresentation (fam : Specs.GeoVolumeTwo.ShortCubic.families.{u})
    (pres : Specs.GeoVolumeTwo.ShortCubic.presentations.{u}) (T : Over base.{u})
    (F : Family T.left) (t : T.left) :
    ∃ V : T.left.affineOpens, t ∈ V.1 ∧
      ∃ (p : Over.mk (V.1.ι ≫ T.hom) ⟶ U) (C : StandardCharts V.1.toScheme 2)
        (D : PointedCubic p C),
        Nonempty (Arrow (pull (Over.homMk V.1.ι rfl) (actual T F)) (curveObj fam D)) := by
  obtain ⟨V, hv, p, C, D, e, he⟩ := pres _ T.hom F t
  refine ⟨V, hv, p, C, D, ?_⟩
  let f : Over.mk (V.1.ι ≫ T.hom) ⟶ T := Over.homMk V.1.ι rfl
  have h : pull f (actual T F) = (⟨T,F,f⟩ : Object _) := by simp [pull, actual]
  change Nonempty (Arrow (pull f (actual T F)) (curveObj fam D))
  rw [h]
  exact ⟨((Model.canonical ⟨T,F,f⟩).arrows (curveModel fam D)).symm
    ⟨e, Over.OverMorphism.ext he⟩⟩

namespace Trivial
open CartesianMonoidalCategory MonoidalCategory MonObj GrpObj ModObj
open scoped CategoryTheory.Obj
variable {p q r : T ⟶ U}

def obj (p : T ⟶ U) : Stacks.Object G U T := ⟨Stacks.trivialPair G U, p⟩
abbrev Hom (p q : T ⟶ U) := Stacks.Object.Map (obj p) (obj q)
abbrev IsoQ (p q : T ⟶ U) := Stacks.Object.Arrow (obj p) (obj q)

lemma smul_eq (g : T ⟶ G) (p : T ⟶ U) : g • p = act g p := by
  change lift g p ≫ act _ _ = _
  rw [act_natural, lift_fst, lift_snd]

def eval (a : Hom p q) : T ⟶ G :=
  a.app (𝟙 _) (lift p 1) (by change lift p (1 : T ⟶ G) ≫ fst U G = 𝟙 _ ≫ p; simp) ≫ snd U G

lemma carries (a : Hom p q) : q = eval a • p := by
  let e : lift p (1 : T ⟶ G) ≫ fst U G = 𝟙 _ ≫ p := by simp
  have h := a.preserve (𝟙 T) (lift p 1) e
  have t : a.app (𝟙 T) (lift p 1) e ≫ fst U G = 𝟙 _ ≫ q := a.over _ _ _
  change _ ≫ ((snd U G)⁻¹ • fst U G) = _ ≫ ((snd U G)⁻¹ • fst U G) at h
  simp only [ModObj.comp_smul, GrpObj.comp_inv, t, Category.id_comp, lift_snd,
    lift_fst, inv_one, _root_.one_smul] at h
  change (eval a)⁻¹ • q = p at h
  exact (smul_inv_smul (eval a) q).symm.trans (congrArg (fun v => eval a • v) h)

lemma formula (a : Hom p q) {V : Over base.{u}} (i : V ⟶ T)
    (s : V ⟶ U ⊗ G) (e : s ≫ fst U G = i ≫ p) :
    a.app i s e ≫ snd U G = (i ≫ eval a) * (s ≫ snd U G) := by
  let d : lift p (1 : T ⟶ G) ≫ fst U G = 𝟙 _ ≫ p := by simp
  have h := a.natural i (𝟙 _) (lift p 1) d
  have b := a.action (i ≫ 𝟙 _) (i ≫ lift p 1)
    (by simp [obj, Stacks.trivialPair, Stacks.trivialBundle]) (s ≫ snd U G)
  rw [← h] at b
  have l : (obj p).data.act (i ≫ lift p 1) (s ≫ snd U G) = s := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [obj, Stacks.trivialPair, Stacks.trivialBundle, e, MonObj.comp_one]
  have b' := congrArg (fun t => t ≫ snd U G) b
  simp only [l, Category.comp_id] at b'
  exact b'.trans (by simp [obj, Stacks.trivialPair, Stacks.trivialBundle, eval])

lemma eval_inj : Function.Injective (eval (p := p) (q := q)) := by
  intro a b e
  apply Stacks.Object.Map.ext
  intro V i s h
  change (_ : V ⟶ U ⊗ G) = _
  apply CartesianMonoidalCategory.hom_ext
  · exact (a.over i s h).trans (b.over i s h).symm
  · exact (formula a i s h).trans (by rw [e]; exact (formula b i s h).symm)

def translate (g : T ⟶ G) (h : q = g • p) : Hom p q where
  app i s _ := lift (i ≫ q) ((i ≫ g) * (s ≫ snd U G))
  «over» i s _ := lift_fst _ _
  natural k i s _ := by simp [comp_lift, MonObj.comp_mul]
  action i s e a := by
    simp [obj, Stacks.trivialPair, Stacks.trivialBundle, _root_.mul_assoc]
  preserve i s e := by
    change s ≫ fst U G = i ≫ p at e
    change lift _ _ ≫ ((snd U G)⁻¹ • fst U G) = s ≫ ((snd U G)⁻¹ • fst U G)
    simp [ModObj.comp_smul, GrpObj.comp_inv, e, h, SemigroupAction.mul_smul]

lemma eval_translate (g : T ⟶ G) (h : q = g • p) : eval (translate g h) = g := by
  simp [eval, translate]

lemma eval_comp (a : Hom p q) (b : Hom q r) :
    eval (a.thenMap b) = eval b * eval a := by
  unfold eval
  simp only [Stacks.Object.Map.thenMap]
  rw [formula b, Category.id_comp]
  rfl

lemma eval_id : eval (Stacks.Object.Map.refl (obj p)) = 1 := by
  simp [eval, Stacks.Object.Map.refl]

def iso (g : T ⟶ G) (h : q = g • p) : IsoQ p q where
  hom := translate g h
  inv := translate g⁻¹ (by rw [h, inv_smul_smul])
  left := by apply eval_inj; rw [eval_comp, eval_translate, eval_translate, inv_mul_cancel, eval_id]
  right := by apply eval_inj; rw [eval_comp, eval_translate, eval_translate, mul_inv_cancel, eval_id]

lemma eval_inv (a : IsoQ p q) : eval a.inv = (eval a.hom)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← eval_comp, a.left, eval_id]

def quotientUnits (p q : T ⟶ U) : IsoQ p q ≃ {v : Γ(T.left,⊤)ˣ // Carries p q v} where
  toFun a := ⟨gmEquiv T (eval a.hom), by
    rw [Carries, Equiv.symm_apply_apply, ← smul_eq]
    exact carries _⟩
  invFun v := iso ((gmEquiv T).symm v.val) (by rw [smul_eq]; exact v.property)
  left_inv a := by
    apply Stacks.Object.Arrow.ext
    · apply eval_inj
      simp only [iso, eval_translate, Equiv.symm_apply_apply]
    · apply eval_inj
      simp only [iso, eval_translate, Equiv.symm_apply_apply, eval_inv a]
  right_inv v := by
    apply Subtype.ext
    simp only [iso, eval_translate, Equiv.apply_symm_apply]

lemma quotientUnits_comp (a : IsoQ p q) (b : IsoQ q r) :
    (quotientUnits p r (a.trans b)).val =
      (quotientUnits q r b).val * (quotientUnits p q a).val := by
  change gmEquiv T (eval (a.hom.thenMap b.hom)) = _
  rw [eval_comp]
  exact ((gmIso base).hom.app (Opposite.op T)).hom.map_mul _ _

end Trivial

section Local
variable {p q r : T ⟶ U} {C D E : StandardCharts T.left 2}
  (fam : Specs.GeoVolumeTwo.ShortCubic.families.{u})
  (cls : Specs.GeoVolumeTwo.ShortChanges.classification.{u})
  (X : PointedCubic p C) (Y : PointedCubic q D) (Z : PointedCubic r E)

/-- Full faithfulness on all short equations, including stabilizers. -/
def localEquiv (fam : Specs.GeoVolumeTwo.ShortCubic.families.{u})
    (cls : Specs.GeoVolumeTwo.ShortChanges.classification.{u})
    (X : PointedCubic p C) (Y : PointedCubic q D) :
    Arrow (curveObj fam X) (curveObj fam Y) ≃ Trivial.IsoQ p q :=
  (rescaling fam cls X Y).trans (Trivial.quotientUnits p q).symm

lemma localEquiv_val (a : Arrow (curveObj fam X) (curveObj fam Y)) :
    Trivial.quotientUnits p q (localEquiv fam cls X Y a) = rescaling fam cls X Y a :=
  (Trivial.quotientUnits p q).apply_symm_apply _

lemma localEquiv_comp (comp : Specs.GeoVolumeTwo.ShortChanges.composition.{u})
    (a : Arrow (curveObj fam X) (curveObj fam Y))
    (b : Arrow (curveObj fam Y) (curveObj fam Z)) :
    localEquiv fam cls X Z (a.trans b) =
      (localEquiv fam cls X Y a).trans (localEquiv fam cls Y Z b) := by
  apply (Trivial.quotientUnits p r).injective
  apply Subtype.ext
  rw [Trivial.quotientUnits_comp, localEquiv_val, localEquiv_val, localEquiv_val]
  exact rescaling_comp fam cls X Y Z comp a b

lemma trivial_idempotent (a : Trivial.IsoQ p p) (h : a = a.trans a) :
    a = Stacks.Object.Arrow.refl _ := by
  have k : a.trans a.symm = Stacks.Object.Arrow.refl _ :=
    Stacks.Object.Arrow.ext a.left a.left
  have e := congrArg (fun b : Trivial.IsoQ p p => b.trans a.symm) h
  change a.trans a.symm = a.trans (a.trans a.symm) at e
  rw [k] at e
  exact e.symm

lemma localEquiv_id (comp : Specs.GeoVolumeTwo.ShortChanges.composition.{u}) :
    localEquiv fam cls X X (Arrow.refl _) = Stacks.Object.Arrow.refl _ := by
  apply trivial_idempotent
  exact localEquiv_comp fam cls X X X comp (Arrow.refl _) (Arrow.refl _)

end Local

lemma quotient_of_des03 (des : Specs.GeoVolumeTwo.DES03.quotient.{u}) :
    Specs.GeoVolumeTwo.DES03.conclusion G.{u} U := by
  let := smoothG.{u}
  let := affineG.{u}
  let := separatedU.{u}
  exact des G U

lemma of_comparison (des : Specs.GeoVolumeTwo.DES03.quotient.{u})
    (F : Comparison.{u}) (h : Normalized F) : Specs.GeoVolumeTwo.MOD08.presentation.{u} :=
  let q := quotient_of_des03 des
  ⟨q, F.stack q.1.1, F, h⟩
end GeoVolumeTwo.MOD08

namespace GeoVolumeTwo.MOD08
theorem quotient : Specs.GeoVolumeTwo.DES03.conclusion G.{u} U :=
  quotient_of_des03 DES03.quotient

theorem presentation_of_normalized (F : Comparison.{u}) (h : Normalized F) :
    Specs.GeoVolumeTwo.MOD08.presentation.{u} := of_comparison DES03.quotient F h
end GeoVolumeTwo.MOD08
open scoped CategoryTheory.Obj MonObj GrpObj
namespace GeoVolumeTwo.MOD08
open Elliptic.Object
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

abbrev Torsor (T : Over base.{u}) := Stacks.Object G U T
variable {T V W : Over base.{u}} {E : Object U.{u}} {x x' x'' : Object T}
  {y y' y'' : Torsor T}

lemma trans_heq {a b c a' b' c' : Object T}
    {f : Arrow a b} {g : Arrow b c} {f' : Arrow a' b'} {g' : Arrow b' c'}
    (ha : a = a') (hb : b = b') (hc : c = c') (hf : HEq f f') (hg : HEq g g') :
    HEq (f.trans g) (f'.trans g') := by
  subst a' b' c'
  cases hf
  cases hg
  rfl

/-- The change of frame for the right torsor action. -/
abbrev Change (E : Object U.{u}) :=
  ∀ {V : Over base.{u}} (t : V ⟶ U) (g : V ⟶ G),
    Arrow (pull (g⁻¹ • t) E) (pull t E)

/-- Sections of the torsor over any test scheme are precisely the
pointed trivializations by the universal short curve with the given coefficients. -/
structure Frames (δ : Change E) (x : Object T) (y : Torsor T) where
  iso : ∀ {V : Over base.{u}} (h : V ⟶ T) (p : V ⟶ y.data.P),
    p ≫ y.data.π = h ≫ y.along → Arrow (pull (p ≫ y.data.uMap) E) (pull h x)
  natural : ∀ {V W : Over base.{u}} (k : W ⟶ V) (h : V ⟶ T) p e,
    HEq (Arrow.pre k (iso h p e)) (iso (k ≫ h) (k ≫ p) (by rw [Category.assoc,e,Category.assoc]))
  action : ∀ {V : Over base.{u}} (h : V ⟶ T) p e g,
    HEq (iso h (y.data.act p g) ((y.data.over p g).trans e))
      ((δ (p ≫ y.data.uMap) g).trans (iso h p e))
  classify : ∀ {V : Over base.{u}} (h : V ⟶ T) (t : V ⟶ U) (a : Arrow (pull t E) (pull h x)),
    ∃! p : V ⟶ y.data.P, ∃ e : p ≫ y.data.π = h ≫ y.along,
      p ≫ y.data.uMap = t ∧ HEq (iso h p e) a

namespace Frames
variable {δ : Change E} (m : Frames δ x y) (n : Frames δ x' y') (o : Frames δ x'' y'')

def Related (a : Arrow x x') (b : Stacks.Object.Arrow y y') : Prop :=
  ∀ {V : Over base.{u}} (h : V ⟶ T) p e,
    HEq (n.iso h (b.hom.app h p e) (b.hom.over h p e))
      ((m.iso h p e).trans (a.pre h))

def image (a : Arrow x x') (h : V ⟶ T) (p : V ⟶ y.data.P)
    (e : p ≫ y.data.π = h ≫ y.along) : V ⟶ y'.data.P :=
  (n.classify h _ ((m.iso h p e).trans (a.pre h))).choose

lemma image_spec (a : Arrow x x') (h : V ⟶ T) (p : V ⟶ y.data.P)
    (e : p ≫ y.data.π = h ≫ y.along) :
    ∃ w : m.image n a h p e ≫ y'.data.π = h ≫ y'.along,
      m.image n a h p e ≫ y'.data.uMap = p ≫ y.data.uMap ∧
      HEq (n.iso h (m.image n a h p e) w) ((m.iso h p e).trans (a.pre h)) :=
  (n.classify h _ ((m.iso h p e).trans (a.pre h))).choose_spec.1

lemma image_unique (a : Arrow x x') (h : V ⟶ T) (p : V ⟶ y.data.P) (e : p ≫ y.data.π = h ≫ y.along) (q : V ⟶ y'.data.P)
    (w : q ≫ y'.data.π = h ≫ y'.along) (c : q ≫ y'.data.uMap = p ≫ y.data.uMap)
    (i : HEq (n.iso h q w) ((m.iso h p e).trans (a.pre h))) :
    q = m.image n a h p e :=
  (n.classify h _ ((m.iso h p e).trans (a.pre h))).choose_spec.2 q ⟨w,c,i⟩

def map (a : Arrow x x') : Stacks.Object.Map y y' where
  app h p e := m.image n a h p e
  «over» h p e := (m.image_spec n a h p e).choose
  preserve h p e := (m.image_spec n a h p e).choose_spec.1
  natural k h p e := by
    obtain ⟨w,c,i⟩ := m.image_spec n a h p e
    apply m.image_unique n _ _ _ _ _ (by rw [Category.assoc,w,Category.assoc])
      (by rw [Category.assoc,c,Category.assoc])
    refine (n.natural k h _ w).symm.trans ?_
    refine (moduli.res_congr k (show pull _ E = pull _ E by rw [c]) rfl i).trans ?_
    apply trans_heq _ _ _ (m.natural k h p e) (moduli.res_comp k h a)
    · rw [pullComp, Category.assoc]
    · rw [pullComp]
    · exact moduli.pull_comp _ _ _
  action h p e g := by
    obtain ⟨w,c,i⟩ := m.image_spec n a h p e
    symm
    apply m.image_unique n _ _ _ _ _ ((y'.data.over _ _).trans w)
      (by rw [y'.data.equiv, y.data.equiv, c])
    refine (n.action h _ w g).trans ?_
    have hd : HEq (δ (m.image n a h p e ≫ y'.data.uMap) g)
        (δ (p ≫ y.data.uMap) g) := by rw [c]
    refine (trans_heq (by rw [c]) (by rw [c]) rfl hd i).trans ?_
    exact trans_heq (f := (δ (p ≫ y.data.uMap) g).trans (m.iso h p e)) (g := a.pre h) (by rw [y.data.equiv]) rfl rfl (m.action h p e g).symm HEq.rfl

lemma map_iso (a : Arrow x x') (h : V ⟶ T) p e :
    HEq (n.iso h ((m.map n a).app h p e) ((m.map n a).over h p e))
      ((m.iso h p e).trans (a.pre h)) :=
  (m.image_spec n a h p e).choose_spec.2

lemma map_comp (a : Arrow x x') (b : Arrow x' x'') :
    (m.map n a).thenMap (n.map o b) = m.map o (a.trans b) := by
  apply Stacks.Object.Map.ext
  intro V h p e
  let q := (m.map n a).app h p e
  have w := (m.map n a).over h p e
  apply m.image_unique o _ _ _ _ _ ((n.map o b).over h q w)
    (((n.map o b).preserve h q w).trans ((m.map n a).preserve h p e))
  exact (n.map_iso o b h q w).trans
    (trans_heq (f' := (m.iso h p e).trans (a.pre h)) (g' := b.pre h) (by rw [(m.map n a).preserve]) rfl rfl (m.map_iso n a h p e) HEq.rfl)

lemma map_id : m.map m (.refl x) = .refl y := by
  symm
  apply Stacks.Object.Map.ext
  intro V h p e
  exact m.image_unique m _ h p e p e rfl HEq.rfl

def forward (a : Arrow x x') : Stacks.Object.Arrow y y' where
  hom := m.map n a
  inv := n.map m a.symm
  left := by
    have e : a.trans a.symm = Arrow.refl x := Arrow.ext a.left a.left
    rw [map_comp, e, map_id]
  right := by
    have e : a.symm.trans a = Arrow.refl x' := Arrow.ext a.right a.right
    rw [map_comp, e, map_id]

lemma liftE (a : Arrow x x') : ∃! b, m.Related n a b := by
  refine ⟨m.forward n a, fun h p e => m.map_iso n a h p e, ?_⟩
  intro b h
  have eb : b.hom = (m.forward n a).hom := by
    apply Stacks.Object.Map.ext
    intro V i p e
    exact m.image_unique n a i p e _ (b.hom.over i p e) (b.hom.preserve i p e) (h i p e)
  apply Stacks.Object.Arrow.ext eb
  calc
    b.inv = b.inv.thenMap ((m.forward n a).hom.thenMap (m.forward n a).inv) := by
      rw [(m.forward n a).left]; rfl
    _ = (b.inv.thenMap (m.forward n a).hom).thenMap (m.forward n a).inv := rfl
    _ = _ := by rw [← eb, b.right]; rfl

def restrictIso (f : V ⟶ T) (h : W ⟶ V) (p : W ⟶ y.data.P)
    (e : p ≫ y.data.π = h ≫ f ≫ y.along) :
    Arrow (pull (p ≫ y.data.uMap) E) (pull h (pull f x)) :=
  (pullComp h f x).symm ▸ m.iso (h ≫ f) p (e.trans (Category.assoc _ _ _).symm)

lemma restrictIso_heq (f : V ⟶ T) (h : W ⟶ V) p e :
    HEq (m.restrictIso f h p e) (m.iso (h ≫ f) p (e.trans (Category.assoc _ _ _).symm)) := by
  unfold restrictIso
  simp only; rfl

lemma iso_congr {h h' : V ⟶ T} (l : h = h') {p : V ⟶ y.data.P} {e e'} :
    HEq (m.iso h p e) (m.iso h' p e') := by subst h'; rfl

def restrict (f : V ⟶ T) : Frames δ (pull f x) (Stacks.Object.pull f y) where
  iso h p e := m.restrictIso f h p e
  natural k h p e := by
    refine (moduli.res_congr k rfl (pullComp h f x) (m.restrictIso_heq f h p e)).trans ?_
    exact (m.natural k _ _ _).trans ((m.iso_congr (Category.assoc k h f).symm).trans
      (m.restrictIso_heq _ _ _ _).symm)
  action h p e g := by
    refine (m.restrictIso_heq _ _ _ _).trans ((m.action (h ≫ f) p (e.trans (Category.assoc _ _ _).symm) g).trans ?_)
    exact trans_heq rfl rfl (pullComp h f x).symm HEq.rfl (m.restrictIso_heq _ _ _ _).symm
  classify h t a := by
    let a' : Arrow (pull t E) (pull (h ≫ f) x) := pullComp h f x ▸ a
    have ha : HEq a' a := by unfold a'; simp only; rfl
    obtain ⟨p, ⟨e,c,i⟩, u⟩ := m.classify (h ≫ f) t a'
    refine ⟨p, ⟨e.trans (Category.assoc _ _ _), c, (m.restrictIso_heq _ _ _ _).trans
      (i.trans ha)⟩, ?_⟩
    rintro q ⟨w,d,j⟩
    exact u q ⟨w.trans (Category.assoc _ _ _).symm, d,
      (m.restrictIso_heq _ _ _ w).symm.trans (j.trans ha.symm)⟩

lemma hext {m : Frames δ x y} {n : Frames δ x' y'} (hx : x = x') (hy : y = y')
    (h : ∀ {V : Over base.{u}} (i : V ⟶ T) p q e w, HEq p q →
      HEq (m.iso i p e) (n.iso i q w)) : HEq m n := by
  subst x' y'
  apply heq_of_eq
  cases m; cases n
  congr 1
  funext V i p e
  exact eq_of_heq (h i p p e e HEq.rfl)

lemma restrict_id : HEq (m.restrict (𝟙 T)) m := by
  apply hext (pullId _) (Q.pull_id _)
  intro V i p q e w l
  change V ⟶ y.data.P at p
  cases l
  refine (m.restrictIso_heq (𝟙 T) i q e).trans ?_
  exact m.iso_congr (Category.comp_id i)

lemma restrict_comp (g : W ⟶ V) (f : V ⟶ T) :
    HEq ((m.restrict f).restrict g) (m.restrict (g ≫ f)) := by
  apply hext (pullComp _ _ _) (Q.pull_comp _ _ _)
  intro A i p q e w l
  change A ⟶ y.data.P at p q
  cases l
  refine ((m.restrict f).restrictIso_heq g i p e).trans ?_
  refine (m.restrictIso_heq f (i ≫ g) p (e.trans (Category.assoc _ _ _).symm)).trans ?_
  refine HEq.trans ?_ (m.restrictIso_heq (g ≫ f) i p w).symm
  exact m.iso_congr (Category.assoc i g f)

lemma related_res (f : V ⟶ T) {a : Arrow x x'} {b : Stacks.Object.Arrow y y'}
    (h : m.Related n a b) :
    (m.restrict f).Related (n.restrict f) (a.pre f) (b.pre f) := by
  intro W i p e
  refine (n.restrictIso_heq f i _ ((b.pre f).hom.over i p e)).trans ?_
  refine (h (i ≫ f) p (e.trans (Category.assoc _ _ _).symm)).trans ?_
  exact trans_heq rfl (pullComp i f x).symm (pullComp i f x').symm
    (m.restrictIso_heq f i p e).symm (moduli.res_comp i f a).symm

lemma related_comp {a : Arrow x x'} {b : Stacks.Object.Arrow y y'}
    {c : Arrow x' x''} {d : Stacks.Object.Arrow y' y''}
    (h : m.Related n a b) (k : n.Related o c d) : m.Related o (a.trans c) (b.trans d) := by
  intro V i p e
  refine (k i _ (b.hom.over i p e)).trans ?_
  exact trans_heq (f' := (m.iso i p e).trans (a.pre i)) (g' := c.pre i)
    (by rw [b.hom.preserve]) rfl rfl (h i p e) HEq.rfl


/-- The sieve of tests admitting a section of this pulled back torsor. -/
def sections (y : Torsor T) : Sieve T where
  arrows _ h := ∃ p, p ≫ y.data.π = h ≫ y.along
  downward_closed := by
    rintro V W h ⟨p,e⟩ k
    exact ⟨k ≫ p, by rw [Category.assoc,e,Category.assoc]⟩

lemma sections_cover (y : Torsor T) :
    sections y ∈ Descent.fpqcTopologyOver base T := by
  have h : Sieve.generate (fun _ f => y.data.toBundle.TrivialOn f) ∈
      Descent.fpqcTopologyOver base y.data.T :=
    Scheme.fppfTopology_le_fpqcTopology _ y.data.principal
  apply (Descent.fpqcTopologyOver base).superset_covering _
    ((Descent.fpqcTopologyOver base).pullback_stable y.along h)
  rintro V i ⟨W,k,f,⟨p,e,_⟩,d⟩
  exact ⟨k ≫ p, by rw [Category.assoc, e]; exact d⟩

lemma iso_param {V : Over base.{u}} (h : V ⟶ T) {p q : V ⟶ y.data.P} {e e'}
    (l : p = q) : HEq (m.iso h p e) (m.iso h q e') := by subst q; rfl

lemma divide {A A' B C : Object V} (a : Arrow A B) (b : Arrow A' C)
    (e : A' = A) : ∃! c : Arrow B C, HEq b (a.trans c) := by
  subst A'
  have l : a.trans a.symm = Arrow.refl _ := Arrow.ext a.left a.left
  have r : a.symm.trans a = Arrow.refl _ := Arrow.ext a.right a.right
  refine ⟨a.symm.trans b, ?_, ?_⟩
  · change HEq b ((a.trans a.symm).trans b)
    rw [l]; rfl
  · intro c hc
    rw [eq_of_heq hc]
    change c = (a.symm.trans a).trans c
    rw [r]; rfl

variable (b : Stacks.Object.Arrow y y')

def Fits (h : V ⟶ T) (p : V ⟶ y.data.P) (e : p ≫ y.data.π = h ≫ y.along)
    (a : Arrow (pull h x) (pull h x')) : Prop :=
  HEq (n.iso h (b.hom.app h p e) (b.hom.over h p e)) ((m.iso h p e).trans a)

lemma unique_fit (h : V ⟶ T) (p : V ⟶ y.data.P) (e : p ≫ y.data.π = h ≫ y.along) :
    ∃! a, m.Fits n b h p e a :=
  divide _ _ (congrArg (fun t => pull t E) (b.hom.preserve h p e))

lemma fit_action (h : V ⟶ T) (p : V ⟶ y.data.P) (e : p ≫ y.data.π = h ≫ y.along)
    {a} (u : m.Fits n b h p e a) (g : V ⟶ G) :
    m.Fits n b h (y.data.act p g) ((y.data.over p g).trans e) a := by
  let q := b.hom.app h p e
  have w : q ≫ y'.data.π = h ≫ y'.along := b.hom.over h p e
  have c : q ≫ y'.data.uMap = p ≫ y.data.uMap := b.hom.preserve h p e
  unfold Fits at u ⊢
  refine (n.iso_param h (e' := (y'.data.over q g).trans w) (b.hom.action h p e g)).trans ?_
  refine (n.action h q w g).trans ?_
  have hd : HEq (δ (q ≫ y'.data.uMap) g) (δ (p ≫ y.data.uMap) g) := by rw [c]
  refine (trans_heq (by rw [c]) (by rw [c]) rfl hd u).trans ?_
  exact trans_heq (f := (δ (p ≫ y.data.uMap) g).trans (m.iso h p e)) (g := a)
    (by rw [y.data.equiv]) rfl rfl (m.action h p e g).symm HEq.rfl

lemma fit_pre (k : W ⟶ V) (h : V ⟶ T) (p : V ⟶ y.data.P)
    (e : p ≫ y.data.π = h ≫ y.along) {a} (u : m.Fits n b h p e a)
    {a' : Arrow (pull (k ≫ h) x) (pull (k ≫ h) x')} (r : HEq (a.pre k) a') :
    m.Fits n b (k ≫ h) (k ≫ p) (by rw [Category.assoc,e,Category.assoc]) a' := by
  unfold Fits at u ⊢
  have w := b.hom.over h p e
  refine (n.iso_param _ (e' := by rw [Category.assoc,w,Category.assoc])
    (b.hom.natural k h p e).symm).trans ?_
  refine (n.natural k h _ w).symm.trans ?_
  refine (moduli.res_congr k (congrArg (fun t => pull t E)
    (b.hom.preserve h p e)) rfl u).trans ?_
  exact trans_heq (by rw [pullComp, Category.assoc]) (pullComp _ _ _) (pullComp _ _ _)
    (m.natural k h p e) r

def piece (h : V ⟶ T) (s : sections y h) : Arrow (pull h x) (pull h x') :=
  (m.unique_fit n b h s.choose s.choose_spec).choose

section Orbit
variable (orb : ∀ {V : Over base.{u}} (p q : V ⟶ y.data.P), p ≫ y.data.π = q ≫ y.data.π →
    ∃! g : V ⟶ G, y.data.act p g = q)
include orb

lemma piece_fits (h : V ⟶ T) (s : sections y h) p e :
    m.Fits n b h p e (m.piece n b h s) := by
  obtain ⟨g,hg,_⟩ := orb s.choose p (s.choose_spec.trans e.symm)
  subst p
  exact m.fit_action n b h _ s.choose_spec
    (m.unique_fit n b h s.choose s.choose_spec).choose_spec.1 g

lemma piece_pre (k : W ⟶ V) (h : V ⟶ T) (s : sections y h) :
    HEq ((m.piece n b h s).pre k)
      (m.piece n b (k ≫ h) ((sections y).downward_closed s k)) := by
  let a := (m.piece n b h s).pre k
  let a' : Arrow (pull (k ≫ h) x) (pull (k ≫ h) x') :=
    pullComp k h x ▸ pullComp k h x' ▸ a
  have ha : HEq a a' := by unfold a'; simp only; rfl
  refine ha.trans (heq_of_eq ?_)
  have u := m.fit_pre n b k h _ s.choose_spec
    (m.piece_fits n b orb h s _ s.choose_spec) ha
  exact (m.unique_fit n b _ _ _).unique u (m.piece_fits n b orb _ _ _ _)
end Orbit
end Frames

namespace ArrowDescent

abbrev J := Descent.fpqcTopologyOver base.{u}
variable {R : Sieve T}

section Sheaf
variable (sep : ∀ {T U : Over base.{u}} {R : Sieve T} (_ : R ∈ J T) {a b : T ⟶ U},
    (∀ (V : Over base.{u}) (k : V ⟶ T), R k → k ≫ a = k ≫ b) → a = b)
  (amalg : ∀ {T U : Over base.{u}} {R : Sieve T} (_ : R ∈ J T)
    (a : ∀ (V : Over base.{u}) (k : V ⟶ T), R k → (V ⟶ U)),
    (∀ V k e (W : Over base.{u}) (l : W ⟶ V),
      l ≫ a V k e = a W (l ≫ k) (R.downward_closed e l)) →
    ∃ b : T ⟶ U, ∀ V k e, k ≫ b = a V k e)

include sep in
lemma ext (c : R ∈ J T) {B : Scheme.{u}} (π : B ⟶ base)
    {a b : T.left ⟶ B} (e : ∀ (V : Over base.{u}) (k : V ⟶ T), R k →
      k.left ≫ a = k.left ≫ b) : a = b := by
  let f : T ⟶ Over.mk π := Over.homMk a (base_unique _ _)
  let g : T ⟶ Over.mk π := Over.homMk b (base_unique _ _)
  have h : f = g := sep c fun V k s => Over.OverMorphism.ext (e V k s)
  exact congrArg (fun t => t.left) h

include amalg in
lemma glue (c : R ∈ J T) {B : Scheme.{u}} (π : B ⟶ base)
    (a : ∀ (V : Over base.{u}) (k : V ⟶ T), R k → (V.left ⟶ B))
    (na : ∀ V k e (W : Over base.{u}) (l : W ⟶ V),
      l.left ≫ a V k e = a W (l ≫ k) (R.downward_closed e l)) :
    ∃ b : T.left ⟶ B, ∀ V k e, k.left ≫ b = a V k e := by
  obtain ⟨b,hb⟩ := amalg (U := Over.mk π) c
    (fun V k e => Over.homMk (a V k e) (base_unique _ _))
    (fun V k e W l => Over.OverMorphism.ext (na V k e W l))
  exact ⟨b.left, fun V k e => congrArg (fun t => t.left) (hb V k e)⟩

abbrev test {A : Scheme.{u}} (h : A ⟶ T.left) : Over base :=
  Over.mk (h ≫ T.hom)

abbrev above {A : Scheme.{u}} (h : A ⟶ T.left) : test (T := T) h ⟶ T :=
  Over.homMk h rfl

lemma eval_pre {f : V ⟶ T} {k : W ⟶ V}
    {a : Map (pull f x) (pull f x')} {b : Map (pull (k ≫ f) x) (pull (k ≫ f) x')}
    (ha : HEq (a.pre k) b) (p : W.left ⟶ x.family.E) {e e'} :
    a.app k.left p e = b.app (𝟙 _) p e' := by
  have aux {u v : Object W} {m : Map u v} (hu : u = pull (k ≫ f) x)
      (hv : v = pull (k ≫ f) x') (hm : HEq m b) (q : W.left ⟶ u.family.E)
      (d) (l : HEq q p) : HEq (m.app (𝟙 _) q d) (b.app (𝟙 _) p e') := by
    subst u v; cases hm; cases l; rfl
  have d : p ≫ x.family.π = 𝟙 _ ≫ (pull k (pull f x)).along.left := by
    rw [Category.id_comp]; exact e
  have h := eq_of_heq (aux (pullComp _ _ _) (pullComp _ _ _) ha p d HEq.rfl)
  simpa only [Map.pre, Category.id_comp] using h

variable (a : ∀ {V : Over base.{u}} (f : V ⟶ T), R f → Map (pull f x) (pull f x'))
    (nat : ∀ {V W : Over base.{u}} (k : W ⟶ V) (f : V ⟶ T) (s : R f),
      HEq ((a f s).pre k) (a (k ≫ f) (R.downward_closed s k)))

def value (f : V ⟶ T) (s : R f) (p : V.left ⟶ x.family.E)
    (e : p ≫ x.family.π = f.left ≫ x.along.left) : V.left ⟶ x'.family.E :=
  (a f s).app (𝟙 _) p (by rw [Category.id_comp]; exact e)

include nat in
lemma value_nat (k : W ⟶ V) (f : V ⟶ T) s p e :
    k.left ≫ value a f s p e =
      value a (k ≫ f) (R.downward_closed s k) (k.left ≫ p)
        (by rw [Category.assoc,e,Over.comp_left,Category.assoc]) := by
  unfold value
  rw [Map.natural]
  simp only [Category.comp_id]
  exact eval_pre (nat k f s) _

include nat amalg in
lemma local_value (c : R ∈ J T) (h : V ⟶ T) (p : V.left ⟶ x.family.E)
    (e : p ≫ x.family.π = h.left ≫ x.along.left) :
    ∃ q : V.left ⟶ x'.family.E, ∀ (W : Over base.{u}) (k : W ⟶ V) (s : R (k ≫ h)),
      k.left ≫ q = value a (k ≫ h) s (k.left ≫ p)
        (by rw [Category.assoc,e,Over.comp_left,Category.assoc]) := by
  apply glue amalg (J.pullback_stable h c) (x'.family.π ≫ x'.B.hom)
  intro W k s A l
  rw [value_nat a nat]
  simp only [Over.comp_left, Category.assoc]

include sep in
lemma map_ext (c : R ∈ J T) {m n : Map x x'}
    (e : ∀ {V : Over base.{u}} (k : V ⟶ T) (_s : R k), m.pre k = n.pre k) : m = n := by
  apply Map.ext
  intro A h p hp
  let i := above (T := T) h
  apply ext sep (J.pullback_stable i c) (x'.family.π ≫ x'.B.hom)
  intro V k s
  rw [m.natural,n.natural]
  have ep : (k.left ≫ p) ≫ x.family.π = 𝟙 _ ≫ (pull (k ≫ i) x).along.left := by
    simp only [pull, Over.comp_left, Category.id_comp, Category.assoc, hp]; rfl
  have u := congrArg (fun b : Map (pull (k ≫ i) x) (pull (k ≫ i) x') =>
    b.app (𝟙 _) (k.left ≫ p) ep) (e (k ≫ i) s)
  simpa only [Map.pre, Category.id_comp, Over.comp_left] using! u

include sep amalg nat in
lemma glue_map (c : R ∈ J T) :
    ∃ m : Map x x', ∀ {V : Over base.{u}} (f : V ⟶ T) (s : R f), m.pre f = a f s := by
  choose q hq using fun (V : Over base.{u}) (i : V ⟶ T) p e =>
    local_value amalg a nat c i p e
  let m : Map x x' := {
    app := fun h p e => q _ (above (T := T) h) p e
    above := by
      intro A h p e
      let i := above (T := T) h
      apply ext sep (J.pullback_stable i c) x'.B.hom
      intro V k s
      rw [← Category.assoc, hq _ i p e V k s]
      unfold value
      rw [Map.above, Category.id_comp]
      simp only [pull, Over.comp_left, Category.assoc]; rfl
    natural := by
      intro A B l h p e
      let i := above (T := T) h
      let j := above (T := T) (l ≫ h)
      let u : test (T := T) (l ≫ h) ⟶ test (T := T) h :=
        Over.homMk l (base_unique _ _)
      have hu : u ≫ i = j := Over.OverMorphism.ext rfl
      apply ext sep (J.pullback_stable j c) (x'.family.π ≫ x'.B.hom)
      intro V k s
      have t : R ((k ≫ u) ≫ i) := by rw [Category.assoc,hu]; exact s
      rw [← Category.assoc, hq _ j _ _ V k s]
      refine (hq _ i p e V (k ≫ u) t).trans ?_
      simp only [Category.assoc,hu,Over.comp_left]; rfl
    pointed := by
      intro A h
      let i := above (T := T) h
      apply ext sep (J.pullback_stable i c) (x'.family.π ≫ x'.B.hom)
      intro V k s
      rw [hq _ i _ _ V k s]
      unfold value
      have z := (a (k ≫ i) s).pointed (𝟙 V.left)
      simp only [Category.id_comp, pull, Over.comp_left, Category.assoc] at z ⊢
      exact z }
  refine ⟨m, ?_⟩
  intro V f s
  apply Map.ext
  intro A h p e
  let i := above (T := T) (h ≫ f.left)
  let k : test (T := T) (h ≫ f.left) ⟶ V := Over.homMk h (base_unique _ _)
  have hi : i = k ≫ f := Over.OverMorphism.ext rfl
  have t : R (𝟙 _ ≫ i) := by rw [Category.id_comp,hi]; exact R.downward_closed s k
  have ep : p ≫ x.family.π = i.left ≫ x.along.left := e.trans (Category.assoc _ _ _).symm
  have d := hq _ i p ep _ (𝟙 _) t
  simp only [Over.id_left,Category.id_comp] at d
  refine d.trans ?_
  unfold value
  simp only
  exact (eval_pre (nat k f s) _).symm

lemma arrow_parts {u v z w : Object V} {l : Arrow u v} {r : Arrow z w}
    (h : u = z) (k : v = w) (e : HEq l r) : HEq l.hom r.hom ∧ HEq l.inv r.inv := by
  subst z w; cases e; exact ⟨HEq.rfl, HEq.rfl⟩

include sep amalg in
lemma glue_arrow (c : R ∈ J T)
    (d : ∀ {V : Over base.{u}} (f : V ⟶ T), R f → Arrow (pull f x) (pull f x'))
    (hd : ∀ {V W : Over base.{u}} (k : W ⟶ V) (f : V ⟶ T) (s : R f),
      HEq ((d f s).pre k) (d (k ≫ f) (R.downward_closed s k))) :
    ∃! b : Arrow x x', ∀ {V : Over base.{u}} (f : V ⟶ T) (s : R f), b.pre f = d f s := by
  obtain ⟨g,hg⟩ := glue_map sep amalg (x := x) (x' := x') (R := R)
    (fun f s => (d f s).hom)
    (fun k f s => (arrow_parts (pullComp _ _ _) (pullComp _ _ _) (hd k f s)).1) c
  obtain ⟨j,hj⟩ := glue_map sep amalg (x := x') (x' := x) (R := R)
    (fun f s => (d f s).inv)
    (fun k f s => (arrow_parts (pullComp _ _ _) (pullComp _ _ _) (hd k f s)).2) c
  have l : g.thenMap j = .refl x := by
    apply map_ext sep c
    intro V k s
    change (g.pre k).thenMap (j.pre k) = Map.refl _
    rw [hg k s,hj k s]
    exact (d k s).left
  have r : j.thenMap g = .refl x' := by
    apply map_ext sep c
    intro V k s
    change (j.pre k).thenMap (g.pre k) = Map.refl _
    rw [hg k s,hj k s]
    exact (d k s).right
  refine ⟨⟨g,j,l,r⟩, fun f s => Arrow.ext (hg f s) (hj f s), ?_⟩
  intro b hb
  exact Arrow.ext
    (map_ext sep c fun f s => (congrArg Arrow.hom (hb f s)).trans (hg f s).symm)
    (map_ext sep c fun f s => (congrArg Arrow.inv (hb f s)).trans (hj f s).symm)
end Sheaf
end ArrowDescent

namespace Frames
variable {δ : Change E} (m : Frames δ x y) (n : Frames δ x' y')
variable (sep : ∀ {T U : Over base.{u}} {R : Sieve T} (_ : R ∈ ArrowDescent.J T) {a b : T ⟶ U},
    (∀ (V : Over base.{u}) (k : V ⟶ T), R k → k ≫ a = k ≫ b) → a = b)
  (amalg : ∀ {T U : Over base.{u}} {R : Sieve T} (_ : R ∈ ArrowDescent.J T)
    (a : ∀ (V : Over base.{u}) (k : V ⟶ T), R k → (V ⟶ U)),
    (∀ V k e (W : Over base.{u}) (l : W ⟶ V),
      l ≫ a V k e = a W (l ≫ k) (R.downward_closed e l)) →
    ∃ b : T ⟶ U, ∀ V k e, k ≫ b = a V k e)

variable (orb : ∀ {V : Over base.{u}} (p q : V ⟶ y.data.P), p ≫ y.data.π = q ≫ y.data.π →
    ∃! g : V ⟶ G, y.data.act p g = q)
include sep amalg orb

lemma liftQ (b : Stacks.Object.Arrow y y') : ∃! a, m.Related n a b := by
  obtain ⟨a, ha, ua⟩ := ArrowDescent.glue_arrow sep amalg (x := x) (x' := x')
    (sections_cover y) (m.piece n b) (m.piece_pre n b orb)
  refine ⟨a, ?_, ?_⟩
  · intro V h p e
    rw [ha h ⟨p,e⟩]
    exact m.piece_fits n b orb _ _ p e
  · intro a' h
    apply ua
    intro V f s
    exact (m.unique_fit n b f s.choose s.choose_spec).unique
      (h f _ s.choose_spec) (m.piece_fits n b orb f s _ s.choose_spec)
end Frames


namespace Frames
lemma reverseArrow {δ : Change E} (m : Frames δ x y) (n : Frames δ x' y')
    (b : Stacks.Object.Arrow y y') : ∃! a, m.Related n a b :=
  m.liftQ n DesTorsors.local_ext DesTorsors.glue (DesTorsors.orbit _ y.data.principal) b

/-- Remaining geometric existence statements. -/
def comparison {E : Object U.{u}} (δ : Change E)
    (present : ∀ {T} (x : Object T), ∃ y, Nonempty (Frames δ x y))
    (realize : ∀ {T} (y : Torsor T), ∃ x, Nonempty (Frames δ x y)) : Comparison.{u} where
  Match := Frames δ
  pull := fun {_ _} f {_ _} m => m.restrict f
  pull_id m := m.restrict_id
  pull_comp := fun {_ _ _} g f {_ _} m => m.restrict_comp g f
  forward := present
  backward := realize
  Related := Related
  liftE := liftE
  liftQ := reverseArrow
  refl m := by intro V h p e; rfl
  comp := fun h k => related_comp _ _ _ h k
  res f := fun h => related_res _ _ f h

end Frames
end GeoVolumeTwo.MOD08


namespace GeoVolumeTwo.MOD08
open Elliptic.Object
open Specs.SchemeFoundations.RelativeProjectiveSpace (StandardCharts)
open ShortChanges
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

namespace CubicPull
variable {T V : Over base.{u}} {p : T ⟶ U} {C : StandardCharts T.left 2}
  {D : StandardCharts V.left 2}

structure PlaneMap (f : V ⟶ T) (C : StandardCharts T.left 2) (D : StandardCharts V.left 2) where
  g : (projectiveSpace V.left 2).left ⟶ (projectiveSpace T.left 2).left
  sq : IsPullback g (projectiveSpace V.left 2).hom (projectiveSpace T.left 2).hom f.left
  chart : ∀ i, ∃ h : D.opens i = g ⁻¹ᵁ C.opens i,
    ∀ j, g.appLE _ _ h.le (C.coord i j) = D.coord i j

def planeMap (f : V ⟶ T) (C : StandardCharts T.left 2) (D : StandardCharts V.left 2) :
    PlaneMap f C D := by
  apply Classical.choice
  obtain ⟨_,g,_,_,_,_,sq,ch⟩ := SchemeFoundations.RelativeProjectiveSpace.baseChange f.left 2 C D
  exact ⟨⟨g,sq,ch⟩⟩

variable {f : V ⟶ T} (P : PlaneMap f C D) (X : PointedCubic p C)
  {W : Over V.left}

def push (f : V ⟶ T) (W : Over V.left) : Over T.left := Over.mk (W.hom ≫ f.left)

def down (q : W ⟶ projectiveSpace V.left 2) : push f W ⟶ projectiveSpace T.left 2 :=
  Over.homMk (q.left ≫ P.g) (by rw [Category.assoc,P.sq.w,Over.w_assoc]; rfl)

def chartTest {A B : Scheme.{u}} (l : A ⟶ B) (b : Bool → Γ(A,⊤))
    (O : B.Opens) (c : Fin 3 → Γ(B,O)) : Prop :=
  let a := fun j => (𝟙 A : A ⟶ A).appLE ⊤ (l ⁻¹ᵁ O) (by simp) (b j)
  let z := fun j => l.app O (c j)
  equation (a false) (a true) (z 0) (z 1) (z 2)

lemma chartTest_comp {A B L : Scheme.{u}} (l : A ⟶ B) (g : B ⟶ L)
    (b : Bool → Γ(A,⊤)) {O : L.Opens} {O' : B.Opens} (h : O' = g ⁻¹ᵁ O)
    (c : Fin 3 → Γ(L,O)) :
    chartTest (l ≫ g) b O c ↔ chartTest l b O' (fun j => g.appLE O O' h.le (c j)) := by
  subst O'
  simp only [chartTest, Scheme.Hom.comp_preimage, Scheme.Hom.appLE_eq_app,
    Scheme.Hom.comp_app, CommRingCat.comp_apply]

def coefs (p : T ⟶ U) (W : Over T.left) (j : Bool) : Γ(W.left,⊤) :=
  W.hom.appTop (params p (coeff j))

lemma chart_iff {W : Over T.left} (q : W ⟶ projectiveSpace T.left 2) :
    OnCubic p C q ↔ ∀ i, chartTest q.left (coefs p W) (C.opens i) (C.coord i) := by
  have h (O : W.left.Opens) (j : Bool) :
      (𝟙 W.left : W.left ⟶ W.left).appLE ⊤ O (by simp) (coefs p W j) =
        W.hom.appLE ⊤ O (by simp) (params p (coeff j)) := by
    unfold coefs
    have ht : W.hom.appLE ⊤ ⊤ (by simp) = W.hom.appTop := W.hom.appLE_eq_app (U := ⊤)
    rw [← ht, ← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE,
      Category.id_comp]
  simp only [OnCubic, chartTest, h]

lemma on_iff (q : W ⟶ projectiveSpace V.left 2) :
    OnCubic p C (down P q) ↔ OnCubic (f ≫ p) D q := by
  rw [chart_iff, chart_iff]
  apply forall_congr'
  intro i
  obtain ⟨h,e⟩ := P.chart i
  have hc : coefs p (push f W) = coefs (f ≫ p) W := by
    funext j
    rw [coefs,coefs,params_comp]
    rfl
  rw [← hc]
  exact (chartTest_comp q.left P.g _ h (C.coord i)).trans (by simp only [e])

def inc : (baseChange f.left).obj X.curve ⟶ projectiveSpace V.left 2 :=
  Over.homMk (P.sq.lift (pullback.fst X.curve.hom f.left ≫ X.inclusion.left)
    (pullback.snd X.curve.hom f.left)
    (by rw [Category.assoc,Over.w,pullback.condition])) (P.sq.lift_snd _ _ _)

lemma inc_eq : (inc P X).left ≫ P.g = pullback.fst _ _ ≫ X.inclusion.left :=
  P.sq.lift_fst _ _ _

lemma inc_sq : IsPullback (pullback.fst X.curve.hom f.left) (inc P X).left X.inclusion.left P.g := by
  apply IsPullback.of_bot _ (inc_eq P X).symm P.sq
  rw [Over.w, Over.w]
  exact .of_hasPullback _ _

lemma represents (q : W ⟶ projectiveSpace V.left 2) :
    OnCubic (f ≫ p) D q ↔ ∃! a : W ⟶ (baseChange f.left).obj X.curve, a ≫ inc P X = q := by
  rw [← on_iff P, X.represents]
  have := X.closed
  have := (show IsClosedImmersion (inc P X).left from
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) (inc_sq P X) X.closed)
  constructor
  · rintro ⟨b,hb,_⟩
    have he : b.left ≫ X.inclusion.left = q.left ≫ P.g :=
      congrArg (fun a => a.left) hb
    let l := (inc_sq P X).lift b.left q.left he
    have hl : l ≫ (inc P X).left = q.left := (inc_sq P X).lift_snd _ _ _
    have hw : l ≫ ((baseChange f.left).obj X.curve).hom = W.hom :=
      by rw [← Over.w (inc P X), ← Category.assoc,hl,Over.w]
    refine ⟨Over.homMk l hw, Over.OverMorphism.ext hl, fun a ha => ?_⟩
    apply Over.OverMorphism.ext
    apply (cancel_mono (inc P X).left).mp
    exact (congrArg (fun a => a.left) ha).trans hl.symm
  · rintro ⟨a,ha,_⟩
    let l := a.left ≫ pullback.fst X.curve.hom f.left
    have hl : l ≫ X.inclusion.left = (down P q).left := by
      unfold l
      rw [Category.assoc, ← inc_eq P X, ← Category.assoc, ← Over.comp_left,ha]
      rfl
    have hw : l ≫ X.curve.hom = (push f W).hom := by
      rw [← Over.w X.inclusion, ← Category.assoc,hl,Over.w]
    refine ⟨Over.homMk l hw, Over.OverMorphism.ext hl, fun b hb => ?_⟩
    apply Over.OverMorphism.ext
    apply (cancel_mono X.inclusion.left).mp
    exact (congrArg (fun a => a.left) hb).trans hl.symm

def origin (f : V ⟶ T) (X : PointedCubic p C) :
    Over.mk (𝟙 V.left) ⟶ (baseChange f.left).obj X.curve :=
  Over.homMk (pullback.lift (f.left ≫ X.origin.left) (𝟙 _) (by simp [Over.w]))
    (pullback.lift_snd _ _ _)

lemma origin_eq : (origin f X ≫ inc P X).left ≫ P.g =
    f.left ≫ (X.origin ≫ X.inclusion).left := by
  rw [Over.comp_left,Category.assoc,inc_eq,← Category.assoc]
  simp [origin]

lemma vanishes {A B L : Scheme.{u}} (l : A ⟶ B) (g : B ⟶ L)
    {O : L.Opens} {O' : B.Opens} (h : O' = g ⁻¹ᵁ O) (c : Γ(L,O))
    (e : (l ≫ g).app O c = 0) : l.app O' (g.appLE O O' h.le c) = 0 := by
  subst O'
  rw [Scheme.Hom.appLE_eq_app]
  exact e

lemma marked : IsInfinity D (origin f X ≫ inc P X) := by
  obtain ⟨h,hc⟩ := P.chart 1
  obtain ⟨op,z0,z2⟩ := X.marked
  refine ⟨?_,?_,?_⟩
  · rw [h, ← Scheme.Hom.comp_preimage, origin_eq, Scheme.Hom.comp_preimage, op,
      Scheme.Hom.preimage_top]
  · rw [← hc 0]
    apply vanishes _ _ h
    rw [origin_eq,Scheme.Hom.comp_app,CommRingCat.comp_apply]
    exact (congrArg (fun t => f.left.app _ t) z0).trans (map_zero _)
  · rw [← hc 2]
    apply vanishes _ _ h
    rw [origin_eq,Scheme.Hom.comp_app,CommRingCat.comp_apply]
    exact (congrArg (fun t => f.left.app _ t) z2).trans (map_zero _)

def cubic (P : PlaneMap f C D) (X : PointedCubic p C) : PointedCubic (f ≫ p) D where
  curve := (baseChange f.left).obj X.curve
  inclusion := inc P X
  closed := MorphismProperty.of_isPullback (P := @IsClosedImmersion) (inc_sq P X) X.closed
  represents := represents P X
  origin := origin f X
  marked := marked P X

def Affine {A : Scheme.{u}} (X : PointedCubic p C) (l : A ⟶ X.curve.left)
    (x y : Γ(A,⊤)) : Prop :=
  let q := l ≫ X.inclusion.left
  ∃ h : ⊤ ≤ q ⁻¹ᵁ C.opens 2,
    q.appLE _ ⊤ h (C.coord 2 0) = x ∧ q.appLE _ ⊤ h (C.coord 2 1) = y

lemma affine_iff {A : Scheme.{u}} (l : A ⟶ (cubic P X).curve.left) (x y : Γ(A,⊤)) :
    Affine (cubic P X) l x y ↔ Affine X (l ≫ pullback.fst _ _) x y := by
  obtain ⟨h,hc⟩ := P.chart 2
  change (∃ w : ⊤ ≤ (l ≫ (inc P X).left) ⁻¹ᵁ D.opens 2,
    (l ≫ (inc P X).left).appLE _ ⊤ w (D.coord 2 0) = x ∧
    (l ≫ (inc P X).left).appLE _ ⊤ w (D.coord 2 1) = y) ↔ _
  unfold Affine
  rw [Category.assoc, ← inc_eq, ← Category.assoc]
  have hw : (l ≫ (inc P X).left) ⁻¹ᵁ D.opens 2 =
      ((l ≫ (inc P X).left) ≫ P.g) ⁻¹ᵁ C.opens 2 := by
    simp only [Scheme.Hom.comp_preimage, h]
  have hh (u : ⊤ ≤ (l ≫ (inc P X).left) ⁻¹ᵁ D.opens 2)
      (v : ⊤ ≤ ((l ≫ (inc P X).left) ≫ P.g) ⁻¹ᵁ C.opens 2) (j) :
      (l ≫ (inc P X).left).appLE _ ⊤ u (D.coord 2 j) =
      ((l ≫ (inc P X).left) ≫ P.g).appLE _ ⊤ v (C.coord 2 j) := by
    rw [← hc j, ← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE]
  constructor
  · rintro ⟨u,r,s⟩
    have v := u.trans hw.le
    exact ⟨v,(hh u v _).symm.trans r,(hh u v _).symm.trans s⟩
  · rintro ⟨v,r,s⟩
    have u := v.trans hw.ge
    exact ⟨u,(hh u v _).trans r,(hh u v _).trans s⟩

end CubicPull

namespace Universal
open CubicPull
variable {T V : Over base.{u}} {C : StandardCharts U.left 2}
  (X : PointedCubic (𝟙 U) C)
  (fam : Specs.GeoVolumeTwo.ShortCubic.families.{u})
  (cls : Specs.GeoVolumeTwo.ShortChanges.classification.{u})

def charts (T : Over base.{u}) : StandardCharts T.left 2 :=
  Classical.choice (SchemeFoundations.RelativeProjectiveSpace.standardCharts T.left 2)

def plane (C : StandardCharts U.left 2) (p : T ⟶ U) :=
  planeMap (p ≫ 𝟙 U) C (charts T)

def form (p : T ⟶ U) : PointedCubic p (charts T) where
  curve := (cubic (plane C p) X).curve
  inclusion := (cubic (plane C p) X).inclusion
  closed := (cubic (plane C p) X).closed
  represents q := by
    have h := (cubic (plane C p) X).represents q
    have e : OnCubic ((p ≫ 𝟙 U) ≫ 𝟙 U) (charts T) q = OnCubic p (charts T) q := by simp
    rw [e] at h
    exact h
  origin := (cubic (plane C p) X).origin
  marked := (cubic (plane C p) X).marked

def model (p : T ⟶ U) : Model (pull p (curveObj fam X)) :=
  Model.canonical _

def pointed (p q : T ⟶ U) :
    Arrow (pull p (curveObj fam X)) (pull q (curveObj fam X)) ≃ Pointed (form X p) (form X q) :=
  (model X fam p).arrows (model X fam q)

lemma affine (p : T ⟶ U) {W : Over T.left} (l : W ⟶ (form X p).curve) (x y : Γ(W.left,⊤)) :
    AffinePoint (form X p) l x y ↔ Affine X (l.left ≫ (model X fam p).proj) x y :=
  affine_iff (plane C p) X l.left x y

variable {p q r : T ⟶ U}

lemma eval (a : Arrow (pull p (curveObj fam X)) (pull q (curveObj fam X)))
    {W : Over T.left} (l : W ⟶ (form X p).curve) :
    (l ≫ (pointed X fam p q a).val.hom).left ≫ (model X fam q).proj =
      a.hom.app W.hom (l.left ≫ (model X fam p).proj)
        (by rw [Category.assoc,(model X fam p).sq.w,← Category.assoc]; exact congrArg (fun t => t ≫ (pull p (curveObj fam X)).along.left) (Over.w l)) := by
  rw [Over.comp_left, Category.assoc]
  refine ((model X fam p).toHom_eval (model X fam q) a.hom l.left).trans ?_
  congr 1
  exact Over.w l

def Raw (a : Arrow (pull p (curveObj fam X)) (pull q (curveObj fam X)))
    (v : Γ(T.left,⊤)ˣ) : Prop :=
  ∀ {A : Scheme.{u}} (h : A ⟶ T.left) (l : A ⟶ X.curve.left)
    (e : l ≫ X.curve.hom = h ≫ (p ≫ 𝟙 U).left) (x y : Γ(A,⊤)),
    Affine X l x y → Affine X (a.hom.app h l e) (h.appTop v.val ^ 2 * x) (h.appTop v.val ^ 3 * y)

lemma raw_iff (a : Arrow (pull p (curveObj fam X)) (pull q (curveObj fam X)))
    (v : Γ(T.left,⊤)ˣ) :
    Raw X fam a v ↔ Scales (form X p) (form X q) (pointed X fam p q a).val v := by
  constructor
  · intro H W l x y h
    rw [affine X fam p] at h
    rw [affine X fam q,eval]
    exact H _ _ _ _ _ h
  · intro H A h l e x y t
    let L : Over.mk h ⟶ (form X p).curve :=
      Over.homMk ((model X fam p).lift h l e) ((model X fam p).second _ _ _)
    have eq : L.left ≫ (model X fam p).proj = l := (model X fam p).first _ _ _
    have hl : AffinePoint (form X p) L x y := (affine X fam p L x y).mpr (eq.symm ▸ t)
    have u := H L x y hl
    rw [affine X fam q,eval] at u
    simpa only [eq] using! u

lemma eval_heq {T : Over base.{u}} {x y z w : Object T} {a : Arrow x y} {b : Arrow z w}
    (h : x = z) (k : y = w) (e : HEq a b)
    {A : Scheme.{u}} (i : A ⟶ T.left) {l : A ⟶ x.family.E} {l' : A ⟶ z.family.E}
    {s s'} (d : HEq l l') : HEq (a.hom.app i l s) (b.hom.app i l' s') := by
  subst z w; cases e; cases d; rfl

lemma raw_pre (k : V ⟶ T)
    {a : Arrow (pull p (curveObj fam X)) (pull q (curveObj fam X))}
    {b : Arrow (pull (k ≫ p) (curveObj fam X)) (pull (k ≫ q) (curveObj fam X))}
    (e : HEq (a.pre k) b) (g : T ⟶ G) (s : Raw X fam a (gmEquiv T g)) :
    Raw X fam b (gmEquiv V (k ≫ g)) := by
  intro A h l d x y t
  have w : l ≫ X.curve.hom = h ≫ (pull k (pull p (curveObj fam X))).along.left := by
    simpa only [pull,Over.comp_left,Category.assoc] using! d
  have z := eq_of_heq (eval_heq (pullComp _ _ _) (pullComp _ _ _) e h
    (l := l) (l' := l) (s := w) (s' := d) HEq.rfl)
  rw [← z]
  exact s (h ≫ k.left) l (w.trans (Category.assoc _ _ _).symm) x y t

def scalar (cls : Specs.GeoVolumeTwo.ShortChanges.classification.{u}) (a : Arrow (pull p (curveObj fam X)) (pull q (curveObj fam X))) : T ⟶ G :=
  (gmEquiv T).symm (unitsEquiv cls (form X p) (form X q) (pointed X fam p q a)).val

lemma scalar_spec (a : Arrow (pull p (curveObj fam X)) (pull q (curveObj fam X))) :
    q = scalar X fam cls a • p ∧ Raw X fam a (gmEquiv T (scalar X fam cls a)) := by
  rw [Trivial.smul_eq, scalar, Equiv.apply_symm_apply,raw_iff]
  exact ((cls (form X p) (form X q)).1 (pointed X fam p q a)).choose_spec.1

lemma scalar_unique (a : Arrow (pull p (curveObj fam X)) (pull q (curveObj fam X)))
    (g : T ⟶ G) (e : q = g • p) (s : Raw X fam a (gmEquiv T g)) :
    scalar X fam cls a = g := by
  apply (gmEquiv T).injective
  rw [scalar, Equiv.apply_symm_apply]
  symm
  apply ((cls (form X p) (form X q)).1 (pointed X fam p q a)).choose_spec.2
  exact ⟨by rw [Carries,Equiv.symm_apply_apply,← Trivial.smul_eq]; exact e,
    (raw_iff X fam a _).mp s⟩

lemma scalar_pre (k : V ⟶ T)
    {a : Arrow (pull p (curveObj fam X)) (pull q (curveObj fam X))}
    {b : Arrow (pull (k ≫ p) (curveObj fam X)) (pull (k ≫ q) (curveObj fam X))}
    (e : HEq (a.pre k) b) : scalar X fam cls b = k ≫ scalar X fam cls a := by
  have u := scalar_spec X fam cls a
  apply scalar_unique X fam cls b _ _ (raw_pre X fam k e _ u.2)
  exact (congrArg (fun t => k ≫ t) u.1).trans (ModObj.comp_smul ..)

lemma scalar_comp (comp : Specs.GeoVolumeTwo.ShortChanges.composition.{u})
    (a : Arrow (pull p (curveObj fam X)) (pull q (curveObj fam X)))
    (b : Arrow (pull q (curveObj fam X)) (pull r (curveObj fam X))) :
    scalar X fam cls (a.trans b) = scalar X fam cls b * scalar X fam cls a := by
  apply (gmEquiv T).injective
  have hm (g h : T ⟶ G) : gmEquiv T (g*h) = gmEquiv T g * gmEquiv T h :=
    ((gmIso base).hom.app (Opposite.op T)).hom.map_mul _ _
  rw [hm]
  simp only [scalar, Equiv.apply_symm_apply]
  have he : (pointed X fam p r (a.trans b)).val =
      (pointed X fam p q a).val.trans (pointed X fam q r b).val :=
    Iso.ext ((model X fam p).toHom_comp (model X fam q) (model X fam r) a.hom b.hom)
  symm
  apply ((cls (form X p) (form X r)).1 (pointed X fam p r (a.trans b))).choose_spec.2
  rw [he]
  have ha := ((cls (form X p) (form X q)).1 (pointed X fam p q a)).choose_spec.1
  have hb := ((cls (form X q) (form X r)).1 (pointed X fam q r b)).choose_spec.1
  exact comp _ _ _ _ _ _ _ ha.1 ha.2 hb.1 hb.2

lemma scalar_inj : Function.Injective (scalar X fam cls (p := p) (q := q)) := by
  intro a b e
  apply (pointed X fam p q).injective
  apply (unitsEquiv cls _ _).injective
  exact Subtype.ext ((gmEquiv T).symm.injective e)

lemma scalar_exists (g : T ⟶ G) (h : q = g • p) :
    ∃ a : Arrow (pull p (curveObj fam X)) (pull q (curveObj fam X)), scalar X fam cls a = g := by
  have hc : Carries p q (gmEquiv T g) := by
    rw [Carries, Equiv.symm_apply_apply,← Trivial.smul_eq]; exact h
  let e := (pointed X fam p q).trans (unitsEquiv cls (form X p) (form X q))
  refine ⟨e.symm ⟨gmEquiv T g, hc⟩, ?_⟩
  change (gmEquiv T).symm (e (e.symm _)).val = _
  rw [Equiv.apply_symm_apply,Equiv.symm_apply_apply]

end Universal

/-- The pointed isomorphisms between pullbacks of the universal family
are the arrows of the action groupoid, compatibly with restriction. -/
structure Weights (E : Object U.{u}) where
  unit : ∀ {T : Over base.{u}} {p q : T ⟶ U}, Arrow (pull p E) (pull q E) → (T ⟶ G)
  carries : ∀ {T} {p q : T ⟶ U} (a : Arrow (pull p E) (pull q E)), q = unit a • p
  inj : ∀ {T} {p q : T ⟶ U}, Function.Injective (unit (p := p) (q := q))
  exists_arrow : ∀ {T} {p q : T ⟶ U} (g : T ⟶ G), q = g • p →
    ∃ a : Arrow (pull p E) (pull q E), unit a = g
  comp : ∀ {T} {p q r : T ⟶ U} (a : Arrow (pull p E) (pull q E))
    (b : Arrow (pull q E) (pull r E)), unit (a.trans b) = unit b * unit a
  pre : ∀ {T V} (k : V ⟶ T) {p q : T ⟶ U} {a : Arrow (pull p E) (pull q E)}
    {b : Arrow (pull (k ≫ p) E) (pull (k ≫ q) E)}, HEq (a.pre k) b → unit b = k ≫ unit a

def weights {C : StandardCharts U.left 2} (X : PointedCubic (𝟙 U) C)
    (fam : Specs.GeoVolumeTwo.ShortCubic.families.{u})
    (cls : Specs.GeoVolumeTwo.ShortChanges.classification.{u})
    (comp : Specs.GeoVolumeTwo.ShortChanges.composition.{u}) : Weights (curveObj fam X) where
  unit := Universal.scalar X fam cls
  carries a := (Universal.scalar_spec X fam cls a).1
  inj := fun {_ _ _} {_ _} e => Universal.scalar_inj X fam cls e
  exists_arrow := Universal.scalar_exists X fam cls
  comp := Universal.scalar_comp X fam cls comp
  pre := fun {_ _} k {_ _ _ _} e => Universal.scalar_pre X fam cls k e

namespace Weights
open CartesianMonoidalCategory MonoidalCategory MonObj GrpObj ModObj
variable {E : Object U.{u}} (L : Weights E) {T V : Over base.{u}} {p q r s : T ⟶ U}

lemma unit_congr {a : Arrow (pull p E) (pull q E)} {b : Arrow (pull r E) (pull s E)}
    (hp : p = r) (hq : q = s) (e : HEq a b) : L.unit a = L.unit b := by
  subst r s; cases e; rfl

lemma heq {a : Arrow (pull p E) (pull q E)} {b : Arrow (pull r E) (pull s E)}
    (hp : p = r) (hq : q = s) (e : L.unit a = L.unit b) : HEq a b := by
  subst r s; exact heq_of_eq (L.inj e)

lemma pre_heq (k : V ⟶ T) {i j : V ⟶ U} {a : Arrow (pull p E) (pull q E)}
    {b : Arrow (pull i E) (pull j E)}
    (hi : i = k ≫ p) (hj : j = k ≫ q) (e : L.unit b = k ≫ L.unit a) :
    HEq (a.pre k) b := by
  subst i j
  let c : Arrow (pull (k ≫ p) E) (pull (k ≫ q) E) :=
    pullComp k p E ▸ pullComp k q E ▸ a.pre k
  have h : HEq (a.pre k) c := by unfold c; simp only; rfl
  exact h.trans (heq_of_eq (L.inj ((L.pre k h).trans e.symm)))

def change : Change E := fun p g => (L.exists_arrow g (smul_inv_smul g p).symm).choose

lemma unit_change (p : T ⟶ U) (g : T ⟶ G) : L.unit (L.change p g) = g :=
  (L.exists_arrow g (smul_inv_smul g p).symm).choose_spec

abbrev atlas : Torsor U.{u} := Stacks.trivialAtlas G U

lemma parameter {h : T ⟶ U} (z : T ⟶ atlas.data.P)
    (e : z ≫ atlas.data.π = h ≫ atlas.along) :
    h = (z ≫ snd U G) • (z ≫ atlas.data.uMap) := by
  change z ≫ fst U G = h ≫ 𝟙 U at e
  change h = (z ≫ snd U G) • (z ≫ ((snd U G)⁻¹ • fst U G))
  rw [ModObj.comp_smul, GrpObj.comp_inv, smul_inv_smul,e,Category.comp_id]

def chart (h : T ⟶ U) (z : T ⟶ atlas.data.P)
    (e : z ≫ atlas.data.π = h ≫ atlas.along) :
    Arrow (pull (z ≫ atlas.data.uMap) E) (pull h E) :=
  (L.exists_arrow _ (parameter z e)).choose

lemma chart_unit (h : T ⟶ U) (z : T ⟶ atlas.data.P)
    (e : z ≫ atlas.data.π = h ≫ atlas.along) :
    L.unit (L.chart h z e) = z ≫ snd U G :=
  (L.exists_arrow _ (parameter z e)).choose_spec

def frames : Frames L.change E atlas where
  iso := L.chart
  natural k h z e := by
    apply L.pre_heq _ (Category.assoc ..) rfl
    rw [chart_unit,chart_unit,Category.assoc]
  action h z e g := by
    apply L.heq (atlas.data.equiv z g) rfl
    rw [L.comp,chart_unit,chart_unit,unit_change]
    exact lift_snd _ _
  classify h t a := by
    have hz : lift h (L.unit a) ≫ atlas.data.π = h ≫ atlas.along := by
      change lift h (L.unit a) ≫ fst U G = h ≫ 𝟙 _
      simp
    have ht : lift h (L.unit a) ≫ atlas.data.uMap = t := by
      change lift h (L.unit a) ≫ ((snd U G)⁻¹ • fst U G) = t
      rw [ModObj.comp_smul,GrpObj.comp_inv,lift_snd,lift_fst]
      exact (inv_smul_eq_iff.mpr (L.carries a))
    refine ⟨lift h (L.unit a), ⟨hz,ht,L.heq ht rfl (by rw [chart_unit,lift_snd])⟩, ?_⟩
    rintro z ⟨w,c,d⟩
    apply CartesianMonoidalCategory.hom_ext
    · change z ≫ fst U G = h ≫ 𝟙 U at w
      rw [lift_fst,w,Category.comp_id]
    · rw [lift_snd]
      exact (L.chart_unit h z w).symm.trans (L.unit_congr c rfl d)

end Weights

theorem of_frames {C : StandardCharts U.left 2} (X : PointedCubic (𝟙 U) C)
    (fam : Specs.GeoVolumeTwo.ShortCubic.families.{u}) (L : Weights (curveObj fam X))
    (present : ∀ {T} (x : Object T), ∃ y, Nonempty (Frames L.change x y))
    (realize : ∀ {T} (y : Torsor T), ∃ x, Nonempty (Frames L.change x y)) :
    Specs.GeoVolumeTwo.MOD08.presentation.{u} := by
  apply presentation_of_normalized (Frames.comparison L.change present realize)
  refine ⟨C, X, (fam U _ C X).1, (fam U _ C X).2.1, ?_, ?_⟩
  · intro K _ _ b
    obtain ⟨hi,hg⟩ := (fam U _ C X).2.2 K b
    exact ⟨show ConnectedSpace ((baseChange b).obj X.curve).left from inferInstance,hg⟩
  · exact ⟨L.frames⟩

namespace Present
open CartesianMonoidalCategory MonoidalCategory MonObj GrpObj ModObj
variable {T V W Z : Over base.{u}} {E : Object U.{u}} {x : Object T}
  {y : Torsor T} {h j l : V ⟶ T}

structure Chart (E : Object U.{u}) (x : Object T) (h : V ⟶ T) where
  p : V ⟶ U
  a : Arrow (pull p E) (pull h x)

namespace Chart
variable (A : Chart E x h) (B : Chart E x j) (C : Chart E x l)

def pre (k : W ⟶ V) : Chart E x (k ≫ h) where
  p := k ≫ A.p
  a := pullComp k A.p E ▸ pullComp k h x ▸ A.a.pre k

lemma pre_a (k : W ⟶ V) : HEq (A.pre k).a (A.a.pre k) := by
  unfold pre
  simp only; rfl

def transition (e : h = j) : Arrow (pull A.p E) (pull B.p E) :=
  A.a.trans (show Arrow (pull h x) (pull B.p E) from (congrArg (fun i => pull i x) e).symm ▸ B.a.symm)

lemma transition_spec (e : h = j) : HEq ((A.transition B e).trans B.a) A.a := by
  subst j
  change HEq (A.a.trans (B.a.symm.trans B.a)) A.a
  rw [show B.a.symm.trans B.a = Arrow.refl _ from Arrow.ext B.a.right B.a.right]
  rfl

lemma transition_unique (e : h = j) (b : Arrow (pull A.p E) (pull B.p E))
    (d : HEq (b.trans B.a) A.a) : b = A.transition B e := by
  subst j
  change b = A.a.trans B.a.symm
  rw [← eq_of_heq d]
  change b = b.trans (B.a.trans B.a.symm)
  rw [show B.a.trans B.a.symm = Arrow.refl _ from Arrow.ext B.a.left B.a.left]
  rfl

lemma transition_comp (e : h = j) (e' : j = l) :
    (A.transition B e).trans (B.transition C e') = A.transition C (e.trans e') := by
  subst j l
  apply transition_unique
  exact (trans_heq (g := (B.transition C rfl).trans C.a) rfl rfl rfl HEq.rfl
    (B.transition_spec C rfl)).trans (A.transition_spec B rfl)

variable (L : Weights E)

def ratio (e : h = j) : V ⟶ G := L.unit (A.transition B e)

lemma ratio_congr {h' j' : V ⟶ T} {A' : Chart E x h'} {B' : Chart E x j'}
    (e : h = j) (e' : h' = j') (i : h = h') (k : j = j')
    (a : A.p = A'.p) (b : B.p = B'.p) (u : HEq A.a A'.a) (v : HEq B.a B'.a) :
    A.ratio B L e = A'.ratio B' L e' := by
  subst h' j' j
  exact L.unit_congr a b (trans_heq (congrArg (fun t => pull t E) a) rfl
    (congrArg (fun t => pull t E) b) u (by
      have aux {o o' : Object V} {c : Arrow o (pull h x)} {d : Arrow o' (pull h x)}
          (t : o = o') (z : HEq c d) : HEq c.symm d.symm := by subst o'; cases z; rfl
      exact aux (congrArg (fun t => pull t E) b) v))

lemma ratio_pre (e : h = j) (k : W ⟶ V) :
    (A.pre k).ratio (B.pre k) L (by rw [e]) = k ≫ A.ratio B L e := by
  subst j
  apply L.pre k
  have u : HEq (B.a.symm.pre k) (B.pre k).a.symm := by
    have aux {o o' z z' : Object W} {a : Arrow o z} {b : Arrow o' z'}
        (s : o = o') (t : z = z') (r : HEq a b) : HEq a.symm b.symm := by
      subst o' z'; cases r; rfl
    exact aux (pullComp _ _ _) (pullComp _ _ _) (B.pre_a k).symm
  exact trans_heq (pullComp _ _ _) (pullComp _ _ _) (pullComp _ _ _) (A.pre_a k).symm u

lemma ratio_comp (e : h = j) (e' : j = l) :
    A.ratio C L (e.trans e') = B.ratio C L e' * A.ratio B L e := by
  rw [ratio, ← transition_comp A B C e e',L.comp]; rfl

lemma pre_pre {S : Over base.{u}} {i : S ⟶ T} (M : Chart E x i) (g : V ⟶ S)
    (k : W ⟶ V) : HEq ((M.pre g).pre k).a (M.pre (k ≫ g)).a :=
  ((M.pre g).pre_a k).trans ((moduli.res_congr k (pullComp _ _ _).symm
    (pullComp _ _ _).symm (M.pre_a g)).trans
    ((moduli.res_comp k g M.a).trans (M.pre_a (k ≫ g)).symm))

lemma ratio_restrict {S : Over base.{u}} {i : S ⟶ T} (M : Chart E x i)
    (g : Z ⟶ V) (f : Z ⟶ S) (e : g ≫ h = f ≫ i) (k : W ⟶ Z) :
    (A.pre (k ≫ g)).ratio (M.pre (k ≫ f)) L (by simp [e]) =
      k ≫ (A.pre g).ratio (M.pre f) L e := by
  rw [← ratio_pre]
  exact ratio_congr _ _ _ _ _ (Category.assoc ..) (Category.assoc ..)
    (Category.assoc ..) (Category.assoc ..) (A.pre_pre g k).symm (M.pre_pre f k).symm

lemma ratio_one (e : h = j) (u : A.p = B.p) (v : HEq A.a B.a) : A.ratio B L e = 1 := by
  have hu : A.ratio A L rfl = 1 := by
    exact mul_right_cancel ((A.ratio_comp A A L rfl rfl).symm.trans (_root_.one_mul _).symm)
  exact (A.ratio_congr B L e rfl rfl e.symm rfl u.symm HEq.rfl v.symm).trans hu

def iso (e : h = j) : Trivial.IsoQ A.p B.p :=
  Trivial.iso (A.ratio B L e) (L.carries _)

lemma eval_iso (e : h = j) : Trivial.eval (A.iso B L e).hom = A.ratio B L e :=
  Trivial.eval_translate _ (L.carries (A.transition B e))

lemma iso_ext {p q : V ⟶ U} {a b : Trivial.IsoQ p q}
    (e : Trivial.eval a.hom = Trivial.eval b.hom) : a = b := by
  apply Stacks.Object.Arrow.ext (Trivial.eval_inj e)
  apply Trivial.eval_inj
  rw [Trivial.eval_inv,Trivial.eval_inv,e]

lemma iso_comp (e : h = j) (e' : j = l) :
    (A.iso B L e).trans (B.iso C L e') = A.iso C L (e.trans e') := by
  apply iso_ext
  simp only [Stacks.Object.Arrow.trans,Trivial.eval_comp,eval_iso]
  exact (A.ratio_comp B C L e e').symm

lemma eval_pre {p q : V ⟶ U} (a : Trivial.IsoQ p q) (k : W ⟶ V) :
    Trivial.eval (p := k ≫ p) (q := k ≫ q) (a.pre k).hom = k ≫ Trivial.eval a.hom := by
  unfold Trivial.eval
  simp only [Stacks.Object.Arrow.pre, Stacks.Object.Map.pre]
  rw [Trivial.formula a.hom,Category.id_comp,lift_snd,_root_.mul_one]
  rfl

lemma iso_pre {S : Over base.{u}} {i : S ⟶ T} (M : Chart E x i)
    (g : Z ⟶ V) (f : Z ⟶ S) (e : g ≫ h = f ≫ i) (k : W ⟶ Z) :
    HEq (((A.pre g).iso (M.pre f) L e).pre k)
      ((A.pre (k ≫ g)).iso (M.pre (k ≫ f)) L (by simp [e])) := by
  have aux {p q r s : W ⟶ U} {a : Trivial.IsoQ p q} {b : Trivial.IsoQ r s}
      (u : p = r) (v : q = s) (d : Trivial.eval a.hom = Trivial.eval b.hom) : HEq a b := by
    subst r s; exact heq_of_eq (iso_ext d)
  apply aux (p := k ≫ (A.pre g).p) (q := k ≫ (M.pre f).p)
    (Category.assoc ..).symm (Category.assoc ..).symm
  rw [eval_pre,eval_iso,eval_iso]
  exact (A.ratio_restrict L M g f e k).symm

end Chart

def sieve (E : Object U.{u}) (x : Object T) : Sieve T where
  arrows _ h := Nonempty (Chart E x h)
  downward_closed := by rintro V W h ⟨A⟩ k; exact ⟨A.pre k⟩

abbrev Covered (E : Object U.{u}) (x : Object T) :=
  sieve E x ∈ Descent.fppfTopologyOver base T

structure Patching (L : Weights E) (x : Object T) (y : Torsor T) where
  c : ∀ {V : Over base.{u}} {h : V ⟶ T} (A : Chart E x h),
    Stacks.Object.Arrow (Stacks.Object.pull h y) (Trivial.obj A.p)
  compat : ∀ {V W Z : Over base.{u}} {h : V ⟶ T} {i : W ⟶ T}
    (A : Chart E x h) (B : Chart E x i) (g : Z ⟶ V) (f : Z ⟶ W) (e : g ≫ h = f ≫ i),
    HEq (((c A).pre g).trans ((A.pre g).iso (B.pre f) L e)) ((c B).pre f)

lemma patch (L : Weights E) (hx : Covered E x) : ∃ y, Nonempty (Patching L x y) := by
  let I := Σ V : Over base.{u}, Σ h : V ⟶ T, Chart E x h
  let B : I → Over base := fun i => i.1
  let f : ∀ i : I, B i ⟶ T := fun i => i.2.1
  let A : ∀ i : I, Chart E x (f i) := fun i => i.2.2
  have hc : Sieve.ofArrows B f ∈ Descent.fppfTopologyOver base T := by
    apply (Descent.fppfTopologyOver base).superset_covering _ hx
    rintro V h ⟨M⟩
    exact Sieve.le_generate _ _ _ (show Presieve.ofArrows B f h from Presieve.ofArrows.mk (⟨V,h,M⟩ : I))
  obtain ⟨y,c,w⟩ := (quotient.1.1 f hc).2
    (fun i => Trivial.obj (A i).p)
    (fun i j _ g h e => ((A i).pre g).iso ((A j).pre h) L e)
    (fun i j _ g h e _ k => (A i).iso_pre L (A j) g h e k)
    (fun i j k _ g h l e e' => ((A i).pre g).iso_comp ((A j).pre h) ((A k).pre l) L e e')
  exact ⟨y, ⟨⟨fun {V h} M => c ⟨V,h,M⟩, fun {V W Z h i} M N g k e =>
    w ⟨V,h,M⟩ ⟨W,i,N⟩ Z g k e⟩⟩⟩

namespace Patching
variable {L : Weights E} (D : Patching L x y)
  (A : Chart E x h) (B : Chart E x j)

def encode : V ⟶ y.data.P :=
  (D.c A).inv.app (𝟙 _) (lift A.p 1) (by
    change lift A.p (1 : V ⟶ G) ≫ fst U G = 𝟙 V ≫ A.p; simp)

lemma over_encode : D.encode A ≫ y.data.π = h ≫ y.along := by
  unfold encode
  rw [Stacks.Object.Map.over,Category.id_comp]

lemma param : D.encode A ≫ y.data.uMap = A.p := by
  unfold encode
  rw [Stacks.Object.Map.preserve]
  change lift A.p (1 : V ⟶ G) ≫ ((snd U G)⁻¹ • fst U G) = A.p
  simp [ModObj.comp_smul, GrpObj.comp_inv]

def coord (k : W ⟶ V) (z : W ⟶ y.data.P) (e : z ≫ y.data.π = k ≫ h ≫ y.along) : W ⟶ G :=
  (D.c A).hom.app k z e ≫ snd U G

lemma coord_inj (k : W ⟶ V) (z z' : W ⟶ y.data.P) (e e')
    (l : D.coord A k z e = D.coord A k z' e') : z = z' := by
  have eq : (D.c A).hom.app k z e = (D.c A).hom.app k z' e' := by
    apply CartesianMonoidalCategory.hom_ext
    · exact ((D.c A).hom.over _ _ _).trans ((D.c A).hom.over _ _ _).symm
    · exact l
  have m : ((D.c A).hom.thenMap (D.c A).inv).app k z e =
      ((D.c A).hom.thenMap (D.c A).inv).app k z' e' := by
    simp only [Stacks.Object.Map.thenMap]; congr 1
  rw [(D.c A).left] at m
  exact m

lemma coord_one (k : W ⟶ V) :
    D.coord A k (k ≫ D.encode A) (by rw [Category.assoc, over_encode]) = 1 := by
  let e : lift A.p (1 : V ⟶ G) ≫ fst U G = 𝟙 V ≫ A.p := by simp
  have u := congrArg (fun a : Trivial.Hom A.p A.p => a.app (𝟙 V) (lift A.p 1) e) (D.c A).right
  change (D.c A).hom.app (𝟙 V) (D.encode A) _ = lift A.p (1 : V ⟶ G) at u
  have r := congrArg (fun t => k ≫ t ≫ snd U G) u
  simp only [← Category.assoc, Stacks.Object.Map.natural, Category.comp_id,
    lift_snd, MonObj.comp_one] at r
  exact r

lemma coord_act (k : W ⟶ V) z e (g : W ⟶ G) :
    D.coord A k (y.data.act z g) ((y.data.over z g).trans e) = D.coord A k z e * g := by
  unfold coord
  rw [(D.c A).hom.action]
  exact lift_snd _ _

lemma coord_change {i : W ⟶ T} (M : Chart E x i) (g : Z ⟶ V) (f : Z ⟶ W)
    (e : g ≫ h = f ≫ i) (z : Z ⟶ y.data.P) (u v) :
    D.coord M f z v = (A.pre g).ratio (M.pre f) L e * D.coord A g z u := by
  have r := D.compat A M g f e
  have r' := (DesTorsors.arrow_parts
    (show Stacks.Object.pull g (Stacks.Object.pull h y) =
      Stacks.Object.pull f (Stacks.Object.pull i y) by
      rw [Stacks.Object.pullComp,Stacks.Object.pullComp,e]) rfl r).1
  have a := DesTorsors.eval_heq
    (show Stacks.Object.pull g (Stacks.Object.pull h y) =
      Stacks.Object.pull f (Stacks.Object.pull i y) by
      rw [Stacks.Object.pullComp,Stacks.Object.pullComp,e]) rfl r' (𝟙 Z)
    (p := z) (p' := z) (e := by rw [Category.id_comp]; exact u)
    (e' := by rw [Category.id_comp]; exact v) HEq.rfl
  have d := congrArg (fun t => t ≫ snd U G) (eq_of_heq a).symm
  simp only [Stacks.Object.Arrow.trans,Stacks.Object.Arrow.pre,Stacks.Object.Map.thenMap,
    Stacks.Object.Map.pre,Category.id_comp,Chart.iso,Trivial.iso,Trivial.translate,lift_snd] at d
  exact d

lemma encode_change {i : W ⟶ T} (M : Chart E x i) (g : Z ⟶ V) (f : Z ⟶ W)
    (e : g ≫ h = f ≫ i) :
    g ≫ D.encode A = y.data.act (f ≫ D.encode M) ((A.pre g).ratio (M.pre f) L e) := by
  have u : (g ≫ D.encode A) ≫ y.data.π = g ≫ h ≫ y.along := by
    rw [Category.assoc,over_encode]
  have v : (g ≫ D.encode A) ≫ y.data.π = f ≫ i ≫ y.along := by
    rw [u,← Category.assoc,e,Category.assoc]
  have w : (f ≫ D.encode M) ≫ y.data.π = f ≫ i ≫ y.along := by
    rw [Category.assoc,over_encode]
  apply D.coord_inj M f _ _ v ((y.data.over _ _).trans w)
  rw [D.coord_change A M g f e _ u v,D.coord_act M f _ w,coord_one,coord_one,_root_.one_mul,_root_.mul_one]

lemma encode_nat (k : W ⟶ V) : k ≫ D.encode A = D.encode (A.pre k) := by
  have e := (Category.id_comp (k ≫ h)).symm
  have t : (A.pre k).ratio ((A.pre k).pre (𝟙 W)) L e = 1 :=
    Chart.ratio_one _ _ _ _ (Category.id_comp _).symm
      ((moduli.res_id (A.pre k).a).symm.trans ((A.pre k).pre_a (𝟙 W)).symm)
  rw [D.encode_change A (A.pre k) k (𝟙 W) e,t,y.data.unit,Category.id_comp]

lemma encode_ratio (e : h = j) :
    D.encode A = y.data.act (D.encode B) (A.ratio B L e) := by
  have eq : 𝟙 V ≫ h = 𝟙 V ≫ j := by rw [e]
  have u := D.encode_change A B (𝟙 V) (𝟙 V) eq
  rw [Category.id_comp, Category.id_comp] at u
  rw [A.ratio_pre B L e (𝟙 V), Category.id_comp] at u
  exact u

def twist (g : V ⟶ G) : Chart E x h :=
  ⟨g⁻¹ • A.p, (L.change A.p g).trans A.a⟩

lemma encode_twist (g : V ⟶ G) :
    D.encode (twist (L := L) A g) = y.data.act (D.encode A) g := by
  have e : (twist (L := L) A g).transition A rfl = L.change A.p g :=
    (Chart.transition_unique _ _ _ _ HEq.rfl).symm
  rw [D.encode_ratio _ A rfl,Chart.ratio,e,L.unit_change]

lemma encode_inj {M N : Chart E x h} (eq : D.encode M = D.encode N) : M = N := by
  have he := D.encode_ratio M N rfl
  rw [eq] at he
  have hr : M.ratio N L rfl = 1 :=
    (DesTorsors.orbit _ y.data.principal (D.encode N) (D.encode N) rfl).unique
      he.symm (y.data.unit _)
  have hp : M.p = N.p := by rw [← D.param M,eq,D.param]
  obtain ⟨p,a⟩ := M
  obtain ⟨q,b⟩ := N
  change p = q at hp
  subst q
  have hu : L.unit (Arrow.refl (pull p E)) = 1 := by
    have u := L.comp (Arrow.refl (pull p E)) (Arrow.refl (pull p E))
    exact mul_right_cancel (u.symm.trans (_root_.one_mul _).symm)
  have d : (Chart.mk p a).transition (Chart.mk p b) rfl = Arrow.refl _ :=
    L.inj (hr.trans hu.symm)
  have u := (Chart.mk p a).transition_spec (Chart.mk p b) rfl
  rw [d] at u
  have : b = a := eq_of_heq u
  subst b; rfl

lemma local_surj (z : V ⟶ y.data.P) (e : z ≫ y.data.π = h ≫ y.along)
    (u : sieve E x h) : ∃ M : Chart E x h, D.encode M = z := by
  obtain ⟨M⟩ := u
  obtain ⟨g,hg,_⟩ := DesTorsors.orbit _ y.data.principal (D.encode M) z
    ((D.over_encode M).trans e.symm)
  exact ⟨twist (L := L) M g,(D.encode_twist M g).trans hg⟩

lemma param_surj (z : V ⟶ y.data.P) (e : z ≫ y.data.π = h ≫ y.along)
    (u : sieve E x h) :
    ∃ a : Arrow (pull (z ≫ y.data.uMap) E) (pull h x), D.encode ⟨_,a⟩ = z := by
  obtain ⟨⟨p,a⟩,d⟩ := D.local_surj z e u
  have t : p = z ≫ y.data.uMap := (D.param ⟨p,a⟩).symm.trans
    (congrArg (fun v => v ≫ y.data.uMap) d)
  subst p
  exact ⟨a,d⟩

lemma lift_chart (z : V ⟶ y.data.P) (e : z ≫ y.data.π = h ≫ y.along)
    (k : W ⟶ V) (u : sieve E x (k ≫ h)) :
    ∃ a : Arrow (pull k (pull (z ≫ y.data.uMap) E)) (pull k (pull h x)),
      ∃ M : Chart E x (k ≫ h), D.encode M = k ≫ z ∧ HEq a M.a := by
  obtain ⟨M,w⟩ := D.local_surj (k ≫ z) (by rw [Category.assoc,e,Category.assoc]) u
  have t : k ≫ z ≫ y.data.uMap = M.p := by
    rw [← Category.assoc,← w,D.param]
  rw [pullComp,pullComp,t]
  exact ⟨M.a,M,w,HEq.rfl⟩

lemma surj (hx : Covered E x) (z : V ⟶ y.data.P) (e : z ≫ y.data.π = h ≫ y.along) :
    ∃ a : Arrow (pull (z ≫ y.data.uMap) E) (pull h x), D.encode ⟨_,a⟩ = z := by
  let R := (sieve E x).pullback h
  have c : R ∈ ArrowDescent.J V := ArrowDescent.J.pullback_stable h (DesTorsors.fppf_le hx)
  choose a M w t using fun (W : Over base.{u}) (k : W ⟶ V) (u : R k) => D.lift_chart z e k u
  have eq {W : Over base.{u}} (k : W ⟶ V) (u : R k) :
      (M W k u).p = k ≫ z ≫ y.data.uMap := by
    rw [← D.param, w,Category.assoc]
  have parts {W Z : Over base.{u}} (l : Z ⟶ W) (k : W ⟶ V) (u : R k) :
      HEq ((a W k u).pre l) (a Z (l ≫ k) (R.downward_closed u l)) := by
    have v := R.downward_closed u l
    have hn : HEq ((M W k u).pre l) (M Z (l ≫ k) v) := by
      have aux {i j : Z ⟶ T} (B : Chart E x i) (C : Chart E x j)
          (r : i = j) (d : D.encode B = D.encode C) : HEq B C := by
        subst j; exact heq_of_eq (D.encode_inj d)
      apply aux _ _ (Category.assoc ..).symm
      rw [← D.encode_nat,w,w,Category.assoc]
    have ha : HEq ((M W k u).pre l).a (M Z (l ≫ k) v).a := by
      have aux {i j : Z ⟶ T} {B : Chart E x i} {C : Chart E x j}
          (r : i = j) (d : HEq B C) : HEq B.a C.a := by subst j; cases d; rfl
      exact aux (Category.assoc ..).symm hn
    have src : pull k (pull (z ≫ y.data.uMap) E) = pull (M W k u).p E :=
      by rw [pullComp,eq]
    exact (moduli.res_congr l src (pullComp _ _ _) (t W k u)).trans
      (((M W k u).pre_a l).symm.trans (ha.trans (t _ _ v).symm))
  obtain ⟨b,hb,_⟩ := ArrowDescent.glue_arrow DesTorsors.local_ext DesTorsors.glue c
    (fun {W} => a W) parts
  let B : Chart E x h := ⟨_,b⟩
  refine ⟨b,DesTorsors.local_ext c ?_⟩
  intro W k u
  change k ≫ D.encode B = _
  rw [D.encode_nat]
  have d : B.pre k = M W k u := by
    have aux {A C : Chart E x (k ≫ h)} (r : A.p = C.p) (i : HEq A.a C.a) : A = C := by
      cases A; cases C; cases r; cases i; rfl
    exact aux (eq k u).symm ((B.pre_a k).trans ((heq_of_eq (hb k u)).trans (t W k u)))
  rw [d,w]

variable (hx : Covered E x)

def decode (hx : Covered E x) (h : V ⟶ T) (z : V ⟶ y.data.P) (e : z ≫ y.data.π = h ≫ y.along) :
    Chart E x h := ⟨_, (D.surj hx z e).choose⟩

lemma encode_decode (h : V ⟶ T) (z : V ⟶ y.data.P) (e : z ≫ y.data.π = h ≫ y.along) :
    D.encode (D.decode hx h z e) = z := (D.surj hx z e).choose_spec

lemma heq_a {M N : Chart E x h} (u : M = N) : HEq M.a N.a := by subst N; rfl

def frames (hx : Covered E x) : Frames L.change x y where
  iso h z e := (D.decode hx h z e).a
  natural k h z e := by
    refine ((D.decode hx h z e).pre_a k).symm.trans ?_
    apply heq_a
    apply D.encode_inj
    rw [← encode_nat,encode_decode,encode_decode]
  action h z e g := by
    exact heq_a (show D.decode hx h _ _ = twist (L := L) (D.decode hx h z e) g by
      apply D.encode_inj
      rw [encode_decode,encode_twist,encode_decode])
  classify h t a := by
    let M : Chart E x h := ⟨t,a⟩
    refine ⟨D.encode M, ⟨D.over_encode M,D.param M,heq_a (D.encode_inj
      (show D.encode (D.decode hx h _ (D.over_encode M)) = D.encode M from
        D.encode_decode hx h _ _))⟩,?_⟩
    rintro z ⟨e,u,i⟩
    have d : D.decode hx h z e = M := by
      have aux {A B : Chart E x h} (r : A.p = B.p) (j : HEq A.a B.a) : A = B := by
        cases A; cases B; cases r; cases j; rfl
      exact aux u i
    exact (D.encode_decode hx h z e).symm.trans (congrArg D.encode d)
end Patching

lemma forward (L : Weights E) (hx : Covered E x) : ∃ y, Nonempty (Frames L.change x y) := by
  obtain ⟨y,⟨D⟩⟩ := patch L hx
  exact ⟨y,⟨D.frames hx⟩⟩

end Present

namespace Universal
variable {T : Over base.{u}} {C : StandardCharts U.left 2}
  (X : PointedCubic (𝟙 U) C)
  (fam : Specs.GeoVolumeTwo.ShortCubic.families.{u})
  (cls : Specs.GeoVolumeTwo.ShortChanges.classification.{u})
  (pres : Specs.GeoVolumeTwo.ShortCubic.presentations.{u})

include cls in
lemma from_form {p : T ⟶ U} {D : StandardCharts T.left 2} (Y : PointedCubic p D) :
    Nonempty (Arrow (pull p (curveObj fam X)) (curveObj fam Y)) := by
  have c : Carries p p (gmEquiv T 1) := by
    rw [Carries,Equiv.symm_apply_apply,act_one]
  obtain ⟨e,_,_⟩ := (cls (form X p) Y).2 _ c
  exact ⟨((model X fam p).arrows (curveModel fam Y)).symm e⟩

include cls pres in
lemma covered (T : Over base.{u}) (F : Family T.left) :
    Present.Covered (curveObj fam X) (actual T F) := by
  choose O mem p D cubicAt iso using localPresentation fam pres T F
  let B : T.left → Over base := fun t => Over.mk ((O t).1.ι ≫ T.hom)
  let f : ∀ t, B t ⟶ T := fun t => Over.homMk (O t).1.ι rfl
  have c : Sieve.ofArrows B f ∈ Descent.fppfTopologyOver base T := by
    rw [Descent.fppfTopologyOver, GrothendieckTopology.mem_over_iff,Sieve.overEquiv_ofArrows]
    apply Precoverage.generate_mem_toGrothendieck
    apply Scheme.zariskiPrecoverage_le_fppfPrecoverage
    apply (Scheme.ofArrows_mem_precoverage_iff _).mpr
    exact ⟨fun t => ⟨t,⟨t,mem t⟩,rfl⟩, fun t => (inferInstance : IsOpenImmersion (O t).1.ι)⟩
  apply (Descent.fppfTopologyOver base).superset_covering _ c
  rintro V h ⟨W,k,_,⟨t⟩,rfl⟩
  obtain ⟨a⟩ := from_form X fam cls (cubicAt t)
  obtain ⟨b⟩ := iso t
  let M : Present.Chart (curveObj fam X) (actual T F) (f t) := ⟨p t,a.trans b.symm⟩
  exact ⟨M.pre k⟩

include cls pres in
lemma present (L : Weights (curveObj fam X)) (x : Object T) :
    ∃ y, Nonempty (Frames L.change x y) := by
  obtain ⟨y,⟨m⟩⟩ := Present.forward L (covered X fam cls pres x.B x.family)
  have eq : pull x.along (actual x.B x.family) = x := by simp [pull,actual]
  refine ⟨Stacks.Object.pull x.along y, ?_⟩
  exact Eq.mp (congrArg (fun z => Nonempty (Frames L.change z (Stacks.Object.pull x.along y))) eq) ⟨m.restrict x.along⟩
end Universal

theorem of_realization (fam : Specs.GeoVolumeTwo.ShortCubic.families.{u})
    (ex : Specs.GeoVolumeTwo.ShortCubic.existence.{u})
    (pres : Specs.GeoVolumeTwo.ShortCubic.presentations.{u})
    (cls : Specs.GeoVolumeTwo.ShortChanges.classification.{u})
    (comp : Specs.GeoVolumeTwo.ShortChanges.composition.{u})
    (realize : ∀ {C : StandardCharts U.left 2} (X : PointedCubic (𝟙 U) C)
      {T} (y : Torsor T), ∃ x, Nonempty (Frames (weights X fam cls comp).change x y)) :
    Specs.GeoVolumeTwo.MOD08.presentation.{u} := by
  obtain ⟨X⟩ := ex U (𝟙 U) (Universal.charts U)
  exact of_frames X fam (weights X fam cls comp)
    (Universal.present X fam cls pres _) (realize X)

namespace Realize
open Present
variable {V W : Over base.{u}} {E : Object U.{u}} (L : Weights E)
  (D : Stacks.Pair G U.{u}) {x : Object D.T} (A : Chart E x D.π)

/-- A single isomorphism on the total space, with the prescribed
coordinate changes on the self-overlap of the torsor. -/
def Equivariant : Prop :=
  ∀ {V : Over base.{u}} (p : V ⟶ D.P) (g : V ⟶ G),
    (A.pre (D.act p g)).ratio (A.pre p) L (D.over p g) = g

lemma ratio_eq {T : Over base.{u}} {x : Object T} {i j : V ⟶ T}
    (B : Chart E x i) (C : Chart E x j) (e : i = j) (h : B.ratio C L e = 1) :
    HEq B C := by
  subst j
  have u : C.p = B.p :=
    (L.carries (B.transition C rfl)).trans (by rw [← Chart.ratio, h,_root_.one_smul])
  obtain ⟨p,a⟩ := B
  obtain ⟨q,b⟩ := C
  change q = p at u
  subst q
  have hu : L.unit (Arrow.refl (pull p E)) = 1 := by
    have v := L.comp (Arrow.refl (pull p E)) (Arrow.refl (pull p E))
    exact mul_right_cancel (v.symm.trans (_root_.one_mul _).symm)
  have d : (Chart.mk p a).transition (Chart.mk p b) rfl = Arrow.refl _ := L.inj (h.trans hu.symm)
  have v := (Chart.mk p a).transition_spec (Chart.mk p b) rfl
  rw [d] at v
  have : b = a := eq_of_heq v
  subst b; rfl

lemma ratio_same {T : Over base.{u}} {x : Object T} {i j : V ⟶ T}
    {B : Chart E x i} {C : Chart E x j} (e : i = j) (h : HEq B C) :
    B.ratio C L e = 1 := by
  subst j; cases h
  exact Chart.ratio_one _ _ _ _ rfl HEq.rfl

variable {h : V ⟶ D.T} (M : Chart E x h) (eqv : Equivariant L D A)
include eqv

lemma unique (p q : V ⟶ D.P) (e : p ≫ D.π = q ≫ D.π) (u : HEq (A.pre p) (A.pre q)) :
    p = q := by
  obtain ⟨g,rfl,_⟩ := DesTorsors.orbit _ D.principal p q e
  have t := (eqv p g).symm.trans (ratio_same L (D.over p g) u.symm)
  rw [t,D.unit]

lemma local_section (p : V ⟶ D.P) (e : p ≫ D.π = h) :
    ∃ q : V ⟶ D.P, q ≫ D.π = h ∧ HEq (A.pre q) M := by
  let g := M.ratio (A.pre p) L e.symm
  refine ⟨D.act p g,(D.over p g).trans e,ratio_eq L _ _ ((D.over p g).trans e) ?_⟩
  apply mul_left_cancel (a := g)
  rw [_root_.mul_one]
  have t := (A.pre (D.act p g)).ratio_comp M (A.pre p) L ((D.over p g).trans e) e.symm
  exact t.symm.trans (eqv p g)

omit eqv in
lemma pre_assoc {i : V ⟶ D.T} (B : Chart E x i) {Z : Over base.{u}} (p : Z ⟶ V) (k : W ⟶ Z) :
    HEq ((B.pre p).pre k) (B.pre (k ≫ p)) := by
  have aux {i j : W ⟶ D.T} {B : Chart E x i} {C : Chart E x j}
      (d : i = j) (t : B.p = C.p) (u : HEq B.a C.a) : HEq B C := by
    subst j; cases B; cases C; cases t; cases u; rfl
  exact aux (Category.assoc ..).symm (Category.assoc ..).symm (B.pre_pre p k)

omit eqv in
lemma pre_congr {i j : V ⟶ D.T} {B : Chart E x i} {C : Chart E x j}
    (d : i = j) (u : HEq B C) (k : W ⟶ V) : HEq (B.pre k) (C.pre k) := by
  subst j; cases u; rfl

lemma global_section :
    ∃! q : V ⟶ D.P, q ≫ D.π = h ∧ HEq (A.pre q) M := by
  obtain ⟨R,c,u⟩ := DesTorsors.trivialCover _ D.principal
  let S := R.pullback h
  have hc : S ∈ DesTorsors.J base V := (DesTorsors.J base).pullback_stable _ c
  have loc (W : Over base.{u}) (k : W ⟶ V) (s : S k) :
      ∃ q : W ⟶ D.P, q ≫ D.π = k ≫ h ∧ HEq (A.pre q) (M.pre k) := by
    obtain ⟨p,e,_⟩ := u (k ≫ h) s
    exact local_section L D A (M.pre k) eqv p e
  choose q d t using loc
  obtain ⟨z,hz⟩ := DesTorsors.glue hc q (by
    intro W k s Z l
    apply unique L D A eqv
    · rw [Category.assoc,d,d,Category.assoc]
    · exact (pre_assoc D A _ l).symm.trans ((pre_congr D (d W k s) (t W k s) l).trans
        ((pre_assoc D M k l).trans (t _ _ _).symm)))
  have w : z ≫ D.π = h := by
    apply DesTorsors.local_ext hc
    intro W k s
    rw [← Category.assoc,hz W k s,d]
  have r : HEq (A.pre z) M := by
    apply ratio_eq L _ _ w
    apply DesTorsors.local_ext hc
    intro W k s
    rw [← Chart.ratio_pre, MonObj.comp_one]
    apply ratio_same
    refine (pre_assoc D A z k).trans ?_
    rw [hz W k s]
    exact t W k s
  exact ⟨z,⟨w,r⟩,fun p hp => unique L D A eqv p z (hp.1.trans w.symm) (hp.2.trans r.symm)⟩

omit eqv in
lemma parts {i j : V ⟶ D.T} {B : Chart E x i} {C : Chart E x j}
    (d : i = j) (u : HEq B C) : B.p = C.p ∧ HEq B.a C.a := by
  subst j; cases u; exact ⟨rfl,HEq.rfl⟩

omit eqv in
lemma ext {i j : V ⟶ D.T} {B : Chart E x i} {C : Chart E x j}
    (d : i = j) (t : B.p = C.p) (u : HEq B.a C.a) : HEq B C := by
  subst j; cases B; cases C; cases t; cases u; rfl

abbrev pairObj (D : Stacks.Pair G U.{u}) : Torsor D.T := ⟨D,𝟙 _⟩

omit eqv in
def atSection (c : A.p = D.uMap) (h : V ⟶ D.T) (p : V ⟶ D.P)
    (e : p ≫ D.π = h ≫ 𝟙 D.T) : Arrow (pull (p ≫ D.uMap) E) (pull h x) :=
  let i : (A.pre p).p = p ≫ D.uMap := congrArg (fun t => p ≫ t) c
  let j := e.trans (Category.comp_id _)
  i ▸ j ▸ (A.pre p).a

omit eqv in
lemma at_heq (c : A.p = D.uMap) (h : V ⟶ D.T) p e :
    HEq (atSection D A c h p e) (A.pre p).a := by
  unfold atSection
  simp only [eqRec_heq_iff]; rfl

def frames (L : Weights E) (D : Stacks.Pair G U.{u}) {x : Object D.T}
    (A : Chart E x D.π) (c : A.p = D.uMap) (eqv : Equivariant L D A) :
    Frames L.change x (pairObj D) where
  iso := atSection D A c
  natural k h p e := by
    have j : p ≫ D.π = h := e.trans (Category.comp_id _)
    have i : (A.pre p).p = p ≫ D.uMap := congrArg (fun t => p ≫ t) c
    refine (moduli.res_congr k (congrArg (fun t => pull t E) i.symm)
      (congrArg (fun t => pull t x) j.symm) (at_heq D A c h p e)).trans ?_
    exact ((A.pre p).pre_a k).symm.trans
      ((parts D (Category.assoc ..).symm (pre_assoc D A p k)).2.trans (at_heq D A c _ _ _).symm)
  action h p e g := by
    have j : p ≫ D.π = h := e.trans (Category.comp_id _)
    have i : (A.pre p).p = p ≫ D.uMap := congrArg (fun t => p ≫ t) c
    have d : (A.pre (D.act p g)).p = g⁻¹ • (p ≫ D.uMap) :=
      (congrArg (fun t => D.act p g ≫ t) c).trans (D.equiv p g)
    have r := L.heq d i ((eqv p g).trans (L.unit_change _ _).symm)
    refine (at_heq D A c _ _ _).trans ?_
    refine ((A.pre (D.act p g)).transition_spec (A.pre p) (D.over p g)).symm.trans ?_
    exact trans_heq (congrArg (fun t => pull t E) d) (congrArg (fun t => pull t E) i)
      (congrArg (fun t => pull t x) j) r (at_heq D A c h p e).symm
  classify h t a := by
    let B : Chart E x h := ⟨t,a⟩
    obtain ⟨p,⟨e,i⟩,u⟩ := global_section L D A B eqv
    have d := parts D e i
    have w := e.trans (Category.comp_id _).symm
    refine ⟨p,⟨w, (congrArg (fun v => p ≫ v) c.symm).trans d.1,
      (at_heq D A c h p w).trans d.2⟩, ?_⟩
    rintro q ⟨v,r,s⟩
    have l : q ≫ D.π = h := v.trans (Category.comp_id _)
    exact u q ⟨l,ext D l ((congrArg (fun t => q ≫ t) c).trans r)
      ((at_heq D A c h q v).symm.trans s)⟩

end Realize

/-- Effective descent of the marked cubic, expressed by one pointed
identification over the total space of each torsor. -/
def Twists {E : Object U.{u}} (L : Weights E) : Prop :=
  ∀ D : Stacks.Pair G U, ∃ (x : Object D.T) (A : Present.Chart E x D.π),
    A.p = D.uMap ∧ Realize.Equivariant L D A

lemma Twists.realize {E : Object U.{u}} {L : Weights E} (t : Twists L)
    {T} (y : Torsor T) : ∃ x, Nonempty (Frames L.change x y) := by
  obtain ⟨x,A,c,e⟩ := t y.data
  have m := (Realize.frames L y.data A c e).restrict y.along
  have d : Stacks.Object.pull y.along (Realize.pairObj y.data) = y := by
    simp [Stacks.Object.pull,Realize.pairObj]
  exact ⟨_,⟨d ▸ m⟩⟩

theorem of_twists (fam : Specs.GeoVolumeTwo.ShortCubic.families.{u})
    (ex : Specs.GeoVolumeTwo.ShortCubic.existence.{u})
    (pres : Specs.GeoVolumeTwo.ShortCubic.presentations.{u})
    (cls : Specs.GeoVolumeTwo.ShortChanges.classification.{u})
    (comp : Specs.GeoVolumeTwo.ShortChanges.composition.{u})
    (realize : ∀ {C : StandardCharts U.left 2} (X : PointedCubic (𝟙 U) C),
      Twists (weights X fam cls comp)) :
    Specs.GeoVolumeTwo.MOD08.presentation.{u} :=
  of_realization fam ex pres cls comp (fun X => (realize X).realize)


namespace Twist
open GmOpenSections.LineDescent (step step_spec step_pre step_comp)
open Present
variable {E : Object U.{u}} (L : Weights E) (D : Stacks.Pair G U.{u})
  {V W : Over base.{u}} (p q r : V ⟶ D.P)

/-- To pass from the equation at p to the one at q, use the unit
taking q to p in the right torsor. -/
lemma carries (e : p ≫ D.π = q ≫ D.π) :
    q ≫ D.uMap = step D q p e.symm • (p ≫ D.uMap) := by
  have h : p ≫ D.uMap = (step D q p e.symm)⁻¹ • (q ≫ D.uMap) :=
    (congrArg (fun z => z ≫ D.uMap) (step_spec D q p e.symm).symm).trans
      (D.equiv q _)
  exact (smul_inv_smul (step D q p e.symm) (q ≫ D.uMap)).symm.trans
    (congrArg (fun t => step D q p e.symm • t) h.symm)

def rescale (e : p ≫ D.π = q ≫ D.π) :
    Arrow (pull (p ≫ D.uMap) E) (pull (q ≫ D.uMap) E) :=
  (L.exists_arrow _ (carries D p q e)).choose

lemma unit_rescale (e : p ≫ D.π = q ≫ D.π) :
    L.unit (rescale L D p q e) = step D q p e.symm :=
  (L.exists_arrow _ (carries D p q e)).choose_spec

/-- The same isomorphism as a descent datum on the pullback to the torsor. -/
def descent (e : p ≫ D.π = q ≫ D.π) :
    Arrow (pull p (pull D.uMap E)) (pull q (pull D.uMap E)) :=
  (pullComp p D.uMap E).symm ▸ (pullComp q D.uMap E).symm ▸ rescale L D p q e

lemma descent_eq (e : p ≫ D.π = q ≫ D.π) :
    HEq (descent L D p q e) (rescale L D p q e) := by
  unfold descent
  simp only
  rfl

lemma natural (e : p ≫ D.π = q ≫ D.π) (k : W ⟶ V) :
    HEq ((descent L D p q e).pre k)
      (descent L D (k ≫ p) (k ≫ q) (by simp [e])) := by
  refine (moduli.res_congr k (pullComp p D.uMap E) (pullComp q D.uMap E)
    (descent_eq L D p q e)).trans ?_
  refine HEq.trans ?_ (descent_eq L D (k ≫ p) (k ≫ q) (by simp [e])).symm
  apply L.pre_heq k (Category.assoc ..) (Category.assoc ..)
  rw [unit_rescale,unit_rescale]
  exact step_pre D k q p e.symm

lemma cocycle (e : p ≫ D.π = q ≫ D.π) (h : q ≫ D.π = r ≫ D.π) :
    (descent L D p q e).trans (descent L D q r h) = descent L D p r (e.trans h) := by
  apply eq_of_heq
  refine (trans_heq (pullComp p D.uMap E) (pullComp q D.uMap E) (pullComp r D.uMap E)
    (descent_eq L D p q e) (descent_eq L D q r h)).trans ?_
  refine HEq.trans ?_ (descent_eq L D p r (e.trans h)).symm
  apply heq_of_eq
  apply L.inj
  rw [L.comp,unit_rescale,unit_rescale,unit_rescale]
  exact (step_comp D r q p h.symm e.symm).symm

lemma invert {x x' y z : Object V} {a : Arrow x y} {b : Arrow x' z} {d : Arrow y z}
    (e : x = x') (h : HEq (a.trans d) b) : HEq (d.trans b.symm) a.symm := by
  subst x'
  rw [← eq_of_heq h]
  change HEq ((d.trans d.symm).trans a.symm) a.symm
  rw [show d.trans d.symm = Arrow.refl _ from Arrow.ext d.left d.left]
  rfl

lemma transition {x : Object D.T} (a : Arrow (pull D.π x) (pull D.uMap E))
    (e : p ≫ D.π = q ≫ D.π)
    (h : HEq ((a.pre p).trans (descent L D p q e)) (a.pre q)) :
    let A : Chart E x D.π := ⟨D.uMap,a.symm⟩
    (A.pre p).ratio (A.pre q) L e = step D q p e.symm := by
  let A : Chart E x D.π := ⟨D.uMap,a.symm⟩
  have i : pull p (pull D.π x) = pull q (pull D.π x) := by
    rw [pullComp,pullComp,e]
  have t : rescale L D p q e = (A.pre p).transition (A.pre q) e := by
    refine Chart.transition_unique (A.pre p) (A.pre q) e (rescale L D p q e) ?_
    refine HEq.trans (trans_heq (pullComp p D.uMap E).symm (pullComp q D.uMap E).symm
      (pullComp q D.π x).symm (descent_eq L D p q e).symm (A.pre_a q)) ?_
    exact (invert i h).trans (A.pre_a p).symm
  change L.unit ((A.pre p).transition (A.pre q) e) = _
  rw [← t,unit_rescale]

end Twist

/-- Descend the universal family, with its origin, along the torsor of
parameters. The overlap isomorphisms have exactly the prescribed weights. -/
theorem twists {E : Object U.{u}} (L : Weights E) : Twists L := by
  intro D
  obtain ⟨x,a,h⟩ := EllipticOpenDescent.effective D.π
    (GmOpenSections.localSections smoothG affineG D) (pull D.uMap E)
    (fun _ p q e => Twist.descent L D p q e)
    (fun _ p q e _ k => Twist.natural L D p q e k)
    (fun _ p q r e l => Twist.cocycle L D p q r e l)
  refine ⟨x,⟨D.uMap,a.symm⟩,rfl,?_⟩
  intro V p g
  exact (Twist.transition L D (D.act p g) p a (D.over p g) (h V _ _ _)).trans
    ((DesTorsors.orbit _ D.principal p (D.act p g) (D.over p g).symm).unique
      (GmOpenSections.LineDescent.step_spec D p (D.act p g) (D.over p g).symm) rfl)

/-- The stack of elliptic curves with origin over ℤ[1/6] is the quotient
of the short Weierstrass parameter scheme by the weight (4,6) action. -/
theorem presentation : Specs.GeoVolumeTwo.MOD08.presentation.{u} :=
  of_twists ShortCubic.families ShortCubic.existence ShortCubic.presentations
    ShortChanges.classification ShortChanges.composition (fun _ => twists _)

end GeoVolumeTwo.MOD08
