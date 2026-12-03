import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Exact.IntervalNerve
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Exact.StabilizationCategory
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.InducedCategory

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

universe u v d w
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace KTheoryFoundations.Specs.MarkedIntervals

open C07
attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

variable {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]

private theorem biprod_pentagon (T U V X : E) :
    biprod.map (biprod.associator T U V).inv (𝟙 X) ≫
      (biprod.associator (T ⊞ U) V X).hom ≫ (biprod.associator T U (V ⊞ X)).hom =
    (biprod.associator T (U ⊞ V) X).hom ≫
      biprod.map (𝟙 T) (biprod.associator U V X).hom := by
  apply biprod.hom_ext
  · simp
  · apply biprod.hom_ext
    · simp
    · apply biprod.hom_ext <;> simp

/-- A biproduct action of the isomorphism groupoid, with the comparisons used in C07. -/
structure Action (E : Type u) [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    (D : Type d) [Category.{w} D] where
  add : E → D → D
  map : ∀ {T U : E} {X Y : D}, (T ≅ U) → (X ⟶ Y) → (add T X ⟶ add U Y)
  map_id : ∀ T X, map (Iso.refl T) (𝟙 X) = 𝟙 (add T X)
  map_comp : ∀ {T U V : E} {X Y Z : D} (e : T ≅ U) (b : U ≅ V)
    (f : X ⟶ Y) (g : Y ⟶ Z), map (e ≪≫ b) (f ≫ g) = map e f ≫ map b g
  unit : ∀ X, add 0 X ≅ X
  assoc : ∀ T U X, add (T ⊞ U) X ≅ add T (add U X)
  unit_natural : ∀ {X Y : D} (f : X ⟶ Y),
    map (Iso.refl 0) f ≫ (unit Y).hom = (unit X).hom ≫ f
  assoc_natural : ∀ {T U T' U' : E} {X Y : D} (e : T ≅ T') (b : U ≅ U') (f : X ⟶ Y),
    map (biprod.mapIso e b) f ≫ (assoc T' U' Y).hom =
      (assoc T U X).hom ≫ map e (map b f)
  right_unit : ∀ T X, (assoc T 0 X).hom ≫ map (Iso.refl T) (unit X).hom =
    map (rightUnit T) (𝟙 X)
  left_unit : ∀ T X, (assoc 0 T X).hom ≫ (unit (add T X)).hom =
    map (leftUnit T) (𝟙 X)
  pentagon : ∀ T U V X,
    map (biprod.associator T U V).symm (𝟙 X) ≫
      (assoc (T ⊞ U) V X).hom ≫ (assoc T U (add V X)).hom =
    (assoc T (U ⊞ V) X).hom ≫ map (Iso.refl T) (assoc U V X).hom

namespace Action

variable {D : Type d} [Category.{w} D] (a : Action E D)

def translate (T : E) : D ⥤ D where
  obj := a.add T
  map := a.map (Iso.refl T)
  map_id := a.map_id T
  map_comp f g := by simpa using a.map_comp (Iso.refl T) (Iso.refl T) f g

/-- Objects are denominators paired with objects in the category being acted on. -/
@[ext] structure Objects (a : Action E D) where
  denominator : E
  interval : D

namespace Stabilized

variable {a} {W X Y Z : Objects a}

structure Rep (a : Action E D) (X Y : Objects a) where
  summand : E
  base : summand ⊞ X.denominator ≅ Y.denominator
  leg : a.add summand X.interval ⟶ Y.interval

abbrev Rep.baseRep (f : Rep a X Y) : Slots.Rep (single X.denominator) (single Y.denominator) :=
  ⟨f.summand, fun _ => f.base⟩

def Related (f g : Rep a X Y) : Prop :=
  ∃ e : f.summand ≅ g.summand,
    biprod.map e.hom (𝟙 X.denominator) ≫ g.base.hom = f.base.hom ∧
    a.map e (𝟙 X.interval) ≫ g.leg = f.leg

private theorem change_comp {T U V : E} (e : T ≅ U) (b : U ≅ V) (I : D) :
    a.map e (𝟙 I) ≫ a.map b (𝟙 I) = a.map (e ≪≫ b) (𝟙 I) := by
  simpa only [Category.id_comp] using (a.map_comp e b (𝟙 I) (𝟙 I)).symm

instance : Setoid (Rep a X Y) where
  r := Related
  iseqv := by
    constructor
    · intro f
      exact ⟨Iso.refl _, by simp, by rw [a.map_id, Category.id_comp]⟩
    · rintro f g ⟨e, hb, hl⟩
      refine ⟨e.symm, ?_, ?_⟩
      · rw [← hb, ← Category.assoc, Slots.map_comp_map]
        simp
      · rw [← hl, ← Category.assoc, change_comp, Iso.symm_self_id, a.map_id,
          Category.id_comp]
    · rintro f g h ⟨e, hb, hl⟩ ⟨b, kb, kl⟩
      refine ⟨e ≪≫ b, ?_, ?_⟩
      · rw [Iso.trans_hom, ← hb, ← kb, ← Category.assoc, Slots.map_comp_map,
          Category.id_comp]
      · rw [← change_comp, Category.assoc, kl, hl]

def idRep (X : Objects a) : Rep a X X :=
  ⟨0, leftUnit _, (a.unit X.interval).hom⟩

def compRep (f : Rep a X Y) (g : Rep a Y Z) : Rep a X Z :=
  ⟨g.summand ⊞ f.summand, (Slots.compRep f.baseRep g.baseRep).leg (),
    (a.assoc g.summand f.summand X.interval).hom ≫
      a.map (Iso.refl g.summand) f.leg ≫ g.leg⟩

lemma comp_related {f f' : Rep a X Y} {g g' : Rep a Y Z}
    (hf : Related f f') (hg : Related g g') : Related (compRep f g) (compRep f' g') := by
  obtain ⟨e, he, hef⟩ := hf
  obtain ⟨b, hb, hbg⟩ := hg
  refine ⟨biprod.mapIso b e, ?_, ?_⟩
  · dsimp [compRep]
    simp only [biprod.mapIso_hom, Iso.refl_hom]
    rw [biprod.associator_natural_assoc, Slots.map_comp_map_assoc, he, ← hb,
      Slots.map_comp_map_assoc]
    simp
  · dsimp [compRep]
    rw [← Category.assoc, a.assoc_natural]
    simp only [Category.assoc]
    have h₁ := a.map_comp b (Iso.refl g'.summand) (a.map e (𝟙 X.interval)) f'.leg
    rw [Iso.trans_refl, hef] at h₁
    have h₂ := a.map_comp (Iso.refl g.summand) b f.leg (𝟙 Y.interval)
    rw [Iso.refl_trans, Category.comp_id] at h₂
    rw [← Category.assoc (a.map b _) (a.map (Iso.refl g'.summand) _) _, ← h₁, h₂,
      Category.assoc, hbg]

lemma id_comp_related (f : Rep a X Y) : Related (compRep (idRep X) f) f := by
  refine ⟨rightUnit f.summand, ?_, ?_⟩
  · dsimp [compRep, idRep, Rep.baseRep, Slots.compRep]
    simp only [biprod.mapIso_hom, Iso.refl_hom, leftUnit_hom]
    have h : (biprod.associator f.summand 0 X.denominator).hom ≫
        biprod.map (𝟙 f.summand) biprod.snd = biprod.map biprod.fst (𝟙 X.denominator) := by
      apply biprod.hom_ext <;> simp
    rw [← Category.assoc, h]
  · dsimp [compRep, idRep]
    rw [← Category.assoc, a.right_unit]

lemma comp_id_related (f : Rep a X Y) : Related (compRep f (idRep Y)) f := by
  refine ⟨leftUnit f.summand, ?_, ?_⟩
  · dsimp [compRep, idRep, Rep.baseRep, Slots.compRep]
    simp only [biprod.mapIso_hom, Iso.refl_hom]
    have h : (biprod.associator 0 f.summand X.denominator).hom ≫ biprod.snd =
        biprod.map biprod.snd (𝟙 X.denominator) := by
      apply biprod.hom_ext <;> simp
    change biprod.map biprod.snd (𝟙 X.denominator) ≫ f.base.hom =
      (biprod.associator 0 f.summand X.denominator).hom ≫
        biprod.map (𝟙 0) f.base.hom ≫ biprod.snd
    rw [biprod.map_snd, ← Category.assoc, h]
  · dsimp [compRep, idRep]
    rw [a.unit_natural, ← Category.assoc, a.left_unit]

lemma assoc_related (f : Rep a W X) (g : Rep a X Y) (h : Rep a Y Z) :
    Related (compRep (compRep f g) h) (compRep f (compRep g h)) := by
  refine ⟨(biprod.associator h.summand g.summand f.summand).symm, ?_, ?_⟩
  · change biprod.map _ (𝟙 W.denominator) ≫
        ((Slots.compRep f.baseRep (Slots.compRep g.baseRep h.baseRep)).leg ()).hom =
        ((Slots.compRep (Slots.compRep f.baseRep g.baseRep) h.baseRep).leg ()).hom
    simp only [Slots.compRep, biprod.mapIso_hom, Iso.trans_hom, Iso.refl_hom]
    have map_id_comp {P Q R : E} (H : E) (i : P ⟶ Q) (j : Q ⟶ R) :
        biprod.map (𝟙 H) (i ≫ j) = biprod.map (𝟙 H) i ≫ biprod.map (𝟙 H) j := by
      rw [Slots.map_comp_map, Category.id_comp]
    simp only [map_id_comp, Category.assoc]
    have nat := biprod.associator_natural_assoc (𝟙 h.summand) (𝟙 g.summand)
      f.base.hom (biprod.map (𝟙 h.summand) g.base.hom ≫ h.base.hom)
    rw [Slots.map_id_id] at nat
    rw [nat]
    simpa only [Iso.symm_hom, Category.assoc] using congrArg
      (· ≫ biprod.map (𝟙 h.summand) (biprod.map (𝟙 g.summand) f.base.hom) ≫
        biprod.map (𝟙 h.summand) g.base.hom ≫ h.base.hom)
      (biprod_pentagon h.summand g.summand f.summand W.denominator)
  · dsimp [compRep]
    have nat := a.assoc_natural (Iso.refl h.summand) (Iso.refl g.summand) f.leg
    rw [show biprod.mapIso (Iso.refl h.summand) (Iso.refl g.summand) = Iso.refl _ by
      apply Iso.ext; simp] at nat
    rw [reassoc_of% nat, reassoc_of% (a.pentagon h.summand g.summand f.summand W.interval)]
    have map_id_comp {P Q R : D} (H : E) (i : P ⟶ Q) (j : Q ⟶ R) :
        a.map (Iso.refl H) (i ≫ j) = a.map (Iso.refl H) i ≫ a.map (Iso.refl H) j := by
      simpa using a.map_comp (Iso.refl H) (Iso.refl H) i j
    simp only [map_id_comp, Category.assoc]

instance : Category (Objects a) where
  Hom X Y := Quotient (inferInstance : Setoid (Rep a X Y))
  id X := ⟦idRep X⟧
  comp := Quotient.map₂ compRep fun _ _ h _ _ k => comp_related h k
  id_comp f := Quotient.inductionOn f fun r => Quotient.sound (id_comp_related r)
  comp_id f := Quotient.inductionOn f fun r => Quotient.sound (comp_id_related r)
  assoc f g h := Quotient.inductionOn₃ f g h fun r s t => Quotient.sound (assoc_related r s t)

abbrev represented (f : Rep a X Y) : X ⟶ Y := ⟦f⟧

lemma represented_eq_iff (f g : Rep a X Y) :
    represented f = represented g ↔ Related f g := Quotient.eq

@[simp] lemma represented_comp (f : Rep a X Y) (g : Rep a Y Z) :
    represented f ≫ represented g = represented (compRep f g) := rfl

@[simp] lemma represented_id (X : Objects a) : represented (idRep X) = 𝟙 X := rfl

def denominatorFunctor (a : Action E D) : Objects a ⥤ Addition E where
  obj X := single X.denominator
  map := Quotient.map Rep.baseRep (by rintro _ _ ⟨e, he, _⟩; exact ⟨e, fun _ => he⟩)
  map_id X := by
    change Slots.arrow (idRep X).baseRep = _
    apply Slots.arrow_eq_iff.mpr
    exact ⟨Iso.refl _, by simp [idRep, Rep.baseRep, Slots.isoRep]⟩
  map_comp f g := Quotient.inductionOn₂ f g fun _ _ => rfl

end Stabilized
end Action

open IntervalNerveSpec

variable (A : ExactStructureData E)

abbrev Bare := AdmissibleInterval A
abbrev Admissible {X Y : E} (i : X ⟶ Y) := ExactStructureData.IsFirstLeg A.IsConflation i

private theorem transport_conflation {S : ShortComplex E} (hi : Admissible A S.f)
    (h : IsColimit (CokernelCofork.ofπ S.g S.zero)) : A.IsConflation S := by
  obtain ⟨Z, p, w, hp⟩ := hi
  let e := CokernelCofork.mapIsoOfIsColimit (A.isCokernel hp).some h (Iso.refl (Arrow.mk S.f))
  refine A.conflation_of_iso (S := ShortComplex.mk S.f p w)
    (ShortComplex.isoMk (Iso.refl _) (Iso.refl _) e (by simp) ?_) hp
  rw [Iso.refl_hom, Category.id_comp]
  change S.g = p ≫ e.hom
  unfold e
  rw [CokernelCofork.mapIsoOfIsColimit_hom]
  change S.g = (CokernelCofork.ofπ p w).π ≫ _
  rw [CokernelCofork.π_mapOfIsColimit]
  change S.g = 𝟙 _ ≫ S.g
  simp

private theorem admissible_postcompose_iso {X Y Z : E} {i : X ⟶ Y}
    (hi : Admissible A i) (b : Y ≅ Z) : Admissible A (i ≫ b.hom) := by
  obtain ⟨C, p, w, h⟩ := hi
  have zero : (i ≫ b.hom) ≫ (b.inv ≫ p) = 0 := by simpa using w
  exact ⟨C, b.inv ≫ p, zero, A.conflation_of_iso (S := ShortComplex.mk i p w)
    (ShortComplex.isoMk (Iso.refl _) b (Iso.refl C) (by simp) (by simp)) h⟩

private theorem admissible_of_iso {X Y : E} (e : X ≅ Y) : Admissible A e.hom := by
  simpa only [Category.id_comp] using admissible_postcompose_iso A (A.admissibleMono_id X) e

private theorem biprod_inr_pushout {X Y : E} (T : E) (i : X ⟶ Y) :
    IsPushout i (biprod.inr : X ⟶ T ⊞ X) (biprod.inr : Y ⟶ T ⊞ Y)
      (biprod.map (𝟙 T) i) := by
  refine ⟨⟨by simp⟩, ⟨PushoutCocone.IsColimit.mk _
    (fun s => biprod.desc (biprod.inl ≫ s.inr) s.inl) ?_ ?_ ?_⟩⟩
  · intro s
    simp
  · intro s
    apply biprod.hom_ext'
    · simp
    · simpa using s.condition
  · intro s m hm hn
    apply biprod.hom_ext'
    · simpa using congrArg ((biprod.inl : T ⟶ T ⊞ X) ≫ ·) hn
    · simpa using hm

private theorem admissible_sum {X Y : E} (T : E) {i : X ⟶ Y} (hi : Admissible A i) :
    Admissible A (biprod.map (𝟙 T) i) := by
  obtain ⟨_, _, _, sq, hj⟩ := A.admissibleMono_pushout hi (biprod.inr : X ⟶ T ⊞ X)
  rw [← sq.inr_isoIsPushout_hom _ _ (biprod_inr_pushout T i)]
  exact admissible_postcompose_iso A hj _

private theorem admissible_map {T U X Y : E} (e : T ≅ U) {i : X ⟶ Y}
    (hi : Admissible A i) : Admissible A (biprod.map e.hom i) := by
  have h : biprod.map e.hom i = biprod.map e.hom (𝟙 X) ≫ biprod.map (𝟙 U) i := by
    simp
  rw [h]
  exact A.admissibleMono_comp (admissible_of_iso A (biprod.mapIso e (Iso.refl X)))
    (admissible_sum A U hi)

def bareAdd (T : E) (I : Bare A) : Bare A :=
  ⟨⟨T ⊞ I.left.obj⟩, ⟨T ⊞ I.right.obj⟩,
    ⟨biprod.map (𝟙 T) I.arrow.hom, admissible_sum A T I.arrow.property⟩⟩

abbrev leftLeg {I J : Bare A} (f : I ⟶ J) : J.left.obj ⟶ I.left.obj :=
  (Interval.Nesting.leftLeg f).hom

abbrev rightLeg {I J : Bare A} (f : I ⟶ J) : I.right.obj ⟶ J.right.obj :=
  (Interval.Nesting.rightLeg f).hom

lemma bare_hom_ext {I J : Bare A} {f g : I ⟶ J} (hl : leftLeg A f = leftLeg A g)
    (hr : rightLeg A f = rightLeg A g) : f = g :=
  Interval.Nesting.ext (WideSubcategory.hom_ext _ hl) (WideSubcategory.hom_ext _ hr)

lemma bare_factors {I J : Bare A} (f : I ⟶ J) :
    leftLeg A f ≫ I.arrow.hom ≫ rightLeg A f = J.arrow.hom :=
  congrArg InducedWideCategory.Hom.hom (Interval.Nesting.factors f)

@[simp] lemma bare_id_left (I : Bare A) : leftLeg A (𝟙 I) = 𝟙 _ := rfl
@[simp] lemma bare_id_right (I : Bare A) : rightLeg A (𝟙 I) = 𝟙 _ := rfl
@[simp] lemma bare_comp_left {I J K : Bare A} (f : I ⟶ J) (g : J ⟶ K) :
    leftLeg A (f ≫ g) = leftLeg A g ≫ leftLeg A f := rfl
@[simp] lemma bare_comp_right {I J K : Bare A} (f : I ⟶ J) (g : J ⟶ K) :
    rightLeg A (f ≫ g) = rightLeg A f ≫ rightLeg A g := rfl

def bareMap {T U : E} {I J : Bare A} (e : T ≅ U) (f : I ⟶ J) :
    bareAdd A T I ⟶ bareAdd A U J where
  leftLeg := ⟨biprod.map e.inv (leftLeg A f), admissible_map A e.symm f.leftLeg.property⟩
  rightLeg := ⟨biprod.map e.hom (rightLeg A f), admissible_map A e f.rightLeg.property⟩
  factors := by
    apply WideSubcategory.hom_ext
    change biprod.map e.inv (leftLeg A f) ≫ biprod.map (𝟙 T) I.arrow.hom ≫
      biprod.map e.hom (rightLeg A f) = biprod.map (𝟙 U) J.arrow.hom
    rw [Slots.map_comp_map, Slots.map_comp_map, Category.id_comp, e.inv_hom_id, bare_factors]

@[simp] lemma bare_map_left {T U : E} {I J : Bare A} (e : T ≅ U) (f : I ⟶ J) :
    leftLeg A (bareMap A e f) = biprod.map e.inv (leftLeg A f) := rfl
@[simp] lemma bare_map_right {T U : E} {I J : Bare A} (e : T ≅ U) (f : I ⟶ J) :
    rightLeg A (bareMap A e f) = biprod.map e.hom (rightLeg A f) := rfl

/-- Isomorphisms of intervals use the inverse map on the left end. -/
def bareIso {I J : Bare A} (e : I.left.obj ≅ J.left.obj) (b : I.right.obj ≅ J.right.obj)
    (comm : e.hom ≫ J.arrow.hom = I.arrow.hom ≫ b.hom) : I ≅ J where
  hom := ⟨⟨e.inv, admissible_of_iso A e.symm⟩, ⟨b.hom, admissible_of_iso A b⟩,
    WideSubcategory.hom_ext _ (by
      change e.inv ≫ I.arrow.hom ≫ b.hom = J.arrow.hom
      rw [← comm, e.inv_hom_id_assoc])⟩
  inv := ⟨⟨e.hom, admissible_of_iso A e⟩, ⟨b.inv, admissible_of_iso A b.symm⟩,
    WideSubcategory.hom_ext _ (by
      change e.hom ≫ J.arrow.hom ≫ b.inv = I.arrow.hom
      rw [reassoc_of% comm, b.hom_inv_id, Category.comp_id])⟩
  hom_inv_id := bare_hom_ext A (by simp [leftLeg]) (by simp [rightLeg])
  inv_hom_id := bare_hom_ext A (by simp [leftLeg]) (by simp [rightLeg])

@[simp] lemma bare_iso_left {I J : Bare A} (e b h) :
    leftLeg A (bareIso A (I := I) (J := J) e b h).hom = e.inv := rfl
@[simp] lemma bare_iso_right {I J : Bare A} (e b h) :
    rightLeg A (bareIso A (I := I) (J := J) e b h).hom = b.hom := rfl

def bareUnit (I : Bare A) : bareAdd A 0 I ≅ I :=
  bareIso A (leftUnit _) (leftUnit _) (by simp [bareAdd])

def bareAssoc (T U : E) (I : Bare A) : bareAdd A (T ⊞ U) I ≅ bareAdd A T (bareAdd A U I) :=
  bareIso A (biprod.associator _ _ _) (biprod.associator _ _ _) (by
    dsimp [bareAdd]
    simpa using (biprod.associator_natural (𝟙 T) (𝟙 U) I.arrow.hom).symm)

private theorem assoc_inv_natural {T U T' U' X X' : E}
    (e : T' ⟶ T) (b : U' ⟶ U) (f : X' ⟶ X) :
    (biprod.associator T' U' X').inv ≫ biprod.map (biprod.map e b) f =
      biprod.map e (biprod.map b f) ≫ (biprod.associator T U X).inv := by
  rw [← cancel_mono (biprod.associator T U X).hom, Category.assoc, Category.assoc,
    biprod.associator_natural, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

private theorem biprod_pentagon_inv (T U V X : E) :
    (biprod.associator T U (V ⊞ X)).inv ≫ (biprod.associator (T ⊞ U) V X).inv ≫
      biprod.map (biprod.associator T U V).hom (𝟙 X) =
    biprod.map (𝟙 T) (biprod.associator U V X).inv ≫
      (biprod.associator T (U ⊞ V) X).inv := by
  have h := congrArg Iso.inv (Iso.ext (biprod_pentagon T U V X) :
    biprod.mapIso (biprod.associator T U V).symm (Iso.refl X) ≪≫
      biprod.associator (T ⊞ U) V X ≪≫ biprod.associator T U (V ⊞ X) =
    biprod.associator T (U ⊞ V) X ≪≫
      biprod.mapIso (Iso.refl T) (biprod.associator U V X))
  simpa only [Iso.trans_inv, biprod.mapIso_inv, Iso.symm_inv, Iso.refl_inv, Category.assoc]
    using h

private theorem biprod_right_unit (T X : E) :
    (biprod.associator T 0 X).hom ≫ biprod.map (𝟙 T) biprod.snd =
      biprod.map biprod.fst (𝟙 X) := by
  apply biprod.hom_ext <;> simp

private theorem biprod_left_unit (T X : E) :
    (biprod.associator 0 T X).hom ≫ biprod.snd = biprod.map biprod.snd (𝟙 X) := by
  apply biprod.hom_ext <;> simp

private theorem biprod_right_unit_inv (T X : E) :
    biprod.map (𝟙 T) biprod.inr ≫ (biprod.associator T 0 X).inv =
      biprod.map biprod.inl (𝟙 X) := by
  have h := congrArg Iso.inv (Iso.ext (biprod_right_unit T X) :
    biprod.associator T 0 X ≪≫ biprod.mapIso (Iso.refl T) (leftUnit X) =
      biprod.mapIso (rightUnit T) (Iso.refl X))
  exact h

private theorem biprod_left_unit_inv (T X : E) :
    biprod.inr ≫ (biprod.associator 0 T X).inv = biprod.map biprod.inr (𝟙 X) := by
  have h := congrArg Iso.inv (Iso.ext (biprod_left_unit T X) :
    biprod.associator 0 T X ≪≫ leftUnit (T ⊞ X) =
      biprod.mapIso (leftUnit T) (Iso.refl X))
  exact h

def bareAction : Action E (Bare A) where
  add := bareAdd A
  map := bareMap A
  map_id T X := bare_hom_ext A (by simp [bareAdd]) (by simp [bareAdd])
  map_comp e b f g := bare_hom_ext A (by simp) (by simp)
  unit := bareUnit A
  assoc := bareAssoc A
  unit_natural f := bare_hom_ext A (by simp [bareUnit]) (by simp [bareUnit])
  assoc_natural e b f := bare_hom_ext A
    (by simp only [bare_comp_left, bare_map_left, bareAssoc, bare_iso_left, biprod.mapIso_inv,
      assoc_inv_natural, bareAdd])
    (by simp only [bare_comp_right, bare_map_right, bareAssoc, bare_iso_right,
      biprod.mapIso_hom, biprod.associator_natural, bareAdd])
  right_unit T X := bare_hom_ext A
    (by simpa only [bare_comp_left, bare_map_left, bareAssoc, bareUnit, bare_iso_left,
          bare_id_left, bareAdd, Iso.refl_inv, leftUnit_inv, rightUnit_inv] using
        biprod_right_unit_inv T X.left.obj)
    (by simpa only [bare_comp_right, bare_map_right, bareAssoc, bareUnit, bare_iso_right,
          bare_id_right, bareAdd, Iso.refl_hom, leftUnit_hom, rightUnit_hom] using
        biprod_right_unit T X.right.obj)
  left_unit T X := bare_hom_ext A
    (by simpa only [bare_comp_left, bare_map_left, bareAssoc, bareUnit, bare_iso_left,
          bare_id_left, bareAdd, leftUnit_inv] using biprod_left_unit_inv T X.left.obj)
    (by simpa only [bare_comp_right, bare_map_right, bareAssoc, bareUnit, bare_iso_right,
          bare_id_right, bareAdd, leftUnit_hom] using biprod_left_unit T X.right.obj)
  pentagon T U V X := bare_hom_ext A
    (by simpa only [bare_comp_left, bare_map_left, bareAssoc, bare_iso_left, Iso.symm_inv,
      bare_id_left, Iso.refl_inv, Category.assoc, bareAdd] using biprod_pentagon_inv T U V X.left.obj)
    (by simpa only [bare_comp_right, bare_map_right, bareAssoc, bare_iso_right, Iso.symm_hom,
      bare_id_right, Iso.refl_hom, bareAdd] using biprod_pentagon T U V X.right.obj)

/-- A conflation with its actual quotient object and quotient arrow. -/
structure MarkedData where
  complex : ShortComplex E
  conflation : A.IsConflation complex

def MarkedData.bare (I : MarkedData A) : Bare A :=
  ⟨⟨I.complex.X₁⟩, ⟨I.complex.X₂⟩,
    ⟨I.complex.f, I.complex.X₃, I.complex.g, I.complex.zero, I.conflation⟩⟩

abbrev Marked := InducedCategory (Bare A) (MarkedData.bare A)

/-- Forgetting the chosen quotient preserves the nesting, including both its legs. -/
abbrev forget : Marked A ⥤ Bare A := inducedFunctor (MarkedData.bare A)

private def addComplex (T : E) (S : ShortComplex E) : ShortComplex E :=
  ShortComplex.mk (biprod.map (𝟙 T) S.f) (biprod.snd ≫ S.g) (by
    rw [biprod.map_snd_assoc, S.zero, comp_zero])

private def addCokernel (T : E) {S : ShortComplex E}
    (h : IsColimit (CokernelCofork.ofπ S.g S.zero)) :
    IsColimit (CokernelCofork.ofπ (addComplex T S).g (addComplex T S).zero) := by
  let k (s : CokernelCofork (addComplex T S).f) : CokernelCofork S.f :=
    CokernelCofork.ofπ (biprod.inr ≫ s.π) (by
      rw [← biprod.inr_map_assoc (𝟙 T) S.f]
      change biprod.inr ≫ (addComplex T S).f ≫ s.π = 0
      rw [CokernelCofork.condition, comp_zero])
  refine Cofork.IsColimit.mk _ (fun s => h.desc (k s)) ?_ ?_
  · intro s
    have hc : S.g ≫ h.desc (k s) = biprod.inr ≫ s.π :=
      h.fac (k s) WalkingParallelPair.one
    have hz : (biprod.inl : T ⟶ T ⊞ S.X₂) ≫ s.π = 0 := by
      rw [← Category.id_comp (biprod.inl : T ⟶ T ⊞ S.X₂),
        ← biprod.inl_map (𝟙 T) S.f, Category.assoc]
      change biprod.inl ≫ (addComplex T S).f ≫ s.π = 0
      rw [CokernelCofork.condition, comp_zero]
    change (biprod.snd ≫ S.g) ≫ h.desc (k s) = s.π
    apply biprod.hom_ext' <;> simp [hc, hz]
  · intro s m hm
    apply Cofork.IsColimit.hom_ext h
    change S.g ≫ m = S.g ≫ h.desc (k s)
    rw [show S.g ≫ h.desc (k s) = biprod.inr ≫ s.π from
      h.fac (k s) WalkingParallelPair.one]
    have hm' := congrArg ((biprod.inr : S.X₂ ⟶ T ⊞ S.X₂) ≫ ·) hm
    simpa [addComplex] using hm'

def markedAdd (T : E) (I : Marked A) : Marked A :=
  ⟨addComplex T I.complex, transport_conflation A
    (admissible_sum A T I.bare.arrow.property) (addCokernel T (A.isCokernel I.conflation).some)⟩

@[simp] lemma markedAdd_bare (T : E) (I : Marked A) :
    (forget A).obj (markedAdd A T I) = bareAdd A T ((forget A).obj I) := rfl

def markedAction : Action E (Marked A) where
  add := markedAdd A
  map e f := InducedCategory.homMk (bareMap A e f.hom)
  unit I := InducedCategory.isoMk (bareUnit A I.bare)
  assoc T U I := InducedCategory.isoMk (bareAssoc A T U I.bare)
  map_id T I := InducedCategory.hom_ext ((bareAction A).map_id T I.bare)
  map_comp e b f g := InducedCategory.hom_ext ((bareAction A).map_comp e b f.hom g.hom)
  unit_natural f := InducedCategory.hom_ext ((bareAction A).unit_natural f.hom)
  assoc_natural e b f := InducedCategory.hom_ext ((bareAction A).assoc_natural e b f.hom)
  right_unit T I := InducedCategory.hom_ext ((bareAction A).right_unit T I.bare)
  left_unit T I := InducedCategory.hom_ext ((bareAction A).left_unit T I.bare)
  pentagon T U V I := InducedCategory.hom_ext ((bareAction A).pentagon T U V I.bare)

abbrev StabilizedBare := (bareAction A).Objects
abbrev StabilizedMarked := (markedAction A).Objects

open Action.Stabilized

def forgetRep {X Y : StabilizedMarked A} (f : Rep (markedAction A) X Y) :
    Rep (bareAction A) ⟨X.denominator, X.interval.bare⟩ ⟨Y.denominator, Y.interval.bare⟩ :=
  ⟨f.summand, f.base, f.leg.hom⟩

theorem forgetRep_related_iff {X Y : StabilizedMarked A} (f g : Rep (markedAction A) X Y) :
    Related (forgetRep A f) (forgetRep A g) ↔ Related f g := by
  constructor
  · rintro ⟨e, h, h'⟩
    exact ⟨e, h, InducedCategory.hom_ext h'⟩
  · rintro ⟨e, h, h'⟩
    exact ⟨e, h, congrArg InducedCategory.Hom.hom h'⟩

def stabilizedForget : StabilizedMarked A ⥤ StabilizedBare A where
  obj X := ⟨X.denominator, X.interval.bare⟩
  map := Quotient.map (forgetRep A) (fun f g => (forgetRep_related_iff A f g).2)
  map_id _ := rfl
  map_comp f g := Quotient.inductionOn₂ f g fun _ _ => rfl

/-- An extension with the prescribed actual quotient object `C`. -/
structure Fixed (C : E) where
  kernel : E
  middle : E
  inclusion : kernel ⟶ middle
  projection : middle ⟶ C
  zero : inclusion ≫ projection = 0
  conflation : A.IsConflation (ShortComplex.mk inclusion projection zero)

namespace Fixed

variable {A} {C : E}

/-- Both component isomorphisms point forward, with the identity on the quotient. -/
@[ext] structure Hom (I J : Fixed A C) where
  left : I.kernel ≅ J.kernel
  right : I.middle ≅ J.middle
  comm : left.hom ≫ J.inclusion = I.inclusion ≫ right.hom
  over : right.hom ≫ J.projection = I.projection

private def identity (I : Fixed A C) : Hom I I :=
  ⟨Iso.refl _, Iso.refl _, by simp, by simp⟩

private def compose {I J K : Fixed A C} (f : Hom I J) (g : Hom J K) : Hom I K :=
  ⟨f.left ≪≫ g.left, f.right ≪≫ g.right, by
    simp only [Iso.trans_hom, Category.assoc, g.comm, reassoc_of% f.comm],
    by simp only [Iso.trans_hom, Category.assoc, g.over, f.over]⟩

private def inverse {I J : Fixed A C} (f : Hom I J) : Hom J I :=
  ⟨f.left.symm, f.right.symm, by
    apply (cancel_mono f.right.hom).mp
    simp only [Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      ← f.comm, Iso.inv_hom_id_assoc],
    by rw [Iso.symm_hom, ← f.over, Iso.inv_hom_id_assoc]⟩

instance : Groupoid (Fixed A C) where
  Hom := Hom
  id := identity
  comp := compose
  inv := inverse
  id_comp f := Hom.ext (by simp [identity, compose]) (by simp [identity, compose])
  comp_id f := Hom.ext (by simp [identity, compose]) (by simp [identity, compose])
  assoc f g h := Hom.ext (by simp [compose]) (by simp [compose])
  inv_comp f := Hom.ext (by simp [inverse, identity, compose]) (by simp [inverse, identity, compose])
  comp_inv f := Hom.ext (by simp [inverse, identity, compose]) (by simp [inverse, identity, compose])

def marked (I : Fixed A C) : Marked A :=
  ⟨ShortComplex.mk I.inclusion I.projection I.zero, I.conflation⟩

/-- The inclusion of fixed-quotient isomorphisms into the category of marked intervals. -/
def toMarked (A : ExactStructureData E) (C : E) : Fixed A C ⥤ Marked A where
  obj := marked
  map f := InducedCategory.homMk (bareIso A (Hom.left f) (Hom.right f) (Hom.comm f)).hom
  map_id _ := InducedCategory.hom_ext (bare_hom_ext A rfl rfl)
  map_comp _ _ := InducedCategory.hom_ext (bare_hom_ext A rfl rfl)

instance toMarked_faithful : (toMarked A C).Faithful where
  map_injective {I J} f g h := by
    apply Hom.ext
    · have hs : (Hom.left f).symm = (Hom.left g).symm := Iso.ext
        (congrArg (fun k => leftLeg A (InducedCategory.Hom.hom k)) h)
      exact congrArg Iso.symm hs
    · apply Iso.ext
      exact congrArg (fun k => rightLeg A (InducedCategory.Hom.hom k)) h

def add (T : E) (I : Fixed A C) : Fixed A C where
  kernel := T ⊞ I.kernel
  middle := T ⊞ I.middle
  inclusion := biprod.map (𝟙 T) I.inclusion
  projection := biprod.snd ≫ I.projection
  zero := (addComplex T I.marked.complex).zero
  conflation := (markedAdd A T I.marked).conflation

def addMap {T U : E} {I J : Fixed A C} (e : T ≅ U) (f : I ⟶ J) : add T I ⟶ add U J :=
  (⟨biprod.mapIso e (Hom.left f), biprod.mapIso e (Hom.right f), by
    change biprod.map e.hom (Hom.left f).hom ≫ biprod.map (𝟙 U) J.inclusion =
      biprod.map (𝟙 T) I.inclusion ≫ biprod.map e.hom (Hom.right f).hom
    simp [Hom.comm f],
    by
      change biprod.map e.hom (Hom.right f).hom ≫ biprod.snd ≫ J.projection =
        biprod.snd ≫ I.projection
      rw [biprod.map_snd_assoc, Hom.over f]⟩ : Hom (add T I) (add U J))

private def unitHom (I : Fixed A C) : add 0 I ⟶ I :=
  (⟨leftUnit _, leftUnit _, by
    change biprod.snd ≫ I.inclusion = biprod.map (𝟙 0) I.inclusion ≫ biprod.snd
    rw [biprod.map_snd], rfl⟩ : Hom (add 0 I) I)

private def assocHom (T U : E) (I : Fixed A C) : add (T ⊞ U) I ⟶ add T (add U I) :=
  (⟨biprod.associator _ _ _, biprod.associator _ _ _, by
    change (biprod.associator T U I.kernel).hom ≫ biprod.map (𝟙 T) (biprod.map (𝟙 U) I.inclusion) =
      biprod.map (𝟙 (T ⊞ U)) I.inclusion ≫ (biprod.associator T U I.middle).hom
    simpa using (biprod.associator_natural (𝟙 T) (𝟙 U) I.inclusion).symm,
    by change (biprod.associator T U I.middle).hom ≫ biprod.snd ≫ biprod.snd ≫ I.projection =
          biprod.snd ≫ I.projection
       simp⟩ : Hom (add (T ⊞ U) I) (add T (add U I)))

@[simp] lemma toMarked_obj_add (T : E) (I : Fixed A C) :
    (toMarked A C).obj (add T I) = markedAdd A T ((toMarked A C).obj I) := rfl

private theorem toMarked_map_add {T U : E} {I J : Fixed A C} (e : T ≅ U) (f : I ⟶ J) :
    (toMarked A C).map (addMap e f) =
      (markedAction A).map e ((toMarked A C).map f) :=
  InducedCategory.hom_ext (bare_hom_ext A rfl rfl)

def action (A : ExactStructureData E) (C : E) : Action E (Fixed A C) where
  add := add
  map := addMap
  unit I := asIso (unitHom I)
  assoc T U I := asIso (assocHom T U I)
  map_id T I := (toMarked A C).map_injective (by
    calc
      _ = (markedAction A).map (Iso.refl T) ((toMarked A C).map (𝟙 I)) :=
        toMarked_map_add _ _
      _ = 𝟙 ((markedAction A).add T I.marked) := (markedAction A).map_id T I.marked
      _ = _ := rfl)
  map_comp e b f g := (toMarked A C).map_injective (by
    simp only [toMarked_map_add, Functor.map_comp, (markedAction A).map_comp])
  unit_natural f := (toMarked A C).map_injective (by
    simp only [Functor.map_comp, toMarked_map_add]
    exact (markedAction A).unit_natural ((toMarked A C).map f))
  assoc_natural e b f := (toMarked A C).map_injective (by
    simp only [Functor.map_comp, toMarked_map_add]
    exact (markedAction A).assoc_natural e b ((toMarked A C).map f))
  right_unit T I := (toMarked A C).map_injective (by
    simp only [Functor.map_comp, toMarked_map_add]
    exact (markedAction A).right_unit T I.marked)
  left_unit T I := (toMarked A C).map_injective (by
    simp only [Functor.map_comp, toMarked_map_add]
    exact (markedAction A).left_unit T I.marked)
  pentagon T U V I := (toMarked A C).map_injective (by
    simp only [Functor.map_comp, toMarked_map_add]
    exact (markedAction A).pentagon T U V I.marked)

end Fixed

abbrev StabilizedFixed (C : E) := (Fixed.action A C).Objects

def fixedRepToMarked {C : E} {X Y : StabilizedFixed A C}
    (f : Rep (Fixed.action A C) X Y) :
    Rep (markedAction A) ⟨X.denominator, X.interval.marked⟩ ⟨Y.denominator, Y.interval.marked⟩ :=
  ⟨f.summand, f.base, (Fixed.toMarked A C).map f.leg⟩

theorem fixedRep_related_iff {C : E} {X Y : StabilizedFixed A C}
    (f g : Rep (Fixed.action A C) X Y) :
    Related (fixedRepToMarked A f) (fixedRepToMarked A g) ↔ Related f g := by
  have compat (e : f.summand ≅ g.summand) :
      (Fixed.toMarked A C).map ((Fixed.action A C).map e (𝟙 X.interval) ≫ g.leg) =
        (markedAction A).map e (𝟙 X.interval.marked) ≫ (Fixed.toMarked A C).map g.leg := by
    change (Fixed.toMarked A C).map (Fixed.addMap e (𝟙 X.interval) ≫ g.leg) = _
    simp only [Functor.map_comp, Fixed.toMarked_map_add]
    rfl
  constructor
  · rintro ⟨e, h, h'⟩
    exact ⟨e, h, (Fixed.toMarked A C).map_injective ((compat e).trans h')⟩
  · rintro ⟨e, h, h'⟩
    exact ⟨e, h, (compat e).symm.trans (congrArg (Fixed.toMarked A C).map h')⟩

def stabilizedFixedForget (C : E) : StabilizedFixed A C ⥤ StabilizedMarked A where
  obj X := ⟨X.denominator, X.interval.marked⟩
  map := Quotient.map (fixedRepToMarked A) (fun f g => (fixedRep_related_iff A f g).2)
  map_id _ := rfl
  map_comp f g := Quotient.inductionOn₂ f g fun _ _ => rfl

section Contract

set_option linter.checkUnivs false

def MarkedType :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E],
    ExactStructureData E → Type (max u v)

def FixedType :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E],
    ExactStructureData E → E → Type (max u v)

abbrev fixedValue : FixedType := @Fixed

def ForgetType :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    (A : ExactStructureData E), Marked A ⥤ AdmissibleInterval A

def BareActionType :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    (A : ExactStructureData E), Action E (AdmissibleInterval A)

def MarkedActionType :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    (A : ExactStructureData E), Action E (Marked A)

def FixedActionType :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    (A : ExactStructureData E) (C : E), Action E (Fixed A C)

def ToMarkedType :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    (A : ExactStructureData E) (C : E), Fixed A C ⥤ Marked A

def StabilizedForgetType :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    (A : ExactStructureData E), StabilizedMarked A ⥤ StabilizedBare A

def StabilizedFixedForgetType :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    (A : ExactStructureData E) (C : E), StabilizedFixed A C ⥤ StabilizedMarked A

def HasMarks : Prop :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    (A : ExactStructureData E) (I : AdmissibleInterval A), ∃ J : Marked A, (forget A).obj J = I

def ForgetIsEquivalence : Prop :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    (A : ExactStructureData E), (forget A).IsEquivalence

def StabilizedForgetIsEquivalence : Prop :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    (A : ExactStructureData E), (stabilizedForget A).IsEquivalence

end Contract

end KTheoryFoundations.Specs.MarkedIntervals
