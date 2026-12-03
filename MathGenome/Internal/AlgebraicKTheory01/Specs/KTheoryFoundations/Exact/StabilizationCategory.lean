import Mathlib.CategoryTheory.Core
import Mathlib.CategoryTheory.FiberedCategory.Cocartesian
import Mathlib.CategoryTheory.FiberedCategory.Fiber
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# Stabilization and addition categories

The canonical objects are families of one or two slots. Morphisms are quotients of
common-summand representatives. This file fixes the representatives, their operations,
and the functors used in the specification of the cocartesian and monoidal laws.
-/

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

universe u v w w'
noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace KTheoryFoundations.Specs.C07
attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

variable {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
variable {ι : Type w} {κ : Type w'}

def leftUnit (X : E) : (0 : E) ⊞ X ≅ X := (isoZeroBiprod (isZero_zero E)).symm

def rightUnit (X : E) : X ⊞ (0 : E) ≅ X := (isoBiprodZero (isZero_zero E)).symm

@[simp] lemma leftUnit_hom (X : E) : (leftUnit X).hom = biprod.snd := rfl
@[simp] lemma leftUnit_inv (X : E) : (leftUnit X).inv = biprod.inr := rfl
@[simp] lemma rightUnit_hom (X : E) : (rightUnit X).hom = biprod.fst := rfl
@[simp] lemma rightUnit_inv (X : E) : (rightUnit X).inv = biprod.inl := rfl

lemma comp_lift {A B C D : E} (f : A ⟶ B) (g : B ⟶ C) (h : B ⟶ D) :
    f ≫ biprod.lift g h = biprod.lift (f ≫ g) (f ≫ h) := by
  apply biprod.hom_ext <;> simp [Category.assoc]

@[simp] lemma lift_zero_zero (A B C : E) :
    biprod.lift (0 : A ⟶ B) (0 : A ⟶ C) = 0 := by
  apply biprod.hom_ext <;> simp

@[simp] lemma lift_id_zero (A B : E) :
    biprod.lift (𝟙 A) (0 : A ⟶ B) = biprod.inl := by
  apply biprod.hom_ext <;> simp

@[simp] lemma lift_zero_id (A B : E) :
    biprod.lift (0 : B ⟶ A) (𝟙 B) = biprod.inr := by
  apply biprod.hom_ext <;> simp

lemma assoc_as_desc (A B C : E) :
    (biprod.associator A B C).hom =
      biprod.desc (biprod.desc biprod.inl (biprod.inl ≫ biprod.inr))
        (biprod.inr ≫ biprod.inr) := by
  apply biprod.hom_ext'
  · apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
      simp [Category.assoc, comp_lift]
  · apply biprod.hom_ext <;> simp [Category.assoc, comp_lift]

lemma assoc_inv_as_desc (A B C : E) :
    (biprod.associator A B C).inv =
      biprod.desc (biprod.inl ≫ biprod.inl)
        (biprod.desc (biprod.inr ≫ biprod.inl) biprod.inr) := by
  apply biprod.hom_ext'
  · apply biprod.hom_ext <;> simp [Category.assoc, comp_lift]
  · apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
      simp [Category.assoc, comp_lift]

/-- A family of slots with the same summand adjoined to each slot. -/
@[ext] structure Slots (E : Type u) (ι : Type w) where
  obj : ι → E

namespace Slots

structure Rep (X Y : Slots E ι) where
  summand : E
  leg : ∀ i, summand ⊞ X.obj i ≅ Y.obj i

lemma rep_mk_eq {X Y : Slots E ι} {T : E}
    {f g : ∀ i, T ⊞ X.obj i ≅ Y.obj i} (h : ∀ i, f i = g i) :
    (⟨T, f⟩ : Rep X Y) = ⟨T, g⟩ :=
  congrArg (Rep.mk T) (funext h)

variable {W X Y Z : Slots E ι}

def Related (f g : Rep X Y) : Prop :=
  ∃ e : f.summand ≅ g.summand, ∀ i,
    biprod.map e.hom (𝟙 (X.obj i)) ≫ (g.leg i).hom = (f.leg i).hom

@[reassoc (attr := simp)] lemma map_comp_map {A B C D F G : E}
    (f : A ⟶ C) (g : B ⟶ D) (h : C ⟶ F) (k : D ⟶ G) :
    biprod.map f g ≫ biprod.map h k = biprod.map (f ≫ h) (g ≫ k) := by cat_disch

@[simp] lemma map_id_id (A B : E) :
    biprod.map (𝟙 A) (𝟙 B) = 𝟙 (A ⊞ B) := by
  apply biprod.hom_ext' <;> simp

instance repSetoid (X Y : Slots E ι) : Setoid (Rep X Y) where
  r := Related
  iseqv := {
    refl := fun f => ⟨Iso.refl _, by simp⟩
    symm := by
      rintro f g ⟨e, he⟩
      refine ⟨e.symm, fun i => ?_⟩
      rw [← he i, ← Category.assoc, map_comp_map]
      simp
    trans := by
      rintro f g h ⟨e, he⟩ ⟨d, hd⟩
      refine ⟨e ≪≫ d, fun i => ?_⟩
      rw [Iso.trans_hom, ← he i, ← hd i, ← Category.assoc, map_comp_map, Category.id_comp] }

/-- Zero-summand representative induced by slotwise isomorphisms. -/
abbrev isoRep (e : ∀ i, X.obj i ≅ Y.obj i) : Rep X Y :=
  ⟨0, fun i => leftUnit _ ≪≫ e i⟩

abbrev compRep (f : Rep X Y) (g : Rep Y Z) : Rep X Z :=
  ⟨g.summand ⊞ f.summand,
    fun i => biprod.associator _ _ _ ≪≫ biprod.mapIso (Iso.refl _) (f.leg i) ≪≫ g.leg i⟩

lemma comp_related {f f' : Rep X Y} {g g' : Rep Y Z}
    (hf : Related f f') (hg : Related g g') : Related (compRep f g) (compRep f' g') := by
  obtain ⟨e, he⟩ := hf
  obtain ⟨d, hd⟩ := hg
  refine ⟨biprod.mapIso d e, fun i => ?_⟩
  simp only [compRep, biprod.mapIso_hom, Iso.trans_hom, Iso.refl_hom]
  rw [biprod.associator_natural_assoc, map_comp_map_assoc, he i, ← hd i, map_comp_map_assoc]
  simp

lemma id_comp_related (f : Rep X Y) :
    Related (compRep (isoRep fun i => Iso.refl (X.obj i)) f) f := by
  refine ⟨rightUnit _, fun i => ?_⟩
  dsimp [compRep, isoRep]
  simp only [Iso.trans_hom, Iso.refl_hom, leftUnit_hom,
    Category.comp_id, biprod.mapIso_hom]
  have h : (biprod.associator f.summand 0 (X.obj i)).hom ≫
      biprod.map (𝟙 f.summand) biprod.snd = biprod.map biprod.fst (𝟙 (X.obj i)) := by
    apply biprod.hom_ext <;> simp [Category.assoc]
  simpa using congrArg (· ≫ (f.leg i).hom) h.symm

lemma comp_id_related (f : Rep X Y) :
    Related (compRep f (isoRep fun i => Iso.refl (Y.obj i))) f := by
  refine ⟨leftUnit _, fun i => ?_⟩
  dsimp [compRep, isoRep]
  simp only [Iso.refl_hom, Category.comp_id, biprod.mapIso_hom, biprod.map_snd]
  have h : biprod.map (biprod.snd : (0 : E) ⊞ f.summand ⟶ _) (𝟙 (X.obj i)) =
      (biprod.associator 0 f.summand (X.obj i)).hom ≫ biprod.snd := by
    apply biprod.hom_ext <;> simp
  simpa using congrArg (· ≫ (f.leg i).hom) h

lemma assoc_related (f : Rep W X) (g : Rep X Y) (h : Rep Y Z) :
    Related (compRep (compRep f g) h) (compRep f (compRep g h)) := by
  refine ⟨(biprod.associator _ _ _).symm, fun i => ?_⟩
  dsimp [compRep]
  simp only [Iso.trans_hom, biprod.mapIso_hom, Iso.refl_hom]
  have map_id_comp {A B C : E} (H : E) (a : A ⟶ B) (b : B ⟶ C) :
      biprod.map (𝟙 H) (a ≫ b) = biprod.map (𝟙 H) a ≫ biprod.map (𝟙 H) b := by
    rw [map_comp_map, Category.id_comp]
  simp only [map_id_comp, Category.assoc]
  have nat := biprod.associator_natural_assoc (𝟙 h.summand) (𝟙 g.summand)
    (f.leg i).hom (biprod.map (𝟙 h.summand) (g.leg i).hom ≫ (h.leg i).hom)
  rw [map_id_id] at nat
  rw [nat]
  have coherence :
      biprod.map (biprod.associator h.summand g.summand f.summand).inv (𝟙 (W.obj i)) ≫
        (biprod.associator (h.summand ⊞ g.summand) f.summand (W.obj i)).hom ≫
          (biprod.associator h.summand g.summand (f.summand ⊞ W.obj i)).hom =
      (biprod.associator h.summand (g.summand ⊞ f.summand) (W.obj i)).hom ≫
        biprod.map (𝟙 h.summand) (biprod.associator g.summand f.summand (W.obj i)).hom := by
    apply biprod.hom_ext
    · simp [Category.assoc]
    · apply biprod.hom_ext
      · simp [Category.assoc]
      · apply biprod.hom_ext <;> simp [Category.assoc]
  simpa only [Category.assoc] using congrArg
    (· ≫ biprod.map (𝟙 h.summand) (biprod.map (𝟙 g.summand) (f.leg i).hom) ≫
      biprod.map (𝟙 h.summand) (g.leg i).hom ≫ (h.leg i).hom) coherence

noncomputable instance category : Category.{max u v w} (Slots E ι) where
  Hom X Y := Quotient (repSetoid X Y)
  id X := ⟦isoRep fun i => Iso.refl (X.obj i)⟧
  comp := Quotient.map₂ compRep fun _ _ h _ _ k => comp_related h k
  id_comp f := Quotient.inductionOn f fun a => Quotient.sound (id_comp_related a)
  comp_id f := Quotient.inductionOn f fun a => Quotient.sound (comp_id_related a)
  assoc f g h := Quotient.inductionOn₃ f g h fun a b c => Quotient.sound (assoc_related a b c)

/-- The arrow represented by an actual common summand and the isomorphisms. -/
abbrev arrow (f : Rep X Y) : X ⟶ Y := ⟦f⟧

lemma arrow_eq_iff {f g : Rep X Y} : arrow f = arrow g ↔ Related f g :=
  Quotient.eq

@[simp] lemma arrow_comp (f : Rep X Y) (g : Rep Y Z) :
    arrow f ≫ arrow g = arrow (compRep f g) := rfl

abbrev isoArrow (e : ∀ i, X.obj i ≅ Y.obj i) : X ⟶ Y := arrow (isoRep e)

@[simp] lemma isoArrow_id : isoArrow (fun i => Iso.refl (X.obj i)) = 𝟙 X := rfl

lemma post_iso (f : Rep X Y) (g : ∀ i, Y.obj i ≅ Z.obj i) :
    arrow f ≫ isoArrow g = arrow ⟨f.summand, fun i => f.leg i ≪≫ g i⟩ := by
  apply arrow_eq_iff.mpr
  refine ⟨leftUnit _, fun i => ?_⟩
  simp only [compRep, isoRep, leftUnit_hom, Iso.trans_hom, biprod.mapIso_hom,
    Iso.refl_hom, biprod.map_snd_assoc]
  apply biprod.hom_ext'
  · apply biprod.hom_ext' <;> simp [-biprod.associator_hom, assoc_as_desc, Category.assoc]
  · simp [-biprod.associator_hom, assoc_as_desc, Category.assoc]

lemma pre_iso (f : ∀ i, X.obj i ≅ Y.obj i) (g : Rep Y Z) :
    isoArrow f ≫ arrow g =
      arrow ⟨g.summand, fun i => biprod.mapIso (Iso.refl _) (f i) ≪≫ g.leg i⟩ := by
  apply arrow_eq_iff.mpr
  refine ⟨rightUnit _, fun i => ?_⟩
  simp only [compRep, isoRep, rightUnit_hom, leftUnit_hom, Iso.trans_hom, biprod.mapIso_hom,
    Iso.refl_hom]
  apply biprod.hom_ext'
  · apply biprod.hom_ext' <;> simp [-biprod.associator_hom, assoc_as_desc, Category.assoc]
  · simp [-biprod.associator_hom, assoc_as_desc, Category.assoc]

@[simp] lemma isoArrow_comp (f : ∀ i, X.obj i ≅ Y.obj i) (g : ∀ i, Y.obj i ≅ Z.obj i) :
    isoArrow f ≫ isoArrow g = isoArrow (fun i => f i ≪≫ g i) := by
  rw [post_iso]
  apply congrArg arrow
  congr 1
  funext i
  apply Iso.ext
  simp [isoRep]

abbrev slotIso (e : ∀ i, X.obj i ≅ Y.obj i) : X ≅ Y where
  hom := isoArrow e
  inv := isoArrow fun i => (e i).symm
  hom_inv_id := by simp only [isoArrow_comp, Iso.self_symm_id, isoArrow_id]
  inv_hom_id := by simp only [isoArrow_comp, Iso.symm_self_id, isoArrow_id]

/-- Restriction to the slots selected by a function. -/
def restrict (s : κ → ι) : Slots E ι ⥤ Slots E κ where
  obj X := ⟨X.obj ∘ s⟩
  map := Quotient.map (fun f => ⟨f.summand, fun i => f.leg (s i)⟩)
    (by rintro _ _ ⟨e, he⟩; exact ⟨e, fun i => he (s i)⟩)
  map_id _ := rfl
  map_comp f g := Quotient.inductionOn₂ f g fun _ _ => rfl

end Slots

abbrev Addition (E : Type u) := Slots E Unit
abbrev Fractions (E : Type u) := Slots E Bool

abbrev single (L : E) : Addition E := ⟨fun _ => L⟩

abbrev pair (L P : E) : Fractions E := ⟨fun b => if b then P else L⟩

abbrev denominator : Fractions E ⥤ Addition E := Slots.restrict (fun _ => false)

abbrev baseRep {X Y : Fractions E} (f : Slots.Rep X Y) :
    Slots.Rep (denominator.obj X) (denominator.obj Y) :=
  ⟨f.summand, fun _ => f.leg false⟩

@[simp] lemma denominator_arrow {X Y : Fractions E} (f : Slots.Rep X Y) :
    denominator.map (Slots.arrow f) = Slots.arrow (baseRep f) := rfl

abbrev combine {X Y : Fractions E} (f : Slots.Rep (denominator.obj X) (denominator.obj Y))
    (g : f.summand ⊞ X.obj true ≅ Y.obj true) : Slots.Rep X Y :=
  ⟨f.summand, fun b => match b with
    | false => f.leg ()
    | true => g⟩

abbrev transported {X : Fractions E} {Y : Addition E}
    (f : Slots.Rep (denominator.obj X) Y) : Fractions E :=
  pair (Y.obj ()) (f.summand ⊞ X.obj true)

abbrev liftRep {X : Fractions E} {Y : Addition E}
    (f : Slots.Rep (denominator.obj X) Y) : Slots.Rep X (transported f) :=
  ⟨f.summand, fun b => match b with
    | false => f.leg ()
    | true => Iso.refl _⟩

abbrev fixFirst (L : E) : Core E ⥤ Fractions E where
  obj P := pair L P.of
  map e := Slots.isoArrow fun b => match b with
    | false => Iso.refl L
    | true => e.iso
  map_id X := by
    rw [← Slots.isoArrow_id (X := pair L X.of)]
    apply congrArg Slots.isoArrow
    funext b
    cases b <;> rfl
  map_comp f g := by
    rw [Slots.isoArrow_comp]
    apply congrArg Slots.isoArrow
    funext b
    cases b <;> simp

abbrev fiberFunctor (L : E) : Core E ⥤ denominator.Fiber (single L) where
  obj P := ⟨(fixFirst L).obj P, rfl⟩
  map e := ⟨(fixFirst L).map e, by
    apply IsHomLift.of_fac' _ _ _ rfl rfl
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl⟩
  map_id P := Subtype.ext ((fixFirst L).map_id P)
  map_comp e f := Subtype.ext ((fixFirst L).map_comp e f)

def FiberEquivalence : Prop :=
  ∀ L : E, (fiberFunctor L).IsEquivalence

def InitialZero : Prop := Nonempty (IsInitial (single (0 : E)))

def StronglyCofibered : Prop :=
  ∀ (X : Fractions E) (Y : Addition E) (f : denominator.obj X ⟶ Y),
    ∃ (Z : Fractions E) (φ : X ⟶ Z), (denominator : Fractions E ⥤ Addition E).IsStronglyCocartesian f φ

def ChosenLift : Prop :=
  ∀ {X : Fractions E} {Y : Addition E} (f : Slots.Rep (denominator.obj X) Y),
    (denominator : Fractions E ⥤ Addition E).IsStronglyCocartesian
      (Slots.arrow f) (Slots.arrow (liftRep f))

def TranslationFaithful : Prop :=
  ∀ (T X : E), Function.Injective (fun e : X ≅ X => biprod.mapIso (Iso.refl T) e)

open Slots

def swapHom (A B X : E) : A ⊞ (B ⊞ X) ⟶ B ⊞ (A ⊞ X) :=
  biprod.desc (biprod.inl ≫ biprod.inr)
    (biprod.desc biprod.inl (biprod.inr ≫ biprod.inr))

def swapSummands (A B X : E) : A ⊞ (B ⊞ X) ≅ B ⊞ (A ⊞ X) where
  hom := swapHom A B X
  inv := swapHom B A X
  hom_inv_id := by
    apply biprod.hom_ext'
    · simp [swapHom]
    · apply biprod.hom_ext' <;> simp [swapHom, Category.assoc]
  inv_hom_id := by
    apply biprod.hom_ext'
    · simp [swapHom]
    · apply biprod.hom_ext' <;> simp [swapHom, Category.assoc]

abbrev shifted (T X : E) (b : Bool) : E := if b then T ⊞ X else X

def shiftLeg (T : E) {A X Y : E} (f : A ⊞ X ≅ Y) (b : Bool) :
    A ⊞ shifted T X b ≅ shifted T Y b :=
  match b with
  | false => f
  | true => swapSummands A T X ≪≫ biprod.mapIso (Iso.refl T) f

/-- Adjoin T on precisely those slots selected by the mask. -/
abbrev translateObj {ι : Type w} (T : E) (mask : ι → Bool) (X : Slots E ι) : Slots E ι :=
  ⟨fun i => shifted T (X.obj i) (mask i)⟩

abbrev translateRep {ι : Type w} (T : E) (mask : ι → Bool) {X Y : Slots E ι} (f : Rep X Y) :
    Rep (translateObj T mask X) (translateObj T mask Y) :=
  ⟨f.summand, fun i => shiftLeg T (f.leg i) (mask i)⟩

lemma shift_related (T : E) {A B X Y : E} (e : A ≅ B) (f : A ⊞ X ≅ Y) (g : B ⊞ X ≅ Y)
    (h : biprod.map e.hom (𝟙 X) ≫ g.hom = f.hom) (b : Bool) :
    biprod.map e.hom (𝟙 (shifted T X b)) ≫ (shiftLeg T g b).hom = (shiftLeg T f b).hom := by
  cases b
  · exact h
  · dsimp [shiftLeg, swapSummands]
    apply biprod.hom_ext'
    · simpa [swapHom, Category.assoc] using
        congrArg (fun k => biprod.inl ≫ k ≫ biprod.inr) h
    · apply biprod.hom_ext'
      · simp [swapHom, shifted]
      · simpa [swapHom, Category.assoc] using
          congrArg (fun k => biprod.inr ≫ k ≫ biprod.inr) h

lemma translate_related {ι : Type w} (T : E) (mask : ι → Bool) {X Y : Slots E ι}
    {f g : Rep X Y} (h : Related f g) : Related (translateRep T mask f) (translateRep T mask g) := by
  obtain ⟨e, he⟩ := h
  exact ⟨e, fun i => shift_related T e (f.leg i) (g.leg i) (he i) (mask i)⟩

lemma shift_id (T X : E) (b : Bool) :
    shiftLeg T (leftUnit X) b = leftUnit (shifted T X b) := by
  cases b
  · rfl
  · apply Iso.ext
    dsimp [shiftLeg, swapSummands]
    apply biprod.hom_ext'
    · exact (isZero_zero E).eq_of_src _ _
    · apply biprod.hom_ext' <;> simp [swapHom, Category.assoc, shifted]

lemma translate_id {ι : Type w} (T : E) (mask : ι → Bool) (X : Slots E ι) :
    translateRep T mask (isoRep fun i => Iso.refl (X.obj i)) =
      isoRep (fun i => Iso.refl ((translateObj T mask X).obj i)) := by
  apply rep_mk_eq
  intro i
  simpa only [Iso.trans_refl] using shift_id T (X.obj i) (mask i)

lemma shift_comp (T : E) {A B X Y Z : E} (f : A ⊞ X ≅ Y) (g : B ⊞ Y ≅ Z) (b : Bool) :
    shiftLeg T (biprod.associator B A X ≪≫ biprod.mapIso (Iso.refl B) f ≪≫ g) b =
      biprod.associator B A (shifted T X b) ≪≫
        biprod.mapIso (Iso.refl B) (shiftLeg T f b) ≪≫ shiftLeg T g b := by
  cases b
  · rfl
  · apply Iso.ext
    dsimp [shiftLeg, swapSummands]
    repeat' apply biprod.hom_ext'
    all_goals simp [-biprod.associator_hom, swapHom, assoc_as_desc, Category.assoc]

lemma translate_comp {ι : Type w} (T : E) (mask : ι → Bool) {X Y Z : Slots E ι}
    (f : Rep X Y) (g : Rep Y Z) :
    translateRep T mask (compRep f g) =
      compRep (translateRep T mask f) (translateRep T mask g) :=
  rep_mk_eq fun i => shift_comp T (f.leg i) (g.leg i) (mask i)

abbrev translate {ι : Type w} (T : E) (mask : ι → Bool) : Slots E ι ⥤ Slots E ι where
  obj := translateObj T mask
  map := Quotient.map (translateRep T mask) (fun _ _ h => translate_related T mask h)
  map_id X := congrArg arrow (translate_id T mask X)
  map_comp f g := Quotient.inductionOn₂ f g fun a b => congrArg arrow (translate_comp T mask a b)

abbrev firstTranslation (T : E) : Fractions E ⥤ Fractions E :=
  translate T Bool.not

abbrev secondTranslation (T : E) : Fractions E ⥤ Fractions E :=
  translate T id

abbrev diagonalTranslation (T : E) : Fractions E ⥤ Fractions E :=
  translate T (fun _ => true)

abbrev diagonalRep (T : E) (X : Fractions E) : Rep X ((diagonalTranslation T).obj X) :=
  ⟨T, fun _ => Iso.refl _⟩

def commonAddition (T : E) : 𝟭 (Fractions E) ⟶ diagonalTranslation T where
  app X := arrow (diagonalRep T X)
  naturality := by
    intro X Y f
    refine Quotient.inductionOn f fun a => ?_
    change arrow (compRep a (diagonalRep T Y)) =
      arrow (compRep (diagonalRep T X) (translateRep T (fun _ => true) a))
    apply arrow_eq_iff.mpr
    refine ⟨biprod.braiding _ _, fun i => ?_⟩
    dsimp [shiftLeg, swapSummands]
    repeat' apply biprod.hom_ext'
    all_goals simp [-biprod.associator_hom, -biprod.braiding_hom,
      ← biprod.braiding'_eq_braiding, swapHom, assoc_as_desc, Category.assoc]

def FirstThenSecond (T U : E) : Prop :=
  firstTranslation T ⋙ secondTranslation U = secondTranslation U ⋙ firstTranslation T

def CompositeDiagonal (T : E) : Prop :=
  firstTranslation T ⋙ secondTranslation T = diagonalTranslation T


section Tensor

variable {ι : Type w}

/-- Interchange the two middle summands. -/
def middleHom (A B C D : E) : (A ⊞ B) ⊞ (C ⊞ D) ⟶ (A ⊞ C) ⊞ (B ⊞ D) :=
  biprod.desc (biprod.desc (biprod.inl ≫ biprod.inl) (biprod.inl ≫ biprod.inr))
    (biprod.desc (biprod.inr ≫ biprod.inl) (biprod.inr ≫ biprod.inr))

def middleIso (A B C D : E) : (A ⊞ B) ⊞ (C ⊞ D) ≅ (A ⊞ C) ⊞ (B ⊞ D) where
  hom := middleHom A B C D
  inv := middleHom A C B D
  hom_inv_id := by
    apply biprod.hom_ext' <;> apply biprod.hom_ext' <;> simp [middleHom]
  inv_hom_id := by
    apply biprod.hom_ext' <;> apply biprod.hom_ext' <;> simp [middleHom]

abbrev sumObj (X Y : Slots E ι) : Slots E ι := ⟨fun i => X.obj i ⊞ Y.obj i⟩

abbrev sumRep {X X' Y Y' : Slots E ι} (f : Rep X X') (g : Rep Y Y') :
    Rep (sumObj X Y) (sumObj X' Y') :=
  ⟨f.summand ⊞ g.summand,
    fun i => middleIso _ _ _ _ ≪≫ biprod.mapIso (f.leg i) (g.leg i)⟩

lemma sum_related {X X' Y Y' : Slots E ι} {f f' : Rep X X'} {g g' : Rep Y Y'}
    (hf : Related f f') (hg : Related g g') : Related (sumRep f g) (sumRep f' g') := by
  obtain ⟨e, he⟩ := hf
  obtain ⟨d, hd⟩ := hg
  refine ⟨biprod.mapIso e d, fun i => ?_⟩
  dsimp [middleIso]
  apply biprod.hom_ext' <;> apply biprod.hom_ext'
  · simpa [middleHom, Category.assoc] using
      congrArg (fun k => biprod.inl ≫ k ≫ biprod.inl) (he i)
  · simpa [middleHom, Category.assoc] using
      congrArg (fun k => biprod.inl ≫ k ≫ biprod.inr) (hd i)
  · simpa [middleHom, Category.assoc] using
      congrArg (fun k => biprod.inr ≫ k ≫ biprod.inl) (he i)
  · simpa [middleHom, Category.assoc] using
      congrArg (fun k => biprod.inr ≫ k ≫ biprod.inr) (hd i)

def sumMap {X X' Y Y' : Slots E ι} (f : X ⟶ X') (g : Y ⟶ Y') : sumObj X Y ⟶ sumObj X' Y' :=
  Quotient.map₂ sumRep (fun _ _ hf _ _ hg => sum_related hf hg) f g

@[simp] lemma sumMap_arrow {X X' Y Y' : Slots E ι} (f : Rep X X') (g : Rep Y Y') :
    sumMap (arrow f) (arrow g) = arrow (sumRep f g) := rfl

open MonoidalCategory

abbrev zeroSlots : Slots E ι := ⟨fun _ => 0⟩

abbrev sumStruct : MonoidalCategoryStruct (Slots E ι) where
  tensorObj := sumObj
  tensorHom := sumMap
  whiskerLeft X _ _ f := sumMap (𝟙 X) f
  whiskerRight f Y := sumMap f (𝟙 Y)
  tensorUnit := zeroSlots
  associator X Y Z := slotIso (fun i => biprod.associator (X.obj i) (Y.obj i) (Z.obj i))
  leftUnitor X := slotIso (fun i => leftUnit (X.obj i))
  rightUnitor X := slotIso (fun i => rightUnit (X.obj i))

def SymmetricDirectSum : Prop :=
  ∃ M : MonoidalCategory (Slots E ι), M.toMonoidalCategoryStruct = sumStruct ∧
    letI := M
    ∃ S : SymmetricCategory (Slots E ι), ∀ X Y,
      S.braiding X Y ≍ slotIso (X := sumObj X Y) (Y := sumObj Y X) (fun i => biprod.braiding (X.obj i) (Y.obj i))

set_option linter.checkUnivs false in
/-- The two tensor inputs are grouped with their chosen common summands using the middle swap. -/
def SumRepType :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    {ι : Type w} {X X' Y Y' : Slots E ι}, Rep X X' → Rep Y Y' → Rep (sumObj X Y) (sumObj X' Y')

end Tensor

open MonoidalCategory

abbrev coreSumObj (X Y : Core E) : Core E := ⟨X.of ⊞ Y.of⟩

abbrev coreSumMap {X X' Y Y' : Core E} (f : X ⟶ X') (g : Y ⟶ Y') :
    coreSumObj X Y ⟶ coreSumObj X' Y' := ⟨biprod.mapIso f.iso g.iso⟩

abbrev coreSumStruct : MonoidalCategoryStruct (Core E) where
  tensorObj := coreSumObj
  tensorHom := coreSumMap
  whiskerLeft X _ _ f := coreSumMap (𝟙 X) f
  whiskerRight f Y := coreSumMap f (𝟙 Y)
  tensorUnit := ⟨0⟩
  associator X Y Z := Core.isoMk (biprod.associator X.of Y.of Z.of)
  leftUnitor X := Core.isoMk (leftUnit X.of)
  rightUnitor X := Core.isoMk (rightUnit X.of)

abbrev inclusion : Core E ⥤ Fractions E := fixFirst 0

abbrev inclusionUnit : (zeroSlots : Fractions E) ≅ inclusion.obj ⟨0⟩ :=
  slotIso (fun b => match b with
    | false => Iso.refl _
    | true => Iso.refl _)

abbrev inclusionTensor (X Y : Core E) :
    sumObj (inclusion.obj X) (inclusion.obj Y) ≅ inclusion.obj (coreSumObj X Y) :=
  slotIso (fun b => match b with
    | false => leftUnit (0 : E)
    | true => Iso.refl _)

def SymmetricCore : Prop :=
  ∃ M : MonoidalCategory (Core E), M.toMonoidalCategoryStruct = coreSumStruct ∧
    letI := M
    ∃ S : SymmetricCategory (Core E), ∀ X Y,
      S.braiding X Y ≍
        Core.isoMk (x := coreSumObj X Y) (y := coreSumObj Y X) (biprod.braiding X.of Y.of)

def MonoidalInclusion : Prop :=
  ∃ M : MonoidalCategory (Core E), M.toMonoidalCategoryStruct = coreSumStruct ∧
  ∃ N : MonoidalCategory (Fractions E), N.toMonoidalCategoryStruct = sumStruct ∧
    letI := M
    letI := N
    ∃ F : (inclusion (E := E)).CoreMonoidal,
      F.εIso ≍ (inclusionUnit (E := E)) ∧
      ∀ X Y, F.μIso X Y ≍ inclusionTensor X Y

/-- The transport on the groupoid is left direct sum by the selected summand. -/
abbrev addCore (T : E) : Core E ⥤ Core E where
  obj X := ⟨T ⊞ X.of⟩
  map f := ⟨biprod.mapIso (Iso.refl T) f.iso⟩
  map_id X := Core.hom_ext (map_id_id T X.of)
  map_comp f g := Core.hom_ext (by simp)

def liftAt {L L' : E} (f : Rep (single L) (single L')) (X : Core E) :
    (fixFirst L).obj X ⟶ (fixFirst L').obj ((addCore f.summand).obj X) :=
  arrow (liftRep (X := pair L X.of) f)

namespace Contract

-- The contract types intentionally preserve separate object, morphism, and slot universes.
set_option linter.checkUnivs false


def ObjectType := Type u → Type u

def PairType := ∀ {E : Type u}, E → E → Fractions E

def SingleType := ∀ {E : Type u}, E → Addition E

def ProjectionType :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E],
    Fractions E ⥤ Addition E

def RepresentativeType :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    {ι : Type w}, Slots E ι → Slots E ι → Type (max u v w)

abbrev representativeValue := @Slots.Rep

def DirectSumMapType :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    {ι : Type w} {X X' Y Y' : Slots E ι},
    (X ⟶ X') → (Y ⟶ Y') → (sumObj X Y ⟶ sumObj X' Y')

def CoreHasSymmetricSum : Prop :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E],
    SymmetricCore (E := E)

def ArrowType :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    {ι : Type w} {X Y : Slots E ι}, Rep X Y → (X ⟶ Y)

def ArrowEquality : Prop :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    {ι : Type w} {X Y : Slots E ι} {f g : Rep X Y},
    arrow f = arrow g ↔
      ∃ e : f.summand ≅ g.summand, ∀ i,
        biprod.map e.hom (𝟙 (X.obj i)) ≫ (g.leg i).hom = (f.leg i).hom

def Composition : Prop :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    {ι : Type w} {X Y Z : Slots E ι} (f : Rep X Y) (g : Rep Y Z),
    arrow f ≫ arrow g = arrow (compRep f g)

def ZeroIdentity : Prop :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    {ι : Type w} (X : Slots E ι), 𝟙 X = arrow (isoRep fun i => Iso.refl (X.obj i))

def Initial : Prop :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E],
    InitialZero (E := E)

def StrongLift : Prop :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E], ChosenLift (E := E)

def Cofibered : Prop :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E], StronglyCofibered (E := E)

def FiberIsCore : Prop :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E], FiberEquivalence (E := E)

def Faithful : Prop :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E], TranslationFaithful (E := E)

def TranslationType :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E],
    E → (Fractions E ⥤ Fractions E)

def Commute : Prop :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    (T U : E), FirstThenSecond T U

def Composite : Prop :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    (T : E), CompositeDiagonal T

def CommonAdditionType :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E] (T : E),
    𝟭 (Fractions E) ⟶ diagonalTranslation T

def HasCommonAddition : Prop :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E] (T : E),
    Nonempty (𝟭 (Fractions E) ⟶ firstTranslation T ⋙ secondTranslation T) ∧
    Nonempty (𝟭 (Fractions E) ⟶ secondTranslation T ⋙ firstTranslation T)

def DirectSum : Prop :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    {ι : Type w}, SymmetricDirectSum (E := E) (ι := ι)

def CoreAddType :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E],
    E → (Core E ⥤ Core E)

def TransportOnArrows : Prop :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    {L L' : E} (f : Rep (single L) (single L')) {X Y : Core E} (g : X ⟶ Y),
    (fixFirst L).map g ≫ liftAt f Y =
      liftAt f X ≫ (fixFirst L').map ((addCore f.summand).map g)

def CoreTranslationsCommute : Prop :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E] (T U : E),
    Nonempty (addCore T ⋙ addCore U ≅ addCore U ⋙ addCore T)

def InclusionType :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E],
    Core E ⥤ Fractions E

def InclusionIsMonoidal : Prop :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E], MonoidalInclusion (E := E)

end Contract

end KTheoryFoundations.Specs.C07
