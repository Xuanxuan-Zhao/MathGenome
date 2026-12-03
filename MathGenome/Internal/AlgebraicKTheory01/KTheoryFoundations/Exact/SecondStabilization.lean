import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.StabilizedExtensionBase
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.StabilizationCategory
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Exact.SecondStabilization
import Batteries.Tactic.OpenPrivate

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

universe u v d w

noncomputable section

namespace KTheoryFoundations.SecondStabilization

open Specs.C07 Specs.MarkedIntervals
open Specs.SecondStabilization
open Action.Stabilized

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts
set_option backward.isDefEq.respectTransparency false

section ExtensionProjection

open Specs.ExtensionBase CategoryTheory.Functor

variable {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
variable {A : ExactStructureData E} {C : E}
variable {X Y : StabilizedFixed A C}

/-- The added-summand isomorphism is determined by its action on the middle term. -/
theorem fixedAddMap_injective {T U : E} {I : Fixed A C} {e e' : T ≅ U}
    (h : Fixed.addMap e (𝟙 I) = Fixed.addMap e' (𝟙 I)) : e = e' := by
  apply Iso.ext
  have hm := congrArg (fun k => (Fixed.Hom.right k).hom) h
  change biprod.map e.hom (𝟙 I.middle) = biprod.map e'.hom (𝟙 I.middle) at hm
  simpa using congrArg (fun k => biprod.inl ≫ k ≫ biprod.fst) hm

private abbrev overExtension (f : Representative X.interval Y.interval)
    (e : f.summand ⊞ X.denominator ≅ Y.denominator) : X ⟶ Y :=
  represented ⟨f.summand, e, f.leg⟩

private theorem overExtension_injective (f : Representative X.interval Y.interval)
    {e e' : f.summand ⊞ X.denominator ≅ Y.denominator}
    (h : overExtension f e = overExtension f e') : e = e' := by
  obtain ⟨i, hb, hl⟩ := (represented_eq_iff _ _).mp h
  change Fixed.addMap i (𝟙 X.interval) ≫ f.leg = f.leg at hl
  have hmap : Fixed.addMap i (𝟙 X.interval) =
      Fixed.addMap (Iso.refl f.summand) (𝟙 X.interval) := by
    apply (cancel_mono f.leg).mp
    change _ ≫ f.leg = (Fixed.action A C).map (Iso.refl _) (𝟙 _) ≫ f.leg
    rw [hl, (Fixed.action A C).map_id, Category.id_comp]
  have hi : i = Iso.refl f.summand := fixedAddMap_injective hmap
  rw [hi] at hb
  apply Iso.ext
  simpa using hb.symm

private theorem exists_overExtension (f : Representative X.interval Y.interval)
    (g : X ⟶ Y) (hg : (forgetDenominator A C).map g = f.arrow) :
    ∃ e, g = overExtension f e := by
  induction g using Quotient.inductionOn with
  | _ g =>
    obtain ⟨i, hi⟩ := (Representative.arrow_eq_iff _ _).mp hg
    let e := (biprod.mapIso i (Iso.refl X.denominator)).symm ≪≫ g.base
    refine ⟨e, (represented_eq_iff _ _).mpr ⟨i, ?_, hi⟩⟩
    change (biprod.mapIso i (Iso.refl X.denominator)).hom ≫ e.hom = g.base.hom
    simp [e]

/-- Putting the specified added summand into the denominator is a strongly
cocartesian lift for the projection onto extensions. -/
theorem forgetDenominator_lift (X : StabilizedFixed A C) {J : Extensions A C}
    (f : Representative X.interval J) :
    let Y : StabilizedFixed A C := ⟨f.summand ⊞ X.denominator, J⟩
    (forgetDenominator A C).IsStronglyCocartesian f.arrow
      (overExtension (X := X) (Y := Y) f (Iso.refl _)) := by
  dsimp only
  let P := forgetDenominator A C
  let Y : StabilizedFixed A C := ⟨f.summand ⊞ X.denominator, J⟩
  let l : X ⟶ Y := overExtension f (Iso.refl _)
  change P.IsStronglyCocartesian f.arrow l
  refine { toIsHomLift := ?_, universal_property' := ?_ }
  · exact IsHomLift.of_fac' P _ l rfl rfl (by simp; rfl)
  · intro Z g k hk
    revert k hk
    refine Quotient.inductionOn (motive := fun g =>
      ∀ k : X ⟶ Z, P.IsHomLift (f.arrow ≫ g) k →
        ∃! m : Y ⟶ Z, P.IsHomLift g m ∧ l ≫ m = k) g ?_
    intro r k hk
    have hp : P.map k = (f.comp r).arrow :=
      (IsHomLift.eq_of_isHomLift P (f.arrow ≫ r.arrow) k).symm
    obtain ⟨e, he⟩ := exists_overExtension (f.comp r) k hp
    let a := biprod.associator r.summand f.summand X.denominator
    have hcomp (b : r.summand ⊞ Y.denominator ≅ Z.denominator) :
        l ≫ overExtension (X := Y) (Y := Z) r b =
          overExtension (X := X) (Y := Z) (f.comp r) (a ≪≫ b) := by
      rw [show l = represented ⟨f.summand, Iso.refl _, f.leg⟩ by rfl,
        represented_comp]
      apply (represented_eq_iff _ _).mpr
      refine ⟨Iso.refl _, ?_, ?_⟩
      · change biprod.map (𝟙 _) (𝟙 _) ≫ (a ≪≫ b).hom = _
        simp [compRep, Rep.baseRep, Slots.compRep, a]
      · change (Fixed.action A C).map (Iso.refl _) (𝟙 _) ≫ _ = _
        rw [(Fixed.action A C).map_id, Category.id_comp]
        rfl
    let m := overExtension (X := Y) (Y := Z) r (a.symm ≪≫ e)
    have hm : P.map m = r.arrow := rfl
    refine ⟨m, ⟨IsHomLift.of_fac' P _ m rfl rfl (by simpa using hm), ?_⟩, ?_⟩
    · rw [he, show m = overExtension r (a.symm ≪≫ e) by rfl, hcomp]
      simp [← Iso.trans_assoc]
    · rintro n ⟨hn, hkn⟩
      have hpn : P.map n = r.arrow := (IsHomLift.eq_of_isHomLift P r.arrow n).symm
      obtain ⟨b, hb⟩ := exists_overExtension r n hpn
      rw [hb, hcomp, he] at hkn
      have hbe : a ≪≫ b = e := overExtension_injective _ hkn
      rw [hb, show m = overExtension r (a.symm ≪≫ e) by rfl, ← hbe]
      simp [← Iso.trans_assoc]

end ExtensionProjection

section KernelCoordinates

open Specs.ExtensionBase
open private combine_injective from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.StabilizationCategory

variable {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
variable {A : ExactStructureData E} {C : E}

theorem kernelCoordinates_map {X Y : StabilizedFixed A C}
    (f : Representative X.interval Y.interval)
    (a : f.summand ⊞ X.denominator ≅ Y.denominator) :
    (kernelCoordinates A C).map (overExtension f a) = Slots.arrow (combine (kernelRep f) a) := by
  apply congrArg Slots.arrow
  apply Slots.rep_mk_eq
  intro b
  cases b <;> rfl

@[simp] theorem kernelCoordinates_denominator (A : ExactStructureData E) (C : E) :
    kernelCoordinates A C ⋙ denominator =
      forgetDenominator A C ⋙ extensionKernel A C :=
  CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ f => by
    induction f using Quotient.inductionOn
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl)

/-- An arrow of stabilized extensions is determined by its extension arrow
and its arrow of kernel and denominator coordinates. -/
theorem stabilizedArrow_ext {X Y : StabilizedFixed A C} {a b : X ⟶ Y}
    (he : (forgetDenominator A C).map a = (forgetDenominator A C).map b)
    (hk : (kernelCoordinates A C).map a = (kernelCoordinates A C).map b) : a = b := by
  induction b using Quotient.inductionOn with
  | _ b =>
    let f : Representative X.interval Y.interval := ⟨b.summand, b.leg⟩
    obtain ⟨d, rfl⟩ := exists_overExtension f a he
    change (kernelCoordinates A C).map (overExtension f d) =
      (kernelCoordinates A C).map (overExtension f b.base) at hk
    rw [kernelCoordinates_map, kernelCoordinates_map] at hk
    exact congrArg (overExtension f) (combine_injective _ hk)

/-- A compatible arrow of coordinates and arrow of extensions has a unique lift. -/
theorem stabilizedArrow_exists {X Y : StabilizedFixed A C}
    (a : (kernelCoordinates A C).obj X ⟶ (kernelCoordinates A C).obj Y)
    (b : (forgetDenominator A C).obj X ⟶ (forgetDenominator A C).obj Y)
    (h : denominator.map a = (extensionKernel A C).map b) :
    ∃ k : X ⟶ Y, (kernelCoordinates A C).map k = a ∧ (forgetDenominator A C).map k = b := by
  induction b using Quotient.inductionOn with
  | _ b =>
    have hb : denominator.map a = Slots.arrow (kernelRep b) := h
    let k := Stabilization.overEquiv (X := pair X.interval.kernel X.denominator)
      (Y := pair Y.interval.kernel Y.denominator) (kernelRep b)
    let d := k.symm ⟨a, hb⟩
    refine ⟨overExtension b d, ?_, rfl⟩
    rw [kernelCoordinates_map]
    exact congrArg Subtype.val (k.apply_symm_apply ⟨a, hb⟩)

def coordinateLift {X Y : StabilizedFixed A C}
    (a : (kernelCoordinates A C).obj X ⟶ (kernelCoordinates A C).obj Y)
    (b : (forgetDenominator A C).obj X ⟶ (forgetDenominator A C).obj Y)
    (h : denominator.map a = (extensionKernel A C).map b) : X ⟶ Y :=
  (stabilizedArrow_exists a b h).choose

@[simp] theorem coordinateLift_coordinates {X Y : StabilizedFixed A C}
    (a : (kernelCoordinates A C).obj X ⟶ (kernelCoordinates A C).obj Y)
    (b : (forgetDenominator A C).obj X ⟶ (forgetDenominator A C).obj Y)
    (h : denominator.map a = (extensionKernel A C).map b) :
    (kernelCoordinates A C).map (coordinateLift a b h) = a :=
  (stabilizedArrow_exists a b h).choose_spec.1

@[simp] theorem coordinateLift_extension {X Y : StabilizedFixed A C}
    (a : (kernelCoordinates A C).obj X ⟶ (kernelCoordinates A C).obj Y)
    (b : (forgetDenominator A C).obj X ⟶ (forgetDenominator A C).obj Y)
    (h : denominator.map a = (extensionKernel A C).map b) :
    (forgetDenominator A C).map (coordinateLift a b h) = b :=
  (stabilizedArrow_exists a b h).choose_spec.2

def coordinateLiftIso {X Y : StabilizedFixed A C}
    (a : (kernelCoordinates A C).obj X ≅ (kernelCoordinates A C).obj Y)
    (b : (forgetDenominator A C).obj X ≅ (forgetDenominator A C).obj Y)
    (h : denominator.map a.hom = (extensionKernel A C).map b.hom) : X ≅ Y where
  hom := coordinateLift a.hom b.hom h
  inv := coordinateLift a.inv b.inv (by
    apply (cancel_mono (denominator.map a.hom)).mp
    rw [← Functor.map_comp, Iso.inv_hom_id, h, ← Functor.map_comp, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
    rfl)
  hom_inv_id := by
    apply stabilizedArrow_ext <;> simp
  inv_hom_id := by
    apply stabilizedArrow_ext <;> simp

end KernelCoordinates

section AddingExtensions

open Specs.ExtensionBase Specs.C07.Slots
open StabilizedExtensionBase.Representative (embedding retraction)
open private related_components middleIso middle_comp middle_id middle_add middle_assoc
  middle_action_map from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.StabilizedExtensionBase

variable {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
variable {A : ExactStructureData E} {C : E}

private def additionEmbedding {P Q : Addition E} (f : Slots.Rep P Q) :
    P.obj () ⟶ Q.obj () := biprod.inr ≫ (f.leg ()).hom

private def additionRetraction {P Q : Addition E} (f : Slots.Rep P Q) :
    Q.obj () ⟶ P.obj () := (f.leg ()).inv ≫ biprod.snd

private theorem addition_components {P Q : Addition E} {f g : Slots.Rep P Q}
    (h : Slots.Related f g) :
    additionEmbedding f = additionEmbedding g ∧
    additionRetraction f = additionRetraction g := by
  obtain ⟨e, he⟩ := h
  have hleg : f.leg () = biprod.mapIso e (Iso.refl (P.obj ())) ≪≫ g.leg () :=
    (Iso.ext (he ())).symm
  simp [additionEmbedding, additionRetraction, hleg]

@[simp] private theorem additionEmbedding_id (P : Addition E) :
    additionEmbedding (Slots.isoRep (fun _ => Iso.refl (P.obj ()))) = 𝟙 _ := by
  simp [additionEmbedding]

@[simp] private theorem additionRetraction_id (P : Addition E) :
    additionRetraction (Slots.isoRep (fun _ => Iso.refl (P.obj ()))) = 𝟙 _ := by
  simp [additionRetraction]

@[simp] private theorem additionEmbedding_comp {P Q R : Addition E}
    (f : Slots.Rep P Q) (g : Slots.Rep Q R) :
    additionEmbedding (Slots.compRep f g) = additionEmbedding f ≫ additionEmbedding g := by
  have h : (biprod.inr : P.obj () ⟶ (g.summand ⊞ f.summand) ⊞ P.obj ()) ≫
      (biprod.associator g.summand f.summand (P.obj ())).hom = biprod.inr ≫ biprod.inr := by
    apply biprod.hom_ext
    · simp
    · apply biprod.hom_ext <;> simp [Category.assoc]
  simp only [additionEmbedding, Slots.compRep, Iso.trans_hom, biprod.mapIso_hom, Iso.refl_hom,
    Category.assoc, reassoc_of% h, biprod.inr_map_assoc]

@[simp] private theorem additionRetraction_comp {P Q R : Addition E}
    (f : Slots.Rep P Q) (g : Slots.Rep Q R) :
    additionRetraction (Slots.compRep f g) = additionRetraction g ≫ additionRetraction f := by
  simp [additionRetraction, Slots.compRep, Category.assoc]

@[simp] private theorem embedding_addExtensionRep {P Q : Addition E} (f : Slots.Rep P Q)
    {I J : Extensions A C} (g : Representative I J) :
    embedding (addExtensionRep f g) = biprod.map (additionEmbedding f) (embedding g) := by
  change biprod.inr ≫ (Specs.C07.middleIso _ _ _ _).hom ≫
      biprod.map (f.leg ()).hom (Fixed.Hom.right g.leg).hom =
    biprod.map (biprod.inr ≫ (f.leg ()).hom) (biprod.inr ≫ (Fixed.Hom.right g.leg).hom)
  apply biprod.hom_ext' <;> simp [Specs.C07.middleIso, middleHom]

@[simp] private theorem retraction_addExtensionRep {P Q : Addition E} (f : Slots.Rep P Q)
    {I J : Extensions A C} (g : Representative I J) :
    retraction (addExtensionRep f g) = biprod.map (additionRetraction f) (retraction g) := by
  change (biprod.map (f.leg ()).inv (Fixed.Hom.right g.leg).inv ≫
      (Specs.C07.middleIso _ _ _ _).inv) ≫ biprod.snd =
    biprod.map ((f.leg ()).inv ≫ biprod.snd) ((Fixed.Hom.right g.leg).inv ≫ biprod.snd)
  have h : (Specs.C07.middleIso f.summand g.summand (P.obj ()) I.fixed.middle).inv ≫ biprod.snd =
      biprod.map biprod.snd biprod.snd := by
    apply biprod.hom_ext' <;> apply biprod.hom_ext' <;>
      simp [Specs.C07.middleIso, middleHom]
  rw [Category.assoc, h, Slots.map_comp_map]

/-- Add the indicated object in the kernel and middle of the extension,
using the two independent summands on arrows. -/
def addExtension (A : ExactStructureData E) (C : E) :
    Addition E × Extensions A C ⥤ Extensions A C where
  obj X := Fixed.add (X.1.obj ()) X.2.fixed
  map {X Y} f := Quotient.map₂
    (fun (r : Slots.Rep X.1 Y.1) (s : Representative X.2 Y.2) => addExtensionRep r s) (by
    intro f f' hf g g' hg
    obtain ⟨h₁, h₂⟩ := addition_components hf
    obtain ⟨h₃, h₄⟩ := related_components hg
    apply (Representative.arrow_eq_iff _ _).mp
    apply StabilizedExtensionBase.Representative.ext_middle
    · simp [h₁, h₃]
    · simp [h₂, h₄]) f.1 f.2
  map_id X := by
    change (addExtensionRep (Slots.isoRep (fun _ => Iso.refl _))
      (Representative.id X.2)).arrow = (Representative.id _).arrow
    apply StabilizedExtensionBase.Representative.ext_middle <;> simp <;> rfl
  map_comp f g := by
    obtain ⟨f₁, f₂⟩ := f
    obtain ⟨g₁, g₂⟩ := g
    induction f₁, f₂, g₁ using Quotient.inductionOn₃ with
    | _ f₁ f₂ g₁ =>
      induction g₂ using Quotient.inductionOn with
      | _ g₂ =>
        change (addExtensionRep (Slots.compRep f₁ g₁) (f₂.comp g₂)).arrow =
          ((addExtensionRep f₁ f₂).comp (addExtensionRep g₁ g₂)).arrow
        apply StabilizedExtensionBase.Representative.ext_middle <;> simp

@[simp] theorem extensionKernel_addExtension_map {X Y : Addition E × Extensions A C}
    (f : X ⟶ Y) :
    (extensionKernel A C).map ((addExtension A C).map f) =
      sumMap f.1 ((extensionKernel A C).map f.2) := by
  obtain ⟨f₁, f₂⟩ := f
  induction f₁, f₂ using Quotient.inductionOn₂ with
  | _ f₁ f₂ => rfl

end AddingExtensions

section SecondStabilization

open Specs.ExtensionBase CategoryTheory.Functor
open private sumMap_comp tensor_ids from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.StabilizationCategory

variable {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
variable (A : ExactStructureData E) (C : E)


namespace TwiceStabilized

open Specs.SecondStabilization.TwiceStabilized

variable {A C}
variable {X Y Z : TwiceStabilized A C}

/-- The lift is cocartesian when its coordinate arrow is
cocartesian over the sum with the given kernel arrow. -/
theorem cocartesian_of_coordinates (f : X ⟶ Y)
    (hout : X.outside = Y.outside)
    (hf : Hom.outside f = eqToHom (congrArg single hout))
    (hcart : denominator.IsStronglyCocartesian
      (sumMap (Hom.outside f) ((extensionKernel A C).map (Hom.extension f))) (Hom.coordinates f)) :
    (toExtensions (A := A) (C := C)).IsStronglyCocartesian (Hom.extension f) f := by
  cases X with | mk U L I =>
  cases Y with | mk U' L' J =>
  dsimp only at hout
  subst U'
  have hfu : Hom.outside f = 𝟙 (single U) := hf
  let p := toExtensions (A := A) (C := C)
  refine { toIsHomLift := IsHomLift.map p f, universal_property' := ?_ }
  intro Z g k hk
  have hkg : Hom.extension k = Hom.extension f ≫ g :=
    (IsHomLift.eq_of_isHomLift p _ k).symm
  let a := sumMap (Hom.outside k) ((extensionKernel A C).map g)
  have hka : denominator.map (Hom.coordinates k) =
      sumMap (Hom.outside f) ((extensionKernel A C).map (Hom.extension f)) ≫ a := by
    rw [Hom.over k, hkg, CategoryTheory.Functor.map_comp, sumMap_comp, hfu, Category.id_comp]
  have hkl := IsHomLift.of_fac' denominator _ (Hom.coordinates k) rfl rfl (by simpa only
    [eqToHom_refl, Category.id_comp, Category.comp_id] using hka)
  obtain ⟨l, ⟨hl, hlf⟩, hluniq⟩ :=
    IsStronglyCocartesian.universal_property' (p := denominator)
      (f := sumMap (Hom.outside f) ((extensionKernel A C).map (Hom.extension f)))
      (φ := Hom.coordinates f) a (Hom.coordinates k)
  let m : (⟨U, L', J⟩ : TwiceStabilized A C) ⟶ Z :=
    ⟨Hom.outside (X := ⟨U, L, I⟩) k, g, l, (IsHomLift.eq_of_isHomLift denominator a l).symm⟩
  refine ⟨m, ⟨IsHomLift.map p m, Hom.ext ?_ hkg.symm hlf⟩, ?_⟩
  · change Hom.outside f ≫ Hom.outside (X := ⟨U, L, I⟩) k =
      Hom.outside (X := ⟨U, L, I⟩) k
    rw [hfu, Category.id_comp]
  · rintro m' ⟨hm', hmk⟩
    have hge : Hom.extension m' = g := by
      change p.map m' = g
      exact (IsHomLift.eq_of_isHomLift p g m').symm
    have hgu : Hom.outside m' = Hom.outside k := by
      have t : Hom.outside f ≫ Hom.outside m' = Hom.outside k :=
        congrArg (fun v => Hom.outside v) hmk
      rwa [hfu, Category.id_comp] at t
    have hgcoords : denominator.map (Hom.coordinates m') = a := by
      rw [Hom.over m', hgu, hge]
    have hgcl := IsHomLift.of_fac' denominator a (Hom.coordinates m') rfl rfl (by
      simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using hgcoords)
    exact Hom.ext hgu hge (hluniq _ ⟨hgcl, congrArg (fun v => Hom.coordinates v) hmk⟩)

/-- Every extension arrow has a strongly cocartesian lift to the second stabilization. -/
theorem exists_cocartesian (X : TwiceStabilized A C) (J : Extensions A C)
    (g : X.extension ⟶ J) :
    ∃ (Y : TwiceStabilized A C) (f : X ⟶ Y), toExtensions.IsStronglyCocartesian g f := by
  let a : denominator.obj X.coordinates ⟶ single (X.outside ⊞ J.fixed.kernel) :=
    sumMap (𝟙 (single X.outside)) ((extensionKernel A C).map g)
  obtain ⟨r, hr⟩ : ∃ r : Slots.Rep (denominator.obj X.coordinates)
      (single (X.outside ⊞ J.fixed.kernel)), Slots.arrow r = a :=
    Quotient.exists_rep a
  let Y : TwiceStabilized A C := ⟨X.outside, r.summand ⊞ X.inside, J⟩
  let l : X.coordinates ⟶ Y.coordinates := Slots.arrow (liftRep r)
  let f : X ⟶ Y := ⟨𝟙 _, g, l, hr⟩
  have hf : denominator.IsStronglyCocartesian a l := by
    rw [← hr]
    exact Stabilization.chosenLift r
  exact ⟨Y, f, cocartesian_of_coordinates f rfl rfl hf⟩

private abbrev combinedObj (X : TwiceStabilized A C) : StabilizedFixed A C :=
  ⟨X.inside, Fixed.add X.outside X.extension.fixed⟩

private theorem combinedMap_over {X Y : TwiceStabilized A C} (f : X ⟶ Y) :
    denominator.map (Hom.coordinates f) = (extensionKernel A C).map
      ((addExtension A C).map (CategoryTheory.Prod.mkHom f.outside f.extension)) := by
  rw [extensionKernel_addExtension_map]
  exact f.over

/-- Move the outside addition into the extension. The remaining denominator
is the inside denominator. -/
def combineExtensions : TwiceStabilized A C ⥤ StabilizedFixed A C where
  obj := combinedObj
  map f := coordinateLift (Hom.coordinates f) _ (combinedMap_over f)
  map_id X := by
    apply stabilizedArrow_ext
    · rw [coordinateLift_extension, CategoryTheory.Functor.map_id]
      change (addExtension A C).map (𝟙 _) = _
      rw [CategoryTheory.Functor.map_id]
      rfl
    · rw [coordinateLift_coordinates, CategoryTheory.Functor.map_id]
      rfl
  map_comp f g := by
    apply stabilizedArrow_ext
    · rw [coordinateLift_extension, CategoryTheory.Functor.map_comp,
        coordinateLift_extension, coordinateLift_extension]
      change (addExtension A C).map
          (CategoryTheory.Prod.mkHom f.outside f.extension ≫ CategoryTheory.Prod.mkHom g.outside g.extension) =
        (addExtension A C).map (CategoryTheory.Prod.mkHom f.outside f.extension) ≫
          (addExtension A C).map (CategoryTheory.Prod.mkHom g.outside g.extension)
      exact (addExtension A C).map_comp _ _
    · rw [coordinateLift_coordinates, CategoryTheory.Functor.map_comp,
        coordinateLift_coordinates, coordinateLift_coordinates]
      rfl

@[simp] theorem combineExtensions_coordinates {X Y : TwiceStabilized A C} (f : X ⟶ Y) :
    (kernelCoordinates A C).map (combineExtensions.map f) = f.coordinates :=
  coordinateLift_coordinates _ _ (combinedMap_over f)

@[simp] theorem combineExtensions_extension {X Y : TwiceStabilized A C} (f : X ⟶ Y) :
    (forgetDenominator A C).map (combineExtensions.map f) =
      (addExtension A C).map (CategoryTheory.Prod.mkHom f.outside f.extension) :=
  coordinateLift_extension _ _ (combinedMap_over f)

end TwiceStabilized

end SecondStabilization

section SecondFibers

open Specs.ExtensionBase CategoryTheory.Functor
open private sumMap_comp tensor_ids combine_injective
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.StabilizationCategory

variable {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
variable {A : ExactStructureData E} {C : E}

namespace TwiceStabilized


open Specs.SecondStabilization.TwiceStabilized

open private paddedCoordinates_hom_base paddedCoordinates_inv_base
  from MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Exact.SecondStabilization

private abbrev normalizeCoordinates {I : Extensions A C} {T : E} {X Y : Fractions E}
    (f : paddedObj I T X ⟶ paddedObj I T Y) :=
  (paddedCoordinates I T X).inv ≫ Hom.coordinates f ≫ (paddedCoordinates I T Y).hom

@[simp] private theorem normalizeCoordinates_fiber_map {I : Extensions A C} {T : E}
    {X Y : Fractions E} (f : X ⟶ Y) :
    normalizeCoordinates (I := I) (T := T) (X := X) (Y := Y) ((paddedFiberTotal I T).map f) = sumMap f (𝟙 (Specs.C07.pair I.fixed.kernel T)) := by
  change (paddedCoordinates I T X).inv ≫ ((paddedCoordinates I T X).hom ≫ _ ≫
    (paddedCoordinates I T Y).inv) ≫ (paddedCoordinates I T Y).hom = _
  simp

private theorem normalizeCoordinates_injective {I : Extensions A C} {T : E} {X Y : Fractions E}
    {f g : paddedObj I T X ⟶ paddedObj I T Y} (h : normalizeCoordinates f = normalizeCoordinates g) :
    Hom.coordinates f = Hom.coordinates g := by
  simpa using congrArg (fun k => (paddedCoordinates I T X).hom ≫ k ≫
    (paddedCoordinates I T Y).inv) h

private theorem addZeroLeg {T L L' : E} (e : T ⊞ L ≅ L') :
    Specs.C07.middleIso T (0 : E) L (0 : E) ≪≫ biprod.mapIso e (leftUnit (0 : E)) =
      biprod.mapIso (rightUnit T) (rightUnit L) ≪≫ e ≪≫ (rightUnit L').symm := by
  apply Iso.ext
  apply biprod.hom_ext'
  · apply biprod.hom_ext'
    · apply biprod.hom_ext <;> simp [Specs.C07.middleIso, middleHom, Category.assoc]
    · exact (isZero_zero E).eq_of_src _ _
  · apply biprod.hom_ext'
    · apply biprod.hom_ext <;> simp [Specs.C07.middleIso, middleHom, Category.assoc]
    · exact (isZero_zero E).eq_of_src _ _

private abbrev modelSumRep {I : Extensions A C} {X Y : Fractions E}
    (r : Slots.Rep (denominator.obj X) (denominator.obj Y)) :
    Slots.Rep (denominator.obj (sumObj X (Specs.C07.pair I.fixed.kernel (0 : E))))
      (denominator.obj (sumObj Y (Specs.C07.pair I.fixed.kernel (0 : E)))) :=
  sumRep r (Slots.isoRep (X := single I.fixed.kernel) (fun _ => Iso.refl _))

private theorem fiberModelTotal_map_rep (I : Extensions A C) {X Y : Fractions E}
    (r : Slots.Rep (denominator.obj X) (denominator.obj Y))
    (e : r.summand ⊞ X.obj true ≅ Y.obj true) :
    normalizeCoordinates (I := I) (T := 0) (X := X) (Y := Y)
      ((fiberModelTotal I).map (Slots.arrow (combine r e))) =
      Slots.arrow (combine (X := sumObj X (Specs.C07.pair I.fixed.kernel (0 : E)))
        (Y := sumObj Y (Specs.C07.pair I.fixed.kernel (0 : E))) (modelSumRep (I := I) r)
        (biprod.mapIso (rightUnit r.summand) (rightUnit (X.obj true)) ≪≫ e ≪≫
          (rightUnit (Y.obj true)).symm)) := by
  rw [normalizeCoordinates_fiber_map]
  change Slots.arrow (sumRep (combine r e) (Slots.isoRep (fun _ => Iso.refl _))) = _
  apply congrArg Slots.arrow
  apply Slots.rep_mk_eq
  intro b
  cases b
  · rfl
  · change Specs.C07.middleIso _ _ _ _ ≪≫
        biprod.mapIso e (leftUnit (0 : E) ≪≫ Iso.refl _) = _
    rw [Iso.trans_refl, addZeroLeg]

theorem fiberModel_equivalence (I : Extensions A C) : (fiberModel I).IsEquivalence := by
  refine { faithful := ?_, full := ?_, essSurj := ?_ }
  · constructor
    intro X Y a b eq
    have eqout : denominator.map a = denominator.map b :=
      congrArg (fun k : (fiberModel I).obj X ⟶ (fiberModel I).obj Y => Hom.outside k.val) eq
    obtain ⟨r, hr⟩ := Quotient.exists_rep (denominator.map b)
    let s := Stabilization.overEquiv (X := X) (Y := Y) r
    let d := s.symm ⟨a, eqout.trans hr.symm⟩
    let e := s.symm ⟨b, hr.symm⟩
    have ha : Slots.arrow (combine r d) = a :=
      congrArg Subtype.val (s.apply_symm_apply _)
    have hb : Slots.arrow (combine r e) = b :=
      congrArg Subtype.val (s.apply_symm_apply _)
    have hc := congrArg (fun k : (fiberModel I).obj X ⟶ (fiberModel I).obj Y =>
      normalizeCoordinates (I := I) (T := 0) (X := X) (Y := Y) k.val) eq
    change normalizeCoordinates (I := I) (T := 0) (X := X) (Y := Y) ((fiberModelTotal I).map a) =
      normalizeCoordinates (I := I) (T := 0) (X := X) (Y := Y) ((fiberModelTotal I).map b) at hc
    rw [← ha, ← hb, fiberModelTotal_map_rep, fiberModelTotal_map_rep] at hc
    have h := combine_injective _ hc
    have hd : d = e := by
      let l := biprod.mapIso (rightUnit r.summand) (rightUnit (X.obj true))
      let u := rightUnit (Y.obj true)
      have h' := congrArg (fun k => l.symm ≪≫ k ≪≫ u) h
      change l.symm ≪≫ (l ≪≫ d ≪≫ u.symm) ≪≫ u =
        l.symm ≪≫ (l ≪≫ e ≪≫ u.symm) ≪≫ u at h'
      simpa only [Iso.trans_assoc, Iso.symm_self_id_assoc, Iso.symm_self_id, Iso.trans_refl] using h' 
    rw [← ha, ← hb, hd]
  · constructor
    intro X Y k
    obtain ⟨r, hr⟩ := Quotient.exists_rep (Hom.outside k.val)
    have he : Hom.extension k.val = 𝟙 I := by
      let p := toExtensions (A := A) (C := C)
      have hh : p.IsHomLift (𝟙 I) k.val := k.prop
      change p.map k.val = _
      exact (IsHomLift.eq_of_isHomLift p (𝟙 I) k.val).symm
    have hcoord : denominator.map (normalizeCoordinates (I := I) (T := 0) (X := X) (Y := Y) k.val) =
        Slots.arrow (modelSumRep (I := I) r) := by
      simp only [normalizeCoordinates, CategoryTheory.Functor.map_comp, paddedCoordinates_hom_base,
        paddedCoordinates_inv_base, Category.id_comp, Category.comp_id]
      rw [Hom.over, he, CategoryTheory.Functor.map_id, ← hr]
      rfl
    let s := Stabilization.overEquiv
      (X := sumObj X (Specs.C07.pair I.fixed.kernel (0 : E)))
      (Y := sumObj Y (Specs.C07.pair I.fixed.kernel (0 : E))) (modelSumRep (I := I) r)
    let d := s.symm ⟨normalizeCoordinates (I := I) (T := 0) (X := X) (Y := Y) k.val, hcoord⟩
    let e := (biprod.mapIso (rightUnit r.summand) (rightUnit (X.obj true))).symm ≪≫
      d ≪≫ rightUnit (Y.obj true)
    refine ⟨Slots.arrow (combine r e), Fiber.hom_ext (Hom.ext hr he.symm ?_)⟩
    apply normalizeCoordinates_injective (I := I) (T := 0) (X := X) (Y := Y)
    change normalizeCoordinates (I := I) (T := 0) (X := X) (Y := Y)
      ((fiberModelTotal I).map (Slots.arrow (combine r e))) =
      normalizeCoordinates (I := I) (T := 0) (X := X) (Y := Y) k.val
    rw [fiberModelTotal_map_rep]
    have h : Slots.arrow (combine (modelSumRep (I := I) r) d) =
        normalizeCoordinates (I := I) (T := 0) (X := X) (Y := Y) k.val :=
      congrArg Subtype.val (s.apply_symm_apply _)
    simpa only [e, Iso.trans_assoc, Iso.self_symm_id_assoc, Iso.self_symm_id, Iso.trans_refl] using h
  · constructor
    intro X
    obtain ⟨⟨U,L,J⟩, hJ⟩ := X
    change J = I at hJ
    subst J
    let Y := Specs.C07.pair U L
    let e : ((fiberModel I).obj Y).val.coordinates ≅
        (⟨U,L,I⟩ : TwiceStabilized A C).coordinates :=
      Slots.slotIso fun b => match b with | false => Iso.refl _ | true => rightUnit L
    have el : denominator.map e.hom = 𝟙 (single (U ⊞ I.fixed.kernel)) := rfl
    have er : denominator.map e.inv = 𝟙 (single (U ⊞ I.fixed.kernel)) := by
      change denominator.map (Slots.isoArrow _) = _
      rfl
    let p := toExtensions (A := A) (C := C)
    let Z : p.Fiber I := ⟨⟨U,L,I⟩, rfl⟩
    let f' : ((fiberModel I).obj Y).val ⟶ Z.val :=
      ⟨𝟙 _, 𝟙 _, e.hom, by rw [el, CategoryTheory.Functor.map_id, tensor_ids]; rfl⟩
    let g' : Z.val ⟶ ((fiberModel I).obj Y).val :=
      ⟨𝟙 _, 𝟙 _, e.inv, by rw [er, CategoryTheory.Functor.map_id, tensor_ids]; rfl⟩
    let f : (fiberModel I).obj Y ⟶ Z := ⟨f', IsHomLift.map p f'⟩
    let g : Z ⟶ (fiberModel I).obj Y := ⟨g', IsHomLift.map p g'⟩
    exact ⟨Y, ⟨⟨f, g, Fiber.hom_ext (Hom.ext (Category.id_comp _) (Category.id_comp _) e.hom_inv_id),
      Fiber.hom_ext (Hom.ext (Category.id_comp _) (Category.id_comp _) e.inv_hom_id)⟩⟩⟩

private theorem coordinates_cocartesian {X Y : Fractions E} (f : X ⟶ Y) :
    denominator.IsStronglyCocartesian (denominator.map f) f := by
  induction f using Quotient.inductionOn with
  | _ r =>
    let b := baseRep r
    let a := Slots.arrow (liftRep b)
    let e : transported b ≅ Y :=
      Slots.slotIso (fun i => match i with | false => Iso.refl _ | true => r.leg true)
    have hv : denominator.map e.hom = 𝟙 (denominator.obj Y) := rfl
    have hl : a ≫ e.hom = Slots.arrow r := by
      change Slots.arrow (liftRep b) ≫ Slots.isoArrow _ = _
      rw [Slots.post_iso]
      apply congrArg Slots.arrow
      apply Slots.rep_mk_eq
      intro i
      cases i <;> simp [b, liftRep]
    have h₁ : denominator.IsStronglyCocartesian (Slots.arrow b) a := Stabilization.chosenLift b
    have h₂ : denominator.IsHomLift (𝟙 (denominator.obj Y)) e.hom := by
      rw [← hv]
      infer_instance
    have h₃ : denominator.IsStronglyCocartesian (𝟙 (denominator.obj Y)) e.hom :=
      IsStronglyCocartesian.of_iso denominator _ e
    have h : denominator.IsStronglyCocartesian (Slots.arrow b ≫ 𝟙 (denominator.obj Y))
        (a ≫ e.hom) := IsStronglyCocartesian.comp _
    rw [Category.comp_id, hl] at h
    exact h

theorem extensionTransport_cocartesian {I J : Extensions A C} (g : Representative I J)
    (X : Fractions E) : toExtensions.IsStronglyCocartesian g.arrow ((extensionTransport g).app X) := by
  let f := (extensionTransport g).app X
  apply cocartesian_of_coordinates f rfl rfl
  rw [← Hom.over f]
  exact coordinates_cocartesian (Hom.coordinates f)

end TwiceStabilized

end SecondFibers


section RepresentativeNormalization

open Specs.ExtensionBase
open Specs.SecondStabilization.TwiceStabilized

variable {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
variable {A : ExactStructureData E} {C : E}

namespace TwiceStabilized

variable {X Y : TwiceStabilized A C}

/-- Fix the two representatives separately before recovering the inside leg. -/
theorem representative_surjective : RepresentativeSurjectivity.{u,v} := by
  intro E _ _ _ A C X Y f
  obtain ⟨r, hr⟩ := Quotient.exists_rep (Hom.outside f)
  obtain ⟨s, hs⟩ := Quotient.exists_rep (Hom.extension f)
  have hf : denominator.map (Hom.coordinates f) =
      Slots.arrow (sumRep r (kernelRep s)) := by
    rw [Hom.over f, ← hr, ← hs]
    rfl
  let k := Stabilization.overEquiv (X := X.coordinates) (Y := Y.coordinates)
    (sumRep r (kernelRep s))
  refine ⟨⟨r, s, k.symm ⟨Hom.coordinates f, hf⟩⟩, Hom.ext hr hs ?_⟩
  exact congrArg Subtype.val (k.apply_symm_apply _)

private theorem sum_leg_change (r s : Specs.SecondStabilization.TwiceStabilized.Rep X Y)
    (e : r.outside.summand ≅ s.outside.summand)
    (d : r.extension.summand ≅ s.extension.summand)
    (he : biprod.map e.hom (𝟙 X.outside) ≫ (s.outside.leg ()).hom = (r.outside.leg ()).hom)
    (hd : Fixed.addMap d (𝟙 X.extension.fixed) ≫ s.extension.leg = r.extension.leg) :
    biprod.map (biprod.map e.hom d.hom) (𝟙 (X.outside ⊞ X.extension.fixed.kernel)) ≫
        ((sumRep s.outside (kernelRep s.extension)).leg ()).hom =
      ((sumRep r.outside (kernelRep r.extension)).leg ()).hom := by
  have hk := congrArg (fun k => (Fixed.Hom.left k).hom) hd
  change biprod.map d.hom (𝟙 X.extension.fixed.kernel) ≫
    (Fixed.Hom.left s.extension.leg).hom = (Fixed.Hom.left r.extension.leg).hom at hk
  have natural :
      biprod.map (biprod.map e.hom d.hom) (𝟙 (X.outside ⊞ X.extension.fixed.kernel)) ≫
        (Specs.C07.middleIso _ _ _ _).hom =
      (Specs.C07.middleIso _ _ _ _).hom ≫
        biprod.map (biprod.map e.hom (𝟙 X.outside))
          (biprod.map d.hom (𝟙 X.extension.fixed.kernel)) := by
    apply biprod.hom_ext' <;> apply biprod.hom_ext' <;>
      simp [Specs.C07.middleIso, middleHom, Category.assoc]
  change _ ≫ ((Specs.C07.middleIso _ _ _ _).hom ≫ biprod.map (s.outside.leg ()).hom
      (Fixed.Hom.left s.extension.leg).hom) =
    (Specs.C07.middleIso _ _ _ _).hom ≫ biprod.map (r.outside.leg ()).hom
      (Fixed.Hom.left r.extension.leg).hom
  rw [← Category.assoc, natural, Category.assoc, Slots.map_comp_map, he, hk]

/-- Precisely the two independent isomorphisms of witnesses appear in the quotient. -/
theorem representative_eq_iff : RepresentativeEquality.{u,v} := by
  intro E _ _ _ A C X Y r s
  constructor
  · intro eq
    obtain ⟨e, he⟩ := Slots.arrow_eq_iff.mp (congrArg (fun f : X ⟶ Y => Hom.outside f) eq)
    obtain ⟨d, hd⟩ := (Representative.arrow_eq_iff _ _).mp
      (congrArg (fun f : X ⟶ Y => Hom.extension f) eq)
    obtain ⟨a, ha⟩ := Slots.arrow_eq_iff.mp (congrArg (fun f : X ⟶ Y => Hom.coordinates f) eq)
    have hm := sum_leg_change r s e d (he ()) hd
    have hf := ha false
    change biprod.map a.hom (𝟙 (X.outside ⊞ X.extension.fixed.kernel)) ≫
      ((sumRep s.outside (kernelRep s.extension)).leg ()).hom = _ at hf
    have hmaps := (cancel_mono ((sumRep s.outside (kernelRep s.extension)).leg ()).hom).mp
      (hf.trans hm.symm)
    have hsum : a.hom = biprod.map e.hom d.hom := by
      simpa using congrArg (fun k => biprod.inl ≫ k ≫ biprod.fst) hmaps
    refine ⟨e, d, he (), hd, ?_⟩
    exact hsum ▸ ha true
  · rintro ⟨e, d, he, hd, hi⟩
    apply Hom.ext
    · exact Slots.arrow_eq_iff.mpr ⟨e, fun _ => he⟩
    · exact (Representative.arrow_eq_iff _ _).mpr ⟨d, hd⟩
    · apply Slots.arrow_eq_iff.mpr
      refine ⟨biprod.mapIso e d, fun b => ?_⟩
      cases b
      · exact sum_leg_change r s e d he hd
      · exact hi

end TwiceStabilized

end RepresentativeNormalization

section Padding

open Specs.ExtensionBase CategoryTheory.Functor
open Specs.SecondStabilization.TwiceStabilized
open private tensor_ids braid_as_desc from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.StabilizationCategory
open private paddedCoordinates_hom_base paddedCoordinates_inv_base
  from MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Exact.SecondStabilization

variable {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
variable {A : ExactStructureData E} {C : E}

namespace TwiceStabilized

private def paddingSlotIso (K T : E) (X : Fractions E) :
    ∀ b, (sumObj X (Specs.C07.pair K T)).obj b ≅
      (sumObj ((secondTranslation T).obj X) (Specs.C07.pair K (0 : E))).obj b
  | false => Iso.refl _
  | true => biprod.braiding (X.obj true) T ≪≫ (rightUnit _).symm

private theorem padding_natural (K T : E) {X Y : Fractions E} (f : X ⟶ Y) :
    sumMap f (𝟙 (Specs.C07.pair K T)) ≫ Slots.isoArrow (paddingSlotIso K T Y) =
      Slots.isoArrow (paddingSlotIso K T X) ≫ sumMap ((secondTranslation T).map f) (𝟙 (Specs.C07.pair K 0)) := by
  induction f using Quotient.inductionOn with
  | _ r =>
    change Slots.arrow (sumRep r (Slots.isoRep (X := pair K T) fun _ => Iso.refl _)) ≫
        Slots.isoArrow (paddingSlotIso K T Y) =
      Slots.isoArrow (paddingSlotIso K T X) ≫
        Slots.arrow (sumRep (translateRep T id r)
          (Slots.isoRep (X := pair K 0) fun _ => Iso.refl _))
    rw [Slots.post_iso, Slots.pre_iso]
    refine Slots.arrow_eq_iff.mpr ⟨Iso.refl _, fun b => ?_⟩
    cases b
    · simp [paddingSlotIso, shiftLeg, shifted]
    · simp only [Iso.refl_hom, Slots.map_id_id, Category.id_comp, sumRep, paddingSlotIso,
        translateRep, id_eq, shiftLeg, Slots.isoRep, Iso.trans_refl,
        Iso.trans_hom, biprod.mapIso_hom, Iso.symm_hom, rightUnit_inv, leftUnit_hom]
      apply biprod.hom_ext' <;> apply biprod.hom_ext'
      all_goals try exact (isZero_zero E).eq_of_src _ _
      all_goals simp [Specs.C07.middleIso, middleHom, swapSummands, swapHom,
        -biprod.braiding_hom, braid_as_desc, Category.assoc]
      all_goals rfl

private def paddingCoordinatesIso (I : Extensions A C) (T : E) (X : Fractions E) :
    (paddedObj I T X).coordinates ≅ (paddedObj I 0 ((secondTranslation T).obj X)).coordinates :=
  paddedCoordinates I T X ≪≫ Slots.slotIso (paddingSlotIso I.fixed.kernel T X) ≪≫
    (paddedCoordinates I 0 ((secondTranslation T).obj X)).symm

private def paddingIsoApp (I : Extensions A C) (T : E) (X : Fractions E) :
    (paddedFiber I T).obj X ≅ (secondTranslation T ⋙ fiberModel I).obj X := by
  let p := toExtensions (A := A) (C := C)
  let F := paddedFiber I T
  let G := secondTranslation T ⋙ fiberModel I
  let e := paddingCoordinatesIso I T X
  have eh : denominator.map e.hom = 𝟙 (single (X.obj false ⊞ I.fixed.kernel)) := by
    simp only [e, paddingCoordinatesIso, Iso.trans_hom, Iso.symm_hom,
      CategoryTheory.Functor.map_comp, paddedCoordinates_hom_base, paddedCoordinates_inv_base,
      Category.id_comp, Category.comp_id]
    rfl
  have ei : denominator.map e.inv = 𝟙 (single (X.obj false ⊞ I.fixed.kernel)) := by
    simp only [e, paddingCoordinatesIso, Iso.trans_inv, Iso.symm_inv,
      CategoryTheory.Functor.map_comp, paddedCoordinates_hom_base, paddedCoordinates_inv_base,
      Category.id_comp, Category.comp_id]
    rfl
  let h : (F.obj X).val ⟶ (G.obj X).val :=
    ⟨𝟙 _, 𝟙 _, e.hom, by rw [eh, CategoryTheory.Functor.map_id, tensor_ids]; rfl⟩
  let k : (G.obj X).val ⟶ (F.obj X).val :=
    ⟨𝟙 _, 𝟙 _, e.inv, by rw [ei, CategoryTheory.Functor.map_id, tensor_ids]; rfl⟩
  exact ⟨⟨h, IsHomLift.map p h⟩, ⟨k, IsHomLift.map p k⟩,
    Fiber.hom_ext (Hom.ext (Category.id_comp _) (Category.id_comp _) e.hom_inv_id),
    Fiber.hom_ext (Hom.ext (Category.id_comp _) (Category.id_comp _) e.inv_hom_id)⟩

/-- Inside padding is the second translation, in strict-fiber coordinates. -/
def paddedFiberTranslation (I : Extensions A C) (T : E) :
    paddedFiber I T ≅ secondTranslation T ⋙ fiberModel I :=
  NatIso.ofComponents (paddingIsoApp I T) fun {X Y} f => by
    apply Fiber.hom_ext
    apply Hom.ext
    · change denominator.map f ≫ 𝟙 _ = 𝟙 _ ≫ denominator.map ((secondTranslation T).map f)
      rw [Category.id_comp, Category.comp_id]
      induction f using Quotient.inductionOn with
      | _ r => rfl
    · change 𝟙 I ≫ 𝟙 I = 𝟙 I ≫ 𝟙 I
      rfl
    · change (_ ≫ sumMap f (𝟙 (Specs.C07.pair I.fixed.kernel T)) ≫ _) ≫
          (paddingCoordinatesIso I T Y).hom =
        (paddingCoordinatesIso I T X).hom ≫
          (_ ≫ sumMap ((secondTranslation T).map f) (𝟙 (Specs.C07.pair I.fixed.kernel 0)) ≫ _)
      simp only [paddingCoordinatesIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
        Iso.inv_hom_id_assoc]
      rw [reassoc_of% (padding_natural I.fixed.kernel T f)]

theorem paddedFiberTranslation_spec : PaddedFiberTranslation.{u,v} :=
  fun {_} _ _ _ {_ _} I T => ⟨paddedFiberTranslation I T⟩

theorem paddedFiber_map_rep : FiberMapRepresentative.{u,v} :=
  fun {_} _ _ _ {_ _} _ _ {_ _} _ => ⟨rfl, rfl, rfl⟩

end TwiceStabilized

end Padding


section RealizedPadding

open Specs.ExtensionBase Specs.SecondStabilization.TwiceStabilized
open P202Specs.Topology P202.Topology
open private classifyingMap classifyingMap_comp classifyingMap_id
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization

variable {E : Type u} [SmallCategory E] [Preadditive E] [HasFiniteBiproducts E]
variable {A : ExactStructureData E} {C : E}

/-- Each one-slot translation is inverted up to homotopy by the other slot. -/
theorem secondTranslation_hasHomotopyInverse (T : E) :
    HasHomotopyInverse (classifyingMap (secondTranslation T)) := by
  refine ⟨classifyingMap (firstTranslation T), ?_, ?_⟩
  · have H : (classifyingMap (𝟭 (Fractions E))).Homotopic
        (classifyingMap (secondTranslation T ⋙ firstTranslation T)) :=
      Topology.classifyingNatTrans (Stabilization.commonSecondFirst T)
    rw [classifyingMap_id, classifyingMap_comp] at H
    exact H.symm
  · have H : (classifyingMap (𝟭 (Fractions E))).Homotopic
        (classifyingMap (firstTranslation T ⋙ secondTranslation T)) :=
      Topology.classifyingNatTrans (Stabilization.commonFirstSecond T)
    rw [classifyingMap_id, classifyingMap_comp] at H
    exact H.symm

namespace TwiceStabilized

theorem fiberModel_hasHomotopyInverse (I : Extensions A C) :
    HasHomotopyInverse (classifyingMap (fiberModel I)) := by
  let := fiberModel_equivalence I
  exact Topology.classifyingEquivalence (fiberModel I).asEquivalence

/-- The actual padded strict-fiber functor induces a homotopy equivalence. -/
theorem paddedFiber_hasHomotopyInverse : PaddedFiberEquivalence.{u} := by
  intro E _ _ _ A C I T
  apply homotopyInverse_of_homotopic
    (Topology.classifyingNatTrans (paddedFiberTranslation I T).hom)
  change HasHomotopyInverse (classifyingMap (secondTranslation T ⋙ fiberModel I))
  rw [classifyingMap_comp]
  exact homotopyInverse_comp _ _ (secondTranslation_hasHomotopyInverse T)
    (fiberModel_hasHomotopyInverse I)

end TwiceStabilized

end RealizedPadding

section Contracts

open Specs.ExtensionBase Specs.SecondStabilization.TwiceStabilized

variable {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
variable {A : ExactStructureData E} {C : E}

theorem stabilizedArrow_ext_spec : StabilizedArrowExt.{u,v} :=
  fun {_} _ _ _ {_ _ _ _ _ _} => stabilizedArrow_ext

theorem stabilizedArrow_exists_spec : StabilizedArrowExists.{u,v} :=
  fun {_} _ _ _ {_ _ _ _} => stabilizedArrow_exists

theorem combiningFunctors : CombiningFunctors.{u,v} := by
  intro E _ _ _ A C
  refine ⟨addExtension A C, TwiceStabilized.combineExtensions, fun _ => rfl,
    fun _ => rfl, ?_, ?_, ?_⟩
  · intros
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl
  · intro X Y f
    simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using
      TwiceStabilized.combineExtensions_coordinates f
  · intro X Y f
    simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using
      TwiceStabilized.combineExtensions_extension f

namespace TwiceStabilized

theorem exists_cocartesian_spec : StronglyCofibered.{u,v} :=
  fun {_} _ _ _ {_ _} => exists_cocartesian

theorem fiberModel_equivalence_spec : FiberModelEquivalence.{u,v} :=
  fun {_} _ _ _ {_ _} => fiberModel_equivalence

theorem extensionTransport_cocartesian_spec : ExtensionTransportCocartesian.{u,v} :=
  fun {_} _ _ _ {_ _ _ _} => extensionTransport_cocartesian

end TwiceStabilized

end Contracts

abbrev extensionKernel := @Specs.SecondStabilization.extensionKernel
abbrev kernelCoordinates := @Specs.SecondStabilization.kernelCoordinates
abbrev TwiceStabilized := @Specs.SecondStabilization.TwiceStabilized

namespace TwiceStabilized

abbrev Hom := @Specs.SecondStabilization.TwiceStabilized.Hom
abbrev Rep := @Specs.SecondStabilization.TwiceStabilized.Rep
abbrev coordinates := @Specs.SecondStabilization.TwiceStabilized.coordinates
abbrev toExtensions := @Specs.SecondStabilization.TwiceStabilized.toExtensions
abbrev toAddition := @Specs.SecondStabilization.TwiceStabilized.toAddition
abbrev toFractions := @Specs.SecondStabilization.TwiceStabilized.toFractions
abbrev fiberModel := @Specs.SecondStabilization.TwiceStabilized.fiberModel
abbrev fiberModelTotal := @Specs.SecondStabilization.TwiceStabilized.fiberModelTotal
abbrev paddedFiber := @Specs.SecondStabilization.TwiceStabilized.paddedFiber
abbrev paddedFiberTotal := @Specs.SecondStabilization.TwiceStabilized.paddedFiberTotal
abbrev extensionTransport := @Specs.SecondStabilization.TwiceStabilized.extensionTransport

section Composition

open Specs.ExtensionBase

variable {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
variable {A : ExactStructureData E} {C : E} {X Y Z : TwiceStabilized A C}

/-- Compose the two witnesses separately and interchange the middle two summands
before composing the inside legs. -/
def composeRepresentatives (r : Rep X Y) (s : Rep Y Z) : Rep X Z :=
  ⟨Slots.compRep r.outside s.outside, r.extension.comp s.extension,
    biprod.mapIso (middleIso s.outside.summand r.outside.summand
      s.extension.summand r.extension.summand) (Iso.refl _) ≪≫
      biprod.associator _ _ _ ≪≫ biprod.mapIso (Iso.refl _) r.inside ≪≫ s.inside⟩

theorem arrow_comp_rep (r : Rep X Y) (s : Rep Y Z) :
    r.arrow ≫ s.arrow = (composeRepresentatives r s).arrow := by
  apply Specs.SecondStabilization.TwiceStabilized.Hom.ext
  · rfl
  · rfl
  · apply Slots.arrow_eq_iff.mpr
    refine ⟨(middleIso _ _ _ _).symm, fun b => ?_⟩
    cases b
    · have kernelComp :
          Fixed.Hom.left (r.extension.comp s.extension).leg =
            biprod.associator _ _ _ ≪≫
              biprod.mapIso (Iso.refl _) (Fixed.Hom.left r.extension.leg) ≪≫
              Fixed.Hom.left s.extension.leg := rfl
      simp only [composeRepresentatives, Slots.compRep, sumRep, combine, kernelRep,
        kernelComp, Iso.trans_hom, Iso.symm_hom, biprod.mapIso_hom, Iso.refl_hom]
      repeat' apply biprod.hom_ext'
      all_goals simp [middleIso, middleHom, assoc_as_desc, Category.assoc,
        -biprod.associator_hom]
    · let m := middleIso s.outside.summand r.outside.summand
        s.extension.summand r.extension.summand
      let k := (biprod.associator (s.outside.summand ⊞ s.extension.summand)
        (r.outside.summand ⊞ r.extension.summand) X.inside).hom ≫
          biprod.map (𝟙 _) r.inside.hom ≫ s.inside.hom
      change biprod.map m.inv (𝟙 X.inside) ≫ biprod.map m.hom (𝟙 X.inside) ≫ k = k
      simp only [Slots.map_comp_map_assoc, Iso.inv_hom_id, Category.id_comp, Slots.map_id_id]

end Composition

end TwiceStabilized

end KTheoryFoundations.SecondStabilization
