import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Exact.StabilizedFiberCombining
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.SecondStabilization
import Batteries.Tactic.OpenPrivate

open CategoryTheory
open CategoryTheory.Limits hiding pair
open scoped ZeroObject

universe u v d w

noncomputable section

namespace KTheoryFoundations.StabilizedFiberCombining

open Specs.C07 Specs.MarkedIntervals Specs.ExtensionBase
open Specs.SecondStabilization (addExtensionRep)
open Specs.StabilizedFiberCombining
open Action.Stabilized
open KTheoryFoundations.SecondStabilization
open KTheoryFoundations.SecondStabilization.TwiceStabilized
open CategoryTheory.Functor

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts
set_option backward.isDefEq.respectTransparency false

private theorem functor_eq_of_transported_maps {S T : Type*} [Category S] [Category T]
    {F G : S ⥤ T} (ho : ∀ X, F.obj X = G.obj X)
    (hm : ∀ {X Y} (f : X ⟶ Y),
      eqToHom (ho X).symm ≫ F.map f ≫ eqToHom (ho Y) = G.map f) : F = G := by
  refine CategoryTheory.Functor.ext ho fun X Y f => ?_
  have h := congrArg (fun k => eqToHom (ho X) ≫ k ≫ eqToHom (ho Y).symm) (hm f)
  simpa [Category.assoc] using h

section Orbit
variable {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
variable {D : Type d} [Category.{w} D] (a : Action E D) (I : D)

private abbrev orbitObj := @orbitObject _ _ _ _ _ _ a I

private abbrev orbitRep := @orbitRepresentative _ _ _ _ _ _ a I

private theorem orbit_related {X Y : Fractions E} {f g : Slots.Rep X Y}
    (h : Slots.Related f g) : Related (orbitRep a I f) (orbitRep a I g) := by
  obtain ⟨e, he⟩ := h
  refine ⟨e, he false, ?_⟩
  change a.map e (𝟙 (a.add (X.obj true) I)) ≫
      (a.assoc g.summand (X.obj true) I).inv ≫ a.map (g.leg true) (𝟙 I) =
    (a.assoc f.summand (X.obj true) I).inv ≫ a.map (f.leg true) (𝟙 I)
  have hn : a.map e (𝟙 (a.add (X.obj true) I)) ≫
        (a.assoc g.summand (X.obj true) I).inv =
      (a.assoc f.summand (X.obj true) I).inv ≫
        a.map (biprod.mapIso e (Iso.refl (X.obj true))) (𝟙 I) := by
    rw [Iso.eq_inv_comp, ← Category.assoc, ← a.map_id (X.obj true) I,
      ← a.assoc_natural, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [reassoc_of% hn]
  rw [← a.map_comp, Category.id_comp]
  have heq : biprod.mapIso e (Iso.refl (X.obj true)) ≪≫ g.leg true = f.leg true :=
    Iso.ext (he true)
  rw [heq]

private theorem orbit_id (X : Fractions E) :
    orbitRep a I (Slots.isoRep (fun b => Iso.refl (X.obj b))) = idRep (orbitObj a I X) := by
  change Rep.mk (a := a) (X := orbitObj a I X) (Y := orbitObj a I X)
    0 (leftUnit _ ≪≫ Iso.refl _)
    ((a.assoc 0 (X.obj true) I).inv ≫ a.map (leftUnit _ ≪≫ Iso.refl _) (𝟙 I)) = _
  simp only [Iso.trans_refl]
  unfold idRep
  rw [← a.left_unit, Iso.inv_hom_id_assoc]
  rfl

private theorem orbit_comp {X Y Z : Fractions E} (f : Slots.Rep X Y) (g : Slots.Rep Y Z) :
    orbitRep a I (Slots.compRep f g) = compRep (orbitRep a I f) (orbitRep a I g) := by
  change Rep.mk (a := a) (X := orbitObj a I X) (Y := orbitObj a I Z)
    (g.summand ⊞ f.summand) ((Slots.compRep f g).leg false) _ =
    Rep.mk (a := a) (X := orbitObj a I X) (Y := orbitObj a I Z)
      (g.summand ⊞ f.summand) ((Slots.compRep f g).leg false) _
  congr 1
  change (a.assoc (g.summand ⊞ f.summand) (X.obj true) I).inv ≫
      a.map ((biprod.associator _ _ _) ≪≫ biprod.mapIso (Iso.refl _) (f.leg true) ≪≫ g.leg true)
        (𝟙 I) =
    (a.assoc g.summand f.summand (a.add (X.obj true) I)).hom ≫
      a.map (Iso.refl g.summand)
        ((a.assoc f.summand (X.obj true) I).inv ≫ a.map (f.leg true) (𝟙 I)) ≫
      (a.assoc g.summand (Y.obj true) I).inv ≫ a.map (g.leg true) (𝟙 I)
  have hmap {U V W : E} (e : U ≅ V) (b : V ≅ W) :
      a.map (e ≪≫ b) (𝟙 I) = a.map e (𝟙 I) ≫ a.map b (𝟙 I) := by
    simpa only [Category.id_comp] using a.map_comp e b (𝟙 I) (𝟙 I)
  have hinner {U : E} {J K L : D} (f : J ⟶ K) (g : K ⟶ L) :
      a.map (Iso.refl U) (f ≫ g) = a.map (Iso.refl U) f ≫ a.map (Iso.refl U) g :=
    (a.translate U).map_comp f g
  have hn : a.map (Iso.refl g.summand) (a.map (f.leg true) (𝟙 I)) ≫
      (a.assoc g.summand (Y.obj true) I).inv =
    (a.assoc g.summand (f.summand ⊞ X.obj true) I).inv ≫
      a.map (biprod.mapIso (Iso.refl g.summand) (f.leg true)) (𝟙 I) := by
    rw [Iso.eq_inv_comp, ← Category.assoc, ← a.assoc_natural, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  have hp : (a.assoc (g.summand ⊞ f.summand) (X.obj true) I).inv ≫
      a.map (biprod.associator g.summand f.summand (X.obj true)) (𝟙 I) =
    (a.assoc g.summand f.summand (a.add (X.obj true) I)).hom ≫
      a.map (Iso.refl g.summand) (a.assoc f.summand (X.obj true) I).inv ≫
      (a.assoc g.summand (f.summand ⊞ X.obj true) I).inv := by
    have hh := congrArg (fun k =>
        (a.assoc (g.summand ⊞ f.summand) (X.obj true) I).inv ≫
          a.map (biprod.associator g.summand f.summand (X.obj true)) (𝟙 I) ≫ k ≫
          a.map (Iso.refl g.summand) (a.assoc f.summand (X.obj true) I).inv ≫
          (a.assoc g.summand (f.summand ⊞ X.obj true) I).inv)
        (a.pentagon g.summand f.summand (X.obj true) I)
    have h1 : a.map (biprod.associator g.summand f.summand (X.obj true)) (𝟙 I) ≫
        a.map (biprod.associator g.summand f.summand (X.obj true)).symm (𝟙 I) = 𝟙 _ := by
      rw [← hmap, Iso.self_symm_id, a.map_id]
    have h2 : a.map (Iso.refl g.summand) (a.assoc f.summand (X.obj true) I).hom ≫
        a.map (Iso.refl g.summand) (a.assoc f.summand (X.obj true) I).inv = 𝟙 _ := by
      rw [← hinner, Iso.hom_inv_id, a.map_id]
    simpa only [Category.assoc, reassoc_of% h1, reassoc_of% h2, Category.id_comp,
      Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id] using hh.symm
  simp only [hmap, hinner, Category.assoc, reassoc_of% hn, reassoc_of% hp]

/-- Stabilize the functor that acts on a fixed object by the numerator. -/
def orbit : Fractions E ⥤ a.Objects where
  obj := orbitObj a I
  map := Quotient.map (orbitRep a I) (fun _ _ h => orbit_related a I h)
  map_id X := congrArg represented (orbit_id a I X)
  map_comp f g := Quotient.inductionOn₂ f g fun r s => congrArg represented (orbit_comp a I r s)

theorem orbit_spec : IsOrbit a I (orbit a I) :=
  ⟨fun _ => rfl, fun _ => by simp; rfl⟩

private theorem orbit_unique (F : Fractions E ⥤ a.Objects) (h : IsOrbit a I F) :
    F = orbit a I := by
  obtain ⟨ho, hm⟩ := h
  apply functor_eq_of_transported_maps ho
  intro X Y f
  induction f using Quotient.inductionOn with
  | _ r =>
    exact hm r

end Orbit

section Split
variable {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
variable {A : ExactStructureData E}

/-- The split extension of C with a given numerator as kernel, via the right unitor. -/
def splitExtensions (h : Specs.ExtensionBase.IsSplit A) (C : E) :
    Fractions E ⥤ StabilizedFixed A C :=
  orbit (Fixed.action A C) (Specs.ExtensionBase.unit h C).fixed

theorem splitExtensions_spec (h : Specs.ExtensionBase.IsSplit A) (C : E) :
    IsSplitOrbit h C (splitExtensions h C) :=
  orbit_spec _ _

end Split

theorem orbit_exists : OrbitExists.{u,v,d,w} :=
  fun a I => ⟨orbit a I, orbit_spec a I⟩

theorem splitOrbit_exists : SplitOrbitExists.{u,v} :=
  fun h C => ⟨splitExtensions h C, splitExtensions_spec h C⟩

section Combining

variable {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
variable {A : ExactStructureData E} {C : E}

theorem addExtension_spec :
    IsExtensionAddition (addExtension A C) :=
  ⟨fun _ => rfl, fun _ _ => by simp; rfl⟩

theorem combineExtensions_spec :
    IsCombining (addExtension A C) (combineExtensions (A := A) (C := C)) :=
  ⟨fun _ => rfl, fun _ => rfl,
    fun f => by simp, fun f => by simp⟩

private theorem addExtension_unique (add : Addition E × Extensions A C ⥤ Extensions A C)
    (ha : IsExtensionAddition add) : add = addExtension A C := by
  obtain ⟨ho, hm⟩ := ha
  apply functor_eq_of_transported_maps ho
  rintro X Y ⟨f, g⟩
  induction f, g using Quotient.inductionOn₂ with
  | _ r s =>
    exact hm r s

private theorem combineExtensions_unique (F : TwiceStabilized A C ⥤ StabilizedFixed A C)
    (hF : IsCombining (addExtension A C) F) : F = combineExtensions := by
  obtain ⟨ha, ho, hk, he⟩ := hF
  apply functor_eq_of_transported_maps ho
  intro X Y f
  apply stabilizedArrow_ext
  · simpa only [eqToHom_refl, Category.id_comp, Category.comp_id, combineExtensions_extension]
      using he f
  · rw [combineExtensions_coordinates]
    exact hk f

end Combining

section ZeroInsertion

open StabilizedExtensionBase.Representative (embedding retraction)
open private fromFixed embedding_fromFixed retraction_fromFixed middle_unit
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.StabilizedExtensionBase
open private sum_left_natural from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.StabilizationCategory
open private embedding_addExtensionRep retraction_addExtensionRep
  additionEmbedding_id additionRetraction_id from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.SecondStabilization

variable {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
variable {A : ExactStructureData E} {C : E}

private def fixedToExtensions : Fixed A C ⥤ Extensions A C where
  obj I := I
  map f := (fromFixed f).arrow
  map_id I := by
    apply StabilizedExtensionBase.Representative.ext_middle <;> simp
  map_comp f g := by
    apply StabilizedExtensionBase.Representative.ext_middle <;> simp

private abbrev insertedObj (X : StabilizedFixed A C) : TwiceStabilized A C :=
  ⟨0, X.denominator, X.interval⟩

private def insertedCoordinates (X : StabilizedFixed A C) :
    coordinates (insertedObj X) ≅ (kernelCoordinates A C).obj X :=
  Slots.slotIso (fun b => by
    cases b
    · exact leftUnit X.interval.kernel
    · exact Iso.refl _)

private theorem inserted_over {X Y : StabilizedFixed A C} (f : X ⟶ Y) :
    denominator.map ((insertedCoordinates X).hom ≫ (kernelCoordinates A C).map f ≫
      (insertedCoordinates Y).inv) =
    sumMap (𝟙 (single (0 : E)))
      ((extensionKernel A C).map ((forgetDenominator A C).map f)) := by
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
  have h := sum_left_natural
    ((extensionKernel A C).map ((forgetDenominator A C).map f))
  rw [← cancel_mono (denominator.map (insertedCoordinates Y).hom)]
  rw [Category.assoc, Category.assoc, ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id,
    CategoryTheory.Functor.map_id, Category.comp_id]
  have hk : denominator.map ((kernelCoordinates A C).map f) =
      (extensionKernel A C).map ((forgetDenominator A C).map f) := by
    induction f using Quotient.inductionOn
    rfl
  rw [hk]
  exact h.symm

/-- Insert a zero in the outside slot, transporting the fraction coordinates
by the left unitor on the kernel. -/
def insertZero : StabilizedFixed A C ⥤ TwiceStabilized A C where
  obj := insertedObj
  map {X Y} f := ⟨𝟙 _, (forgetDenominator A C).map f,
    (insertedCoordinates X).hom ≫ (kernelCoordinates A C).map f ≫
      (insertedCoordinates Y).inv, inserted_over f⟩
  map_id X := by
    apply Specs.SecondStabilization.TwiceStabilized.Hom.ext
    · rfl
    · exact (forgetDenominator A C).map_id X
    · change (insertedCoordinates X).hom ≫ (kernelCoordinates A C).map (𝟙 X) ≫
        (insertedCoordinates X).inv = 𝟙 _
      rw [CategoryTheory.Functor.map_id, Category.id_comp, Iso.hom_inv_id]
  map_comp {X Y Z} f g := by
    apply Specs.SecondStabilization.TwiceStabilized.Hom.ext
    · exact (Category.id_comp _).symm
    · exact (forgetDenominator A C).map_comp f g
    · change _ ≫ (kernelCoordinates A C).map (f ≫ g) ≫ _ =
        (_ ≫ (kernelCoordinates A C).map f ≫ (insertedCoordinates Y).inv) ≫
          ((insertedCoordinates Y).hom ≫ (kernelCoordinates A C).map g ≫ _)
      simp only [CategoryTheory.Functor.map_comp, Category.assoc, Iso.inv_hom_id_assoc]

private def extensionLeftUnit (I : Extensions A C) : (addExtension A C).obj (single 0, I) ≅ I :=
  fixedToExtensions.mapIso ((Fixed.action A C).unit I.fixed)

private theorem extensionLeftUnit_natural {I J : Extensions A C} (f : I ⟶ J) :
    (addExtension A C).map (CategoryTheory.Prod.mkHom (𝟙 (single (0 : E))) f) ≫
        (extensionLeftUnit J).hom = (extensionLeftUnit I).hom ≫ f := by
  induction f using Quotient.inductionOn with
  | _ r =>
    let z : Slots.Rep (single (0 : E)) (single (0 : E)) :=
      Slots.isoRep (fun _ => Iso.refl _)
    let left (K : Extensions A C) : Representative ((addExtension A C).obj (single 0, K)) K :=
      fromFixed ((Fixed.action A C).unit K.fixed).hom
    change ((addExtensionRep z r).comp (left J)).arrow = ((left I).comp r).arrow
    apply StabilizedExtensionBase.Representative.ext_middle
    · simp [z, left]
    · simp [z, left, leftUnit_inv]

private def insertZeroIsoApp (X : StabilizedFixed A C) :
    (insertZero ⋙ combineExtensions).obj X ≅ X :=
  coordinateLiftIso (insertedCoordinates X) (extensionLeftUnit X.interval) (by
    apply congrArg Slots.arrow
    apply Slots.rep_mk_eq
    intro i
    cases i
    rfl)

/-- Combining a zero insertion is naturally isomorphic to the identity. -/
def insertZero_combine :
    insertZero (A := A) (C := C) ⋙ combineExtensions ≅ 𝟭 (StabilizedFixed A C) :=
  NatIso.ofComponents insertZeroIsoApp fun {X Y} f => by
    apply stabilizedArrow_ext
    · simp only [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.comp_map,
        CategoryTheory.Functor.id_map, insertZeroIsoApp, coordinateLiftIso,
        coordinateLift_extension, combineExtensions_extension]
      exact extensionLeftUnit_natural ((forgetDenominator A C).map f)
    · simp only [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.comp_map,
        CategoryTheory.Functor.id_map, insertZeroIsoApp, coordinateLiftIso,
        coordinateLift_coordinates, combineExtensions_coordinates]
      change ((insertedCoordinates X).hom ≫ (kernelCoordinates A C).map f ≫
        (insertedCoordinates Y).inv) ≫ (insertedCoordinates Y).hom = _
      simp

theorem zeroInsertion_spec : ZeroInsertionSection.{u,v} := by
  intro E _ _ _ A C add combine ha hc
  cases addExtension_unique add ha
  cases combineExtensions_unique combine hc
  exact ⟨insertZero, fun _ => rfl, ⟨insertZero_combine⟩⟩

end ZeroInsertion

section UnitFiber

open StabilizedExtensionBase.Representative (embedding retraction)
open private additionEmbedding additionRetraction embedding_addExtensionRep
  retraction_addExtensionRep from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.SecondStabilization
open private addZeroLeg from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.SecondStabilization
open Specs.SecondStabilization.TwiceStabilized (paddedObj paddedCoordinates)
open private paddedCoordinates_hom_base from MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Exact.SecondStabilization

variable {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
variable {A : ExactStructureData E} (h : IsSplit A) (C : E)

private abbrev orbitLeg {T U V B : E} (e : T ⊞ U ≅ V) :=
  (biprod.associator T U B).symm ≪≫ biprod.mapIso e (Iso.refl B)

private theorem fixedLeft_inv {I J : Fixed A C} (i : I ≅ J) :
    Fixed.Hom.left i.inv = (Fixed.Hom.left i.hom).symm := by
  apply Iso.ext
  apply (cancel_mono (Fixed.Hom.left i.hom).hom).mp
  have hi := congrArg (fun k : J ⟶ J => (Fixed.Hom.left k).hom) i.inv_hom_id
  change (Fixed.Hom.left i.inv).hom ≫ (Fixed.Hom.left i.hom).hom = 𝟙 _ at hi
  rw [hi, Iso.symm_hom, Iso.inv_hom_id]

private theorem fixedRight_inv {I J : Fixed A C} (i : I ≅ J) :
    Fixed.Hom.right i.inv = (Fixed.Hom.right i.hom).symm := by
  apply Iso.ext
  apply (cancel_mono (Fixed.Hom.right i.hom).hom).mp
  have hi := congrArg (fun k : J ⟶ J => (Fixed.Hom.right k).hom) i.inv_hom_id
  change (Fixed.Hom.right i.inv).hom ≫ (Fixed.Hom.right i.hom).hom = 𝟙 _ at hi
  rw [hi, Iso.symm_hom, Iso.inv_hom_id]

private theorem orbitLeg_rightUnit {T U V : E} (e : T ⊞ U ≅ V) :
    (orbitLeg (B := (0 : E)) e).hom ≫ (rightUnit V).hom =
      biprod.map (𝟙 T) (rightUnit U).hom ≫ e.hom := by
  simp only [orbitLeg, Iso.trans_hom, Iso.symm_hom, biprod.mapIso_hom, Iso.refl_hom,
    rightUnit_hom, Category.assoc, biprod.map_fst]
  apply (cancel_epi (biprod.associator T U (0 : E)).hom).mp
  simp only [Iso.hom_inv_id_assoc]
  have ha : (biprod.associator T U (0 : E)).hom ≫ biprod.map (𝟙 T) biprod.fst =
      biprod.fst := by
    apply biprod.hom_ext <;> simp
  rw [reassoc_of% ha]

private theorem split_kernelMap {X Y : Fractions E} (r : Slots.Rep X Y) :
    (kernelCoordinates A C).map ((splitExtensions h C).map (Slots.arrow r)) =
      Slots.arrow (⟨r.summand, fun b => match b with
        | false => orbitLeg (B := (0 : E)) (r.leg true)
        | true => r.leg false⟩ : Slots.Rep
          (pair (X.obj true ⊞ (0 : E)) (X.obj false))
          (pair (Y.obj true ⊞ (0 : E)) (Y.obj false))) := by
  let I := unit h C
  let a := Fixed.action A C
  let g := orbitRepresentative a I.fixed r
  have hg : Fixed.Hom.left g.leg = orbitLeg (B := (0 : E)) (r.leg true) := by
    change Fixed.Hom.left (a.assoc r.summand (X.obj true) I.fixed).inv ≪≫
      Fixed.Hom.left (a.map (r.leg true) (𝟙 I.fixed)) = _
    rw [fixedLeft_inv]
    rfl
  change Slots.arrow (⟨r.summand, fun b => match b with
    | false => Fixed.Hom.left g.leg
    | true => r.leg false⟩ : Slots.Rep
      (pair (X.obj true ⊞ (0 : E)) (X.obj false))
      (pair (Y.obj true ⊞ (0 : E)) (Y.obj false))) = _
  rw [hg]

private def splitKernelSlot (X : Fractions E) (b : Bool) :
    (pair (X.obj true ⊞ (0 : E)) (X.obj false)).obj b ≅ X.obj (!b) := by
  cases b
  · exact rightUnit (X.obj true)
  · exact Iso.refl _

private def splitKernelApp (X : Fractions E) :
    (splitExtensions h C ⋙ kernelCoordinates A C).obj X ≅ swapSlots.obj X :=
  Slots.slotIso (splitKernelSlot X)

/-- The kernel coordinates of a split extension recover the numerator
and denominator in the opposite order. -/
def splitExtensions_kernelCoordinates :
    splitExtensions h C ⋙ kernelCoordinates A C ≅ (swapSlots : Fractions E ⥤ Fractions E) :=
  NatIso.ofComponents (splitKernelApp h C) fun {X Y} f => by
    induction f using Quotient.inductionOn with
    | _ r =>
      rw [CategoryTheory.Functor.comp_map, split_kernelMap]
      change _ ≫ Slots.isoArrow (splitKernelSlot Y) =
        Slots.isoArrow (splitKernelSlot X) ≫
          Slots.arrow (⟨r.summand, fun b => r.leg (!b)⟩ :
            Slots.Rep ⟨fun b => X.obj (!b)⟩ ⟨fun b => Y.obj (!b)⟩)
      rw [Slots.post_iso, Slots.pre_iso]
      apply congrArg Slots.arrow
      apply Slots.rep_mk_eq
      intro b
      cases b
      · exact Iso.ext (orbitLeg_rightUnit (r.leg true))
      · apply Iso.ext
        simp [splitKernelSlot]
        rfl

theorem splitKernel_spec : SplitKernelComparison.{u,v} := by
  intro E _ _ _ A h C F hF
  cases orbit_unique _ _ F hF
  exact ⟨splitExtensions_kernelCoordinates h C⟩

private theorem unitFiber_addExtension {X Y : Fractions E} (r : Slots.Rep X Y) :
    (addExtension A C).map (CategoryTheory.Prod.mkHom (denominator.map (Slots.arrow r))
      (𝟙 (unit h C))) =
    (forgetDenominator A C).map ((swapSlots ⋙ splitExtensions h C).map (Slots.arrow r)) := by
  let I := unit h C
  let g : Representative (Fixed.add (X.obj false) I.fixed) (Fixed.add (Y.obj false) I.fixed) :=
    ⟨r.summand, ((Fixed.action A C).assoc r.summand (X.obj false) I.fixed).inv ≫
      Fixed.addMap (r.leg false) (𝟙 I.fixed)⟩
  change (addExtensionRep (baseRep r) (Representative.id I)).arrow = g.arrow
  have hg : Fixed.Hom.right g.leg = orbitLeg (B := I.fixed.middle) (r.leg false) := by
    change Fixed.Hom.right ((Fixed.action A C).assoc r.summand (X.obj false) I.fixed).inv ≪≫
      Fixed.Hom.right (Fixed.addMap (r.leg false) (𝟙 I.fixed)) = _
    rw [fixedRight_inv]
    rfl
  apply StabilizedExtensionBase.Representative.ext_middle
  · rw [embedding_addExtensionRep, StabilizedExtensionBase.Representative.embedding_id]
    change biprod.map (biprod.inr ≫ (r.leg false).hom) (𝟙 I.fixed.middle) =
      biprod.inr ≫ (Fixed.Hom.right g.leg).hom
    rw [hg]
    apply biprod.hom_ext' <;>
      simp [orbitLeg, assoc_inv_as_desc, -biprod.associator_inv, Category.assoc]
  · rw [retraction_addExtensionRep, StabilizedExtensionBase.Representative.retraction_id]
    change biprod.map ((r.leg false).inv ≫ biprod.snd) (𝟙 I.fixed.middle) =
      (Fixed.Hom.right g.leg).inv ≫ biprod.snd
    rw [hg]
    have ha : (biprod.associator r.summand (X.obj false) I.fixed.middle).hom ≫
        biprod.snd = biprod.map biprod.snd (𝟙 _) := by
      apply biprod.hom_ext <;> simp
    simp only [orbitLeg, Iso.trans_inv, Iso.symm_inv, biprod.mapIso_inv,
      Iso.refl_inv, Category.assoc]
    erw [ha, Slots.map_comp_map, Category.id_comp]

private def unitFiberSlot {X : Fractions E} (b : Bool) :
    (sumObj X (pair (0 : E) (0 : E))).obj b ≅
      (pair (X.obj false ⊞ (0 : E)) (X.obj true)).obj b := by
  cases b
  · exact Iso.refl _
  · exact rightUnit _

private def unitFiberTotal : Fractions E ⥤ StabilizedFixed A C :=
  fiberModel (unit h C) ⋙ Fiber.fiberInclusion ⋙ combineExtensions

private def unitFiberCoordinates (X : Fractions E) :
    (kernelCoordinates A C).obj ((unitFiberTotal h C).obj X) ≅
      (kernelCoordinates A C).obj ((swapSlots ⋙ splitExtensions h C).obj X) :=
  paddedCoordinates (unit h C) 0 X ≪≫ Slots.slotIso unitFiberSlot

private theorem unitFiberCoordinates_over (X : Fractions E) :
    denominator.map (unitFiberCoordinates h C X).hom =
      (extensionKernel A C).map (𝟙 ((addExtension A C).obj (single (X.obj false), unit h C))) := by
  erw [unitFiberCoordinates, Iso.trans_hom, CategoryTheory.Functor.map_comp,
    paddedCoordinates_hom_base, Category.id_comp, CategoryTheory.Functor.map_id]
  rfl

private theorem unitFiberCoordinates_natural {X Y : Fractions E} (r : Slots.Rep X Y) :
    sumMap (Slots.arrow r) (𝟙 (pair (0 : E) (0 : E))) ≫ Slots.isoArrow unitFiberSlot =
      Slots.isoArrow unitFiberSlot ≫ Slots.arrow (⟨r.summand, fun b => match b with
        | false => orbitLeg (B := (0 : E)) (r.leg false)
        | true => r.leg true⟩ : Slots.Rep
          (pair (X.obj false ⊞ (0 : E)) (X.obj true))
          (pair (Y.obj false ⊞ (0 : E)) (Y.obj true))) := by
  change Slots.arrow (sumRep r (Slots.isoRep (X := pair (0 : E) (0 : E)) fun _ => Iso.refl _)) ≫
    Slots.isoArrow unitFiberSlot = _
  rw [Slots.post_iso, Slots.pre_iso]
  apply Slots.arrow_eq_iff.mpr
  refine ⟨rightUnit r.summand, fun b => ?_⟩
  cases b
  · simp only [sumRep, Slots.isoRep, unitFiberSlot, Iso.trans_refl]
    change biprod.map (rightUnit r.summand).hom (𝟙 (X.obj false ⊞ (0 : E))) ≫
        (biprod.mapIso (Iso.refl r.summand) (Iso.refl (X.obj false ⊞ (0 : E))) ≪≫
          orbitLeg (B := (0 : E)) (r.leg false)).hom =
      (middleIso r.summand 0 (X.obj false) 0 ≪≫
        biprod.mapIso (r.leg false) (leftUnit (0 : E))).hom
    have hi : biprod.mapIso (Iso.refl r.summand) (Iso.refl (X.obj false ⊞ (0 : E))) =
        Iso.refl _ := Iso.ext (Slots.map_id_id _ _)
    rw [hi, Iso.refl_trans]
    apply (cancel_mono (rightUnit (Y.obj false)).hom).mp
    rw [Category.assoc, orbitLeg_rightUnit, Slots.map_comp_map_assoc,
      Category.comp_id, Category.id_comp, addZeroLeg]
    simp
  · have hh := addZeroLeg (r.leg true)
    simp only [sumRep, Slots.isoRep, unitFiberSlot, Iso.trans_refl]
    erw [hh]
    simp

private def unitFiberIsoApp (X : Fractions E) :
    (unitFiberTotal h C).obj X ≅ (swapSlots ⋙ splitExtensions h C).obj X :=
  coordinateLiftIso (unitFiberCoordinates h C X) (Iso.refl _) (unitFiberCoordinates_over h C X)

/-- Combining the strict fiber at the unit gives the split extension after
interchanging the fraction slots. The right unitor removes the inside padding. -/
def unitFiber_combine :
    fiberModel (unit h C) ⋙ Fiber.fiberInclusion ⋙ combineExtensions ≅
      swapSlots ⋙ splitExtensions h C :=
  NatIso.ofComponents (unitFiberIsoApp h C) fun {X Y} f => by
    induction f using Quotient.inductionOn with
    | _ r =>
      apply stabilizedArrow_ext
      · simp only [CategoryTheory.Functor.map_comp, unitFiberIsoApp, coordinateLiftIso,
          coordinateLift_extension, Iso.refl_hom]
        erw [Category.comp_id, Category.id_comp]
        change (forgetDenominator A C).map (combineExtensions.map ((fiberModelTotal (unit h C)).map
          (Slots.arrow r))) = _
        rw [combineExtensions_extension]
        exact unitFiber_addExtension h C r
      · simp only [CategoryTheory.Functor.map_comp, unitFiberIsoApp, coordinateLiftIso,
          coordinateLift_coordinates]
        rw [show (kernelCoordinates A C).map
            ((fiberModel (unit h C) ⋙ Fiber.fiberInclusion ⋙ combineExtensions).map (Slots.arrow r)) =
            ((fiberModelTotal (unit h C)).map (Slots.arrow r)).coordinates
            from combineExtensions_coordinates _]
        change ((paddedCoordinates (unit h C) 0 X).hom ≫
          sumMap (Slots.arrow r) (𝟙 (pair (0 : E) (0 : E))) ≫
          (paddedCoordinates (unit h C) 0 Y).inv) ≫ (unitFiberCoordinates h C Y).hom =
          (unitFiberCoordinates h C X).hom ≫
            (kernelCoordinates A C).map ((swapSlots ⋙ splitExtensions h C).map (Slots.arrow r))
        simp only [unitFiberCoordinates, Iso.trans_hom, Category.assoc, Iso.inv_hom_id_assoc]
        have hs : (kernelCoordinates A C).map ((swapSlots ⋙ splitExtensions h C).map
            (Slots.arrow r)) = Slots.arrow (⟨r.summand, fun b => match b with
              | false => orbitLeg (B := (0 : E)) (r.leg false)
              | true => r.leg true⟩ : Slots.Rep
                (pair (X.obj false ⊞ (0 : E)) (X.obj true))
                (pair (Y.obj false ⊞ (0 : E)) (Y.obj true))) := by
          exact split_kernelMap h C (⟨r.summand, fun b => r.leg (!b)⟩ :
            Slots.Rep (swapSlots.obj X) (swapSlots.obj Y))
        rw [hs]
        exact congrArg ((paddedCoordinates (unit h C) 0 X).hom ≫ ·)
          (unitFiberCoordinates_natural r)

theorem unitFiber_spec : UnitFiberComparison.{u,v} := by
  intro E _ _ _ A h C add combine F ha hc hF
  cases addExtension_unique add ha
  cases combineExtensions_unique combine hc
  cases orbit_unique _ _ F hF
  exact ⟨unitFiber_combine h C⟩

end UnitFiber

section RealizedComparison

open private classifyingMap classifyingMap_comp classifyingMap_id
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization

variable {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]

private def swapTwiceSlot (X : Fractions E) (b : Bool) : X.obj (!(!b)) ≅ X.obj b := by
  cases b <;> exact Iso.refl _

/-- Swapping the two slots twice gives the identity on the fraction category. -/
def swapSlotsInvolution : swapSlots ⋙ swapSlots ≅ 𝟭 (Fractions E) :=
  NatIso.ofComponents (fun X => Slots.slotIso (swapTwiceSlot X)) fun {X Y} f => by
    induction f using Quotient.inductionOn with
    | _ r =>
      change Slots.arrow (⟨r.summand, fun i => r.leg (!(!i))⟩ :
        Slots.Rep ⟨fun i => X.obj (!(!i))⟩ ⟨fun i => Y.obj (!(!i))⟩) ≫
        Slots.isoArrow (swapTwiceSlot Y) = Slots.isoArrow (swapTwiceSlot X) ≫ Slots.arrow r
      rw [Slots.post_iso, Slots.pre_iso]
      apply congrArg Slots.arrow
      apply Slots.rep_mk_eq
      intro b
      cases b <;> apply Iso.ext <;> simp [swapTwiceSlot] <;> rfl

variable {K : Type u} [SmallCategory K] [Preadditive K] [HasFiniteBiproducts K]
variable {A : ExactStructureData K}

/-- On classifying spaces, kernel coordinates followed by the swap are a
homotopy left inverse to the split-extension map. -/
theorem splitExtensions_realized_leftInverse (h : IsSplit A) (C : K) :
    ((classifyingMap (kernelCoordinates A C ⋙ swapSlots)).comp
      (classifyingMap (splitExtensions h C))).Homotopic (ContinuousMap.id _) := by
  let i := isoWhiskerRight (splitExtensions_kernelCoordinates h C) (swapSlots) ≪≫
    (swapSlotsInvolution (E := K))
  have H : (classifyingMap ((splitExtensions h C ⋙ kernelCoordinates A C) ⋙ swapSlots)).Homotopic
      (classifyingMap (𝟭 (Fractions K))) := Topology.classifyingNatTrans i.hom
  rw [classifyingMap_id, classifyingMap_comp, classifyingMap_comp] at H
  rw [← ContinuousMap.comp_assoc] at H
  rw [classifyingMap_comp]
  exact H

end RealizedComparison

end KTheoryFoundations.StabilizedFiberCombining
