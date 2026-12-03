import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Exact.StabilizedExtensionBase

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

universe u v w

noncomputable section

namespace KTheoryFoundations.Specs.SecondStabilization

open C07 MarkedIntervals ExtensionBase
open Action.Stabilized
open CategoryTheory.Functor

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts
set_option backward.isDefEq.respectTransparency false

variable {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
variable {A : ExactStructureData E} {C : E}

abbrev kernelRep {I J : Extensions A C} (f : Representative I J) :
    Slots.Rep (single I.fixed.kernel) (single J.fixed.kernel) :=
  ⟨f.summand, fun _ => Fixed.Hom.left f.leg⟩

private theorem kernelRep_related {I J : Extensions A C} {f g : Representative I J}
    (h : f.Related g) : Slots.Related (kernelRep f) (kernelRep g) := by
  obtain ⟨e, he⟩ := h
  exact ⟨e, fun _ => congrArg (fun k => (Fixed.Hom.left k).hom) he⟩

/-- Remember the kernel isomorphism and the common summand of each extension arrow. -/
def extensionKernel (A : ExactStructureData E) (C : E) : Extensions A C ⥤ Addition E where
  obj I := single I.fixed.kernel
  map := Quotient.map kernelRep (fun _ _ h => kernelRep_related h)
  map_id I := by
    apply congrArg Slots.arrow
    apply Slots.rep_mk_eq
    intro b
    change leftUnit I.fixed.kernel = leftUnit I.fixed.kernel ≪≫ Iso.refl _
    simp
  map_comp f g := Quotient.inductionOn₂ f g (fun _ _ => rfl)

/-- Coordinates of a stabilized extension, with its kernel in the first slot. -/
def kernelCoordinates (A : ExactStructureData E) (C : E) : StabilizedFixed A C ⥤ Fractions E where
  obj X := pair X.interval.kernel X.denominator
  map {X Y} := Quotient.map
    (fun (f : Rep (Fixed.action A C) X Y) =>
      (⟨f.summand, fun b => match b with
        | false => Fixed.Hom.left f.leg
        | true => f.base⟩ : Slots.Rep (pair X.interval.kernel X.denominator)
          (pair Y.interval.kernel Y.denominator))) (by
    intro f g h
    obtain ⟨e, hb, hl⟩ := h
    refine ⟨e, fun b => ?_⟩
    cases b
    · exact congrArg (fun k => (Fixed.Hom.left k).hom) hl
    · exact hb)
  map_id X := by
    apply congrArg Slots.arrow
    apply Slots.rep_mk_eq
    intro b
    cases b
    · change leftUnit X.interval.kernel = leftUnit X.interval.kernel ≪≫ Iso.refl _
      simp
    · change leftUnit X.denominator = leftUnit X.denominator ≪≫ Iso.refl _
      simp
  map_comp f g := by
    induction f, g using Quotient.inductionOn₂ with
    | _ f g =>
      apply congrArg Slots.arrow
      apply Slots.rep_mk_eq
      intro b
      cases b <;> rfl


variable {ι : Type w}

private theorem sum_identity (X Y : Slots E ι) :
    sumMap (𝟙 X) (𝟙 Y) = 𝟙 (sumObj X Y) := by
  apply Slots.arrow_eq_iff.mpr
  refine ⟨leftUnit (0 : E), fun b => ?_⟩
  simp only [Slots.isoRep, Iso.trans_hom, Iso.refl_hom, Category.comp_id, leftUnit_hom]
  apply biprod.hom_ext' <;> apply biprod.hom_ext' <;>
    simp [middleIso, middleHom]

private theorem sum_composite {X X' X'' Y Y' Y'' : Slots E ι}
    (f : X ⟶ X') (g : Y ⟶ Y') (f' : X' ⟶ X'') (g' : Y' ⟶ Y'') :
    sumMap f g ≫ sumMap f' g' = sumMap (f ≫ f') (g ≫ g') := by
  refine Quotient.inductionOn₂ f g fun a b => ?_
  refine Quotient.inductionOn₂ f' g' fun c d => ?_
  apply Slots.arrow_eq_iff.mpr
  refine ⟨middleIso _ _ _ _, fun i => ?_⟩
  change _ ≫ ((sumRep (Slots.compRep a c) (Slots.compRep b d)).leg i).hom =
    ((Slots.compRep (sumRep a b) (sumRep c d)).leg i).hom
  simp only [sumRep, Slots.compRep, Iso.trans_hom, biprod.mapIso_hom, Iso.refl_hom]
  repeat' apply biprod.hom_ext'
  all_goals simp [middleIso, middleHom, assoc_as_desc, Category.assoc,
    -biprod.associator_hom]

section Total

variable (A C)
/-- An outside denominator, an inside denominator, and an extension.
The common summands for the first and third coordinates both act on the second. -/
structure TwiceStabilized where
  outside : E
  inside : E
  extension : Extensions A C

namespace TwiceStabilized

variable {A C}

def coordinates (X : TwiceStabilized A C) : Fractions E :=
  pair (X.outside ⊞ X.extension.fixed.kernel) X.inside

variable {X Y Z : TwiceStabilized A C}

@[ext] structure Hom (X Y : TwiceStabilized A C) where
  outside : single X.outside ⟶ single Y.outside
  extension : X.extension ⟶ Y.extension
  coordinates : X.coordinates ⟶ Y.coordinates
  over : denominator.map coordinates = sumMap outside ((extensionKernel A C).map extension)

instance : Category (TwiceStabilized A C) where
  Hom := Hom
  id X := ⟨𝟙 _, 𝟙 _, 𝟙 _, by
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, sum_identity]
    rfl⟩
  comp f g := ⟨f.outside ≫ g.outside, f.extension ≫ g.extension, f.coordinates ≫ g.coordinates, by
    rw [CategoryTheory.Functor.map_comp, f.over, g.over, CategoryTheory.Functor.map_comp, sum_composite]⟩
  id_comp f := Hom.ext (Category.id_comp _) (Category.id_comp _) (Category.id_comp _)
  comp_id f := Hom.ext (Category.comp_id _) (Category.comp_id _) (Category.comp_id _)
  assoc f g k := Hom.ext (Category.assoc _ _ _) (Category.assoc _ _ _) (Category.assoc _ _ _)

def toExtensions : TwiceStabilized A C ⥤ Extensions A C where
  obj X := X.extension
  map f := Hom.extension f

def toAddition : TwiceStabilized A C ⥤ Addition E where
  obj X := single X.outside
  map f := Hom.outside f

def toFractions : TwiceStabilized A C ⥤ Fractions E where
  obj := coordinates
  map f := Hom.coordinates f

private theorem sumMap_denominator {W X Y Z : Fractions E} (f : W ⟶ X) (g : Y ⟶ Z) :
    denominator.map (sumMap f g) = sumMap (denominator.map f) (denominator.map g) :=
  Quotient.inductionOn₂ f g (fun _ _ => rfl)

abbrev paddedObj (I : Extensions A C) (T : E) (X : Fractions E) : TwiceStabilized A C :=
  ⟨X.obj false, X.obj true ⊞ T, I⟩

def paddedCoordinates (I : Extensions A C) (T : E) (X : Fractions E) :
    (paddedObj I T X).coordinates ≅ sumObj X (Specs.C07.pair I.fixed.kernel T) :=
  Slots.slotIso (fun b => by cases b <;> exact Iso.refl _)

@[simp] private theorem paddedCoordinates_hom_base (I : Extensions A C) (T : E) (X : Fractions E) :
    denominator.map (paddedCoordinates I T X).hom = 𝟙 _ := rfl

@[simp] private theorem paddedCoordinates_inv_base (I : Extensions A C) (T : E) (X : Fractions E) :
    denominator.map (paddedCoordinates I T X).inv = 𝟙 _ := rfl

def paddedFiberTotal (I : Extensions A C) (T : E) : Fractions E ⥤ TwiceStabilized A C where
  obj := paddedObj I T
  map {X Y} f := ⟨denominator.map f, 𝟙 I,
    (paddedCoordinates I T X).hom ≫ sumMap f (𝟙 (Specs.C07.pair I.fixed.kernel T)) ≫
      (paddedCoordinates I T Y).inv, by
    simp only [CategoryTheory.Functor.map_comp, paddedCoordinates_hom_base, paddedCoordinates_inv_base,
      Category.id_comp, Category.comp_id, sumMap_denominator, CategoryTheory.Functor.map_id]
    rfl⟩
  map_id X := by
    apply Hom.ext
    · exact denominator.map_id X
    · rfl
    · change _ ≫ sumMap (𝟙 X) (𝟙 _) ≫ _ = _
      rw [sum_identity, Category.id_comp, Iso.hom_inv_id]
      rfl
  map_comp {X Y Z} f g := by
    apply Hom.ext
    · exact denominator.map_comp f g
    · exact (Category.id_comp _).symm
    · change _ ≫ sumMap (f ≫ g) (𝟙 _) ≫ _ = (_ ≫ sumMap f (𝟙 _) ≫ _) ≫ (_ ≫ sumMap g (𝟙 _) ≫ _)
      have hs := (sum_composite f (𝟙 (Specs.C07.pair I.fixed.kernel T)) g
        (𝟙 (Specs.C07.pair I.fixed.kernel T))).symm
      rw [Category.id_comp] at hs
      rw [hs]
      simp

abbrev fiberModelTotal (I : Extensions A C) : Fractions E ⥤ TwiceStabilized A C :=
  paddedFiberTotal I 0

theorem fiberModelTotal_over (I : Extensions A C) :
    fiberModelTotal I ⋙ toExtensions = (CategoryTheory.Functor.const _).obj I :=
  CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => by
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl)

/-- The strict fiber has one outside and one inside slot with a common addition. -/
def fiberModel (I : Extensions A C) : Fractions E ⥤ toExtensions.Fiber I :=
  Fiber.inducedFunctor (fiberModelTotal_over I)


theorem paddedFiberTotal_over (I : Extensions A C) (T : E) :
    paddedFiberTotal I T ⋙ toExtensions = (Functor.const _).obj I :=
  CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => by
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl)

/-- The strict-fiber model padded on the inside by T. -/
def paddedFiber (I : Extensions A C) (T : E) : Fractions E ⥤ toExtensions.Fiber I :=
  Fiber.inducedFunctor (paddedFiberTotal_over I T)

def transportCoordinates {I J : Extensions A C} (g : Representative I J) :
    Specs.C07.pair I.fixed.kernel (0 : E) ⟶ Specs.C07.pair J.fixed.kernel g.summand :=
  Slots.arrow ⟨g.summand, fun b => match b with
    | false => Fixed.Hom.left g.leg
    | true => rightUnit g.summand⟩


/-- Extending the inside slot is a natural family of lifts of an extension arrow. -/
def extensionTransport {I J : Extensions A C} (g : Representative I J) :
    fiberModelTotal I ⟶ paddedFiberTotal J g.summand where
  app X := ⟨𝟙 _, g.arrow,
    (paddedCoordinates I 0 X).hom ≫ sumMap (𝟙 X) (transportCoordinates g) ≫
      (paddedCoordinates J g.summand X).inv, by
    simp only [CategoryTheory.Functor.map_comp, sumMap_denominator, paddedCoordinates_hom_base,
      paddedCoordinates_inv_base, Category.comp_id, CategoryTheory.Functor.map_id]
    change 𝟙 _ ≫ sumMap (𝟙 (single (X.obj false))) (Slots.arrow (kernelRep g)) =
      sumMap (𝟙 (single (X.obj false))) (Slots.arrow (kernelRep g))
    exact Category.id_comp _⟩
  naturality {X Y} f := by
    apply Hom.ext
    · change denominator.map f ≫ 𝟙 _ = 𝟙 _ ≫ denominator.map f
      simp
    · change 𝟙 _ ≫ g.arrow = g.arrow ≫ 𝟙 _
      simp
    · change (_ ≫ sumMap f (𝟙 _) ≫ _) ≫
          (_ ≫ sumMap (𝟙 Y) (transportCoordinates g) ≫ _) =
        (_ ≫ sumMap (𝟙 X) (transportCoordinates g) ≫ _) ≫ (_ ≫ sumMap f (𝟙 _) ≫ _)
      have h₁ := sum_composite f (𝟙 _) (𝟙 Y) (transportCoordinates g)
      have h₂ := sum_composite (𝟙 X) (transportCoordinates g) f (𝟙 _)
      simp only [Category.id_comp, Category.comp_id] at h₁ h₂
      simp [Category.assoc, reassoc_of% h₁, reassoc_of% h₂]

def paddedMap {I : Extensions A C} (T : E) {X Y : Fractions E} (r : Slots.Rep X Y) :
    (paddedObj I T X).coordinates ⟶ (paddedObj I T Y).coordinates :=
  (paddedCoordinates I T X).hom ≫
    Slots.arrow (sumRep r (Slots.isoRep
      (X := pair I.fixed.kernel T) (fun _ => Iso.refl _))) ≫
    (paddedCoordinates I T Y).inv

end TwiceStabilized
end Total

open TwiceStabilized

def addExtensionRep {P Q : Addition E} (f : Slots.Rep P Q)
    {I J : Extensions A C} (g : Representative I J) :
    Representative (Fixed.add (P.obj ()) I.fixed) (Fixed.add (Q.obj ()) J.fixed) where
  summand := f.summand ⊞ g.summand
  leg :=
    ⟨C07.middleIso _ _ _ _ ≪≫ biprod.mapIso (f.leg ()) (Fixed.Hom.left g.leg),
      C07.middleIso _ _ _ _ ≪≫ biprod.mapIso (f.leg ()) (Fixed.Hom.right g.leg),
      by
        simp only [Iso.trans_hom, biprod.mapIso_hom]
        change ((C07.middleIso _ _ _ _).hom ≫
            biprod.map (f.leg ()).hom (Fixed.Hom.left g.leg).hom) ≫ biprod.map (𝟙 _) J.fixed.inclusion =
          biprod.map (𝟙 _) (biprod.map (𝟙 _) I.fixed.inclusion) ≫
            ((C07.middleIso _ _ _ _).hom ≫
              biprod.map (f.leg ()).hom (Fixed.Hom.right g.leg).hom)
        apply biprod.hom_ext' <;> apply biprod.hom_ext' <;>
          simp [C07.middleIso, middleHom, Category.assoc, reassoc_of% (Fixed.Hom.comm g.leg),
            Fixed.add],
      by
        change ((C07.middleIso _ _ _ _).hom ≫
          biprod.map (f.leg ()).hom (Fixed.Hom.right g.leg).hom) ≫ biprod.snd ≫ J.fixed.projection =
          biprod.snd ≫ biprod.snd ≫ I.fixed.projection
        apply biprod.hom_ext' <;> apply biprod.hom_ext' <;>
          simp [C07.middleIso, middleHom, Category.assoc, Fixed.Hom.over g.leg, Fixed.add]⟩

namespace TwiceStabilized

variable {X Y : TwiceStabilized A C}

/-- Two common summands, one for the outside slot and one for the extension.
Both are added to the inside slot. -/
structure Rep (X Y : TwiceStabilized A C) where
  outside : Slots.Rep (single X.outside) (single Y.outside)
  extension : Representative X.extension Y.extension
  inside : (outside.summand ⊞ extension.summand) ⊞ X.inside ≅ Y.inside

abbrev Rep.arrow (r : Rep X Y) : X ⟶ Y :=
  ⟨Slots.arrow r.outside, r.extension.arrow,
    Slots.arrow (combine (sumRep r.outside (kernelRep r.extension)) r.inside), rfl⟩

/-- Changing either summand changes the inside coordinate by their biproduct. -/
def Rep.Related (r s : Rep X Y) : Prop :=
  ∃ (e : r.outside.summand ≅ s.outside.summand)
    (d : r.extension.summand ≅ s.extension.summand),
    biprod.map e.hom (𝟙 X.outside) ≫ (s.outside.leg ()).hom = (r.outside.leg ()).hom ∧
    Fixed.addMap d (𝟙 X.extension.fixed) ≫ s.extension.leg = r.extension.leg ∧
    biprod.map (biprod.map e.hom d.hom) (𝟙 X.inside) ≫ s.inside.hom = r.inside.hom

end TwiceStabilized

section Contract

set_option linter.checkUnivs false

def ExtensionKernelType := type_of% (@extensionKernel)
def KernelCoordinatesType := type_of% (@kernelCoordinates)
def TwiceStabilizedType := type_of% (@TwiceStabilized)
abbrev twiceStabilizedValue : TwiceStabilizedType := @TwiceStabilized
def CoordinatesType := type_of% (@TwiceStabilized.coordinates)
def ToExtensionsType := type_of% (@toExtensions)
def ToAdditionType := type_of% (@toAddition)
def ToFractionsType := type_of% (@toFractions)
def FiberModelType := type_of% (@fiberModel)
def FiberModelTotalType := type_of% (@fiberModelTotal)
def PaddedFiberType := type_of% (@paddedFiber)
def PaddedFiberTotalType := type_of% (@paddedFiberTotal)
def ExtensionTransportType := type_of% (@extensionTransport)

def ForgetDenominatorLift : Prop :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    {A : ExactStructureData E} {C : E}
    (X : StabilizedFixed A C) {J : Extensions A C} (f : Representative X.interval J),
    let Y : StabilizedFixed A C := ⟨f.summand ⊞ X.denominator, J⟩
    (forgetDenominator A C).IsStronglyCocartesian f.arrow
      (represented (Y := Y) ⟨f.summand, Iso.refl _, f.leg⟩)

def StabilizedArrowExt : Prop :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    {A : ExactStructureData E} {C : E} {X Y : StabilizedFixed A C} {a b : X ⟶ Y},
    (forgetDenominator A C).map a = (forgetDenominator A C).map b →
    (kernelCoordinates A C).map a = (kernelCoordinates A C).map b → a = b

def StabilizedArrowExists : Prop :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    {A : ExactStructureData E} {C : E} {X Y : StabilizedFixed A C}
    (a : (kernelCoordinates A C).obj X ⟶ (kernelCoordinates A C).obj Y)
    (b : (forgetDenominator A C).obj X ⟶ (forgetDenominator A C).obj Y),
    denominator.map a = (extensionKernel A C).map b →
    ∃ k : X ⟶ Y, (kernelCoordinates A C).map k = a ∧ (forgetDenominator A C).map k = b

def RepresentativeSurjectivity : Prop :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    {A : ExactStructureData E} {C : E} {X Y : TwiceStabilized A C} (f : X ⟶ Y),
    ∃ r : TwiceStabilized.Rep X Y, r.arrow = f

def RepresentativeEquality : Prop :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    {A : ExactStructureData E} {C : E} {X Y : TwiceStabilized A C} (r s : TwiceStabilized.Rep X Y),
    r.arrow = s.arrow ↔ r.Related s

def StronglyCofibered : Prop :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    {A : ExactStructureData E} {C : E} (X : TwiceStabilized A C) (J : Extensions A C) (g : X.extension ⟶ J),
    ∃ (Y : TwiceStabilized A C) (f : X ⟶ Y), toExtensions.IsStronglyCocartesian g f

def FiberModelEquivalence : Prop :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    {A : ExactStructureData E} {C : E} (I : Extensions A C), (fiberModel I).IsEquivalence

def ExtensionTransportCocartesian : Prop :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    {A : ExactStructureData E} {C : E} {I J : Extensions A C} (g : Representative I J) (X : Fractions E),
    toExtensions.IsStronglyCocartesian g.arrow ((extensionTransport g).app X)

def PaddedFiberEquivalence : Prop :=
  ∀ {E : Type u} [SmallCategory E] [Preadditive E] [HasFiniteBiproducts E]
    {A : ExactStructureData E} {C : E} (I : Extensions A C) (T : E), P202Specs.Topology.HasHomotopyInverse
    (TopologyModelSpec.classifyingSpace.map (paddedFiber I T).toCatHom).hom

/-- Changing the padding corresponds to translation in the inside slot. -/
def PaddedFiberTranslation : Prop :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    {A : ExactStructureData E} {C : E} (I : Extensions A C) (T : E),
    Nonempty (paddedFiber I T ≅ secondTranslation T ⋙ fiberModel I)

def FiberMapRepresentative : Prop :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    {A : ExactStructureData E} {C : E} (I : Extensions A C) (T : E) {X Y : Fractions E} (r : Slots.Rep X Y),
    let f := (paddedFiberTotal I T).map (Slots.arrow r)
    Hom.outside f = Slots.arrow (baseRep r) ∧
    Hom.extension f = 𝟙 I ∧
    Hom.coordinates f = paddedMap (I := I) T r

/-- Construct addition and combining functors with the actual two witnesses and
the two prescribed projections. The object equalities give the types of the
representative formulas without referring to a candidate implementation. -/
def CombiningFunctors : Prop :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    {A : ExactStructureData E} {C : E},
  ∃ (add : Addition E × Extensions A C ⥤ Extensions A C)
    (combine : TwiceStabilized A C ⥤ StabilizedFixed A C)
    (ha : ∀ X, add.obj X = Fixed.add (X.1.obj ()) X.2.fixed)
    (hc : ∀ X, combine.obj X = ⟨X.inside, Fixed.add X.outside X.extension.fixed⟩),
    (∀ {P Q : Addition E} {I J : Extensions A C}
      (r : Slots.Rep P Q) (s : Representative I J),
      eqToHom (ha (P, I)).symm ≫ add.map (CategoryTheory.Prod.mkHom (Slots.arrow r) s.arrow) ≫
        eqToHom (ha (Q, J)) = (addExtensionRep r s).arrow) ∧
    (∀ {X Y : TwiceStabilized A C} (f : X ⟶ Y),
      (kernelCoordinates A C).map
        (eqToHom (hc X).symm ≫ combine.map f ≫ eqToHom (hc Y)) = f.coordinates) ∧
    (∀ {X Y : TwiceStabilized A C} (f : X ⟶ Y),
      (forgetDenominator A C).map
        (eqToHom (hc X).symm ≫ combine.map f ≫ eqToHom (hc Y)) =
      eqToHom (ha (single X.outside, X.extension)).symm ≫
        add.map (CategoryTheory.Prod.mkHom f.outside f.extension) ≫
        eqToHom (ha (single Y.outside, Y.extension)))

end Contract

end KTheoryFoundations.Specs.SecondStabilization
