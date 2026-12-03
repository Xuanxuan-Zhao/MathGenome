import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Exact.SecondStabilization

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

universe u v d w

noncomputable section

namespace KTheoryFoundations.Specs.StabilizedFiberCombining

open C07 MarkedIntervals ExtensionBase SecondStabilization
open Action.Stabilized

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

variable {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]

section Orbit

variable {D : Type d} [Category.{w} D] (a : Action E D) (I : D)

/-- The denominator is retained and the numerator acts on the fixed object. -/
def orbitObject (X : Fractions E) : a.Objects :=
  ⟨X.obj false, a.add (X.obj true) I⟩

/-- The common witness and its denominator leg stay unchanged. The numerator
leg acts over the identity of the fixed object after reassociating. -/
def orbitRepresentative {X Y : Fractions E} (r : Slots.Rep X Y) :
    Rep a (orbitObject a I X) (orbitObject a I Y) :=
  ⟨r.summand, r.leg false,
    (a.assoc r.summand (X.obj true) I).inv ≫ a.map (r.leg true) (𝟙 I)⟩

def IsOrbit (F : Fractions E ⥤ a.Objects) : Prop :=
  ∃ ho : ∀ X, F.obj X = orbitObject a I X,
    ∀ {X Y : Fractions E} (r : Slots.Rep X Y),
      eqToHom (ho X).symm ≫ F.map (Slots.arrow r) ≫ eqToHom (ho Y) =
        represented (orbitRepresentative a I r)

end Orbit

/-- Interchange the kernel and denominator coordinates and keep the common
summand. -/
abbrev swapSlots : Fractions E ⥤ Fractions E := Slots.restrict Bool.not

variable {A : ExactStructureData E} {C : E}

abbrev IsSplitOrbit (h : IsSplit A) (C : E)
    (F : Fractions E ⥤ StabilizedFixed A C) : Prop :=
  IsOrbit (Fixed.action A C) (unit h C).fixed F

def OrbitExists : Prop :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    {D : Type d} [Category.{w} D] (a : Action E D) (I : D),
    ∃ F : Fractions E ⥤ a.Objects, IsOrbit a I F

def SplitOrbitExists : Prop :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    {A : ExactStructureData E} (h : IsSplit A) (C : E),
    ∃ F : Fractions E ⥤ StabilizedFixed A C, IsSplitOrbit h C F

/-- The addition functor uses the biproduct of its two witnesses. -/
def IsExtensionAddition (add : Addition E × Extensions A C ⥤ Extensions A C) : Prop :=
  ∃ ha : ∀ X, add.obj X = Fixed.add (X.1.obj ()) X.2.fixed,
    ∀ {P Q : Addition E} {I J : Extensions A C}
      (r : Slots.Rep P Q) (s : Representative I J),
      eqToHom (ha (P, I)).symm ≫ add.map (CategoryTheory.Prod.mkHom (Slots.arrow r) s.arrow) ≫
        eqToHom (ha (Q, J)) = (addExtensionRep r s).arrow

/-- Combining keeps the inside denominator, folds the outside object into
the extension, and is determined on arrows by its two projections. -/
def IsCombining (add : Addition E × Extensions A C ⥤ Extensions A C)
    (combine : TwiceStabilized A C ⥤ StabilizedFixed A C) : Prop :=
  ∃ (ha : ∀ X, add.obj X = Fixed.add (X.1.obj ()) X.2.fixed)
    (hc : ∀ X, combine.obj X = ⟨X.inside, Fixed.add X.outside X.extension.fixed⟩),
    (∀ {X Y : TwiceStabilized A C} (f : X ⟶ Y),
      (kernelCoordinates A C).map
        (eqToHom (hc X).symm ≫ combine.map f ≫ eqToHom (hc Y)) = f.coordinates) ∧
    (∀ {X Y : TwiceStabilized A C} (f : X ⟶ Y),
      (forgetDenominator A C).map
        (eqToHom (hc X).symm ≫ combine.map f ≫ eqToHom (hc Y)) =
      eqToHom (ha (single X.outside, X.extension)).symm ≫
        add.map (CategoryTheory.Prod.mkHom f.outside f.extension) ≫
        eqToHom (ha (single Y.outside, Y.extension)))

/-- Insert zero as the outside slot and leave the original denominator and
extension as the inside data. -/
def ZeroInsertionSection : Prop :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    {A : ExactStructureData E} {C : E}
    (add : Addition E × Extensions A C ⥤ Extensions A C)
    (combine : TwiceStabilized A C ⥤ StabilizedFixed A C),
    IsExtensionAddition add → IsCombining add combine →
    ∃ insert : StabilizedFixed A C ⥤ TwiceStabilized A C,
      (∀ X, insert.obj X = ⟨0, X.denominator, X.interval⟩) ∧
      Nonempty (insert ⋙ combine ≅ 𝟭 (StabilizedFixed A C))

/-- The strict fiber at the unit extension becomes the split orbit with the
two fraction slots interchanged. -/
def UnitFiberComparison : Prop :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    {A : ExactStructureData E} (h : IsSplit A) (C : E)
    (add : Addition E × Extensions A C ⥤ Extensions A C)
    (combine : TwiceStabilized A C ⥤ StabilizedFixed A C)
    (F : Fractions E ⥤ StabilizedFixed A C),
    IsExtensionAddition add → IsCombining add combine → IsSplitOrbit h C F →
    Nonempty (TwiceStabilized.fiberModel (unit h C) ⋙
      CategoryTheory.Functor.Fiber.fiberInclusion ⋙ combine ≅ swapSlots ⋙ F)

/-- The kernel of the canonical split extension is its numerator, up to the
right unitor. This identifies the realized composite with the slot swap. -/
def SplitKernelComparison : Prop :=
  ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    {A : ExactStructureData E} (h : IsSplit A) (C : E)
    (F : Fractions E ⥤ StabilizedFixed A C),
    IsSplitOrbit h C F → Nonempty (F ⋙ kernelCoordinates A C ≅ swapSlots)

end KTheoryFoundations.Specs.StabilizedFiberCombining
