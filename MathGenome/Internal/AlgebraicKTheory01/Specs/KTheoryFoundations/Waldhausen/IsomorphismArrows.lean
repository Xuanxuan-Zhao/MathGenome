import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Waldhausen.Category
import Mathlib.CategoryTheory.Comma.Arrow
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-! The category of isomorphism arrows and its strict Waldhausen interfaces. -/

open CategoryTheory

universe u

namespace KTheoryFoundations.Waldhausen.IsomorphismArrowsSpec

open _root_.Specs.KTheoryFoundations.Waldhausen (isExact)

variable {C D : Type u} [Category.{u} C] [Category.{u} D]

/-- The full subcategory of the arrow category on isomorphisms. -/
def isIsomorphism (D : Type u) [Category.{u} D] : ObjectProperty (Arrow D) :=
  fun A => IsIso A.hom

abbrev IsoArrows (D : Type u) [Category.{u} D] :=
  (isIsomorphism D).FullSubcategory

def source : IsoArrows D ⥤ D :=
  (isIsomorphism D).ι ⋙ Arrow.leftFunc

def target : IsoArrows D ⥤ D :=
  (isIsomorphism D).ι ⋙ Arrow.rightFunc

/-- The section sending an object and a morphism to the identity arrow and its square. -/
def identitySection : D ⥤ IsoArrows D where
  obj X := ⟨Arrow.mk (𝟙 X), inferInstanceAs (IsIso (𝟙 X))⟩
  map f := ObjectProperty.homMk (Arrow.homMk f f (by simp))

/-- The lift of a natural isomorphism to the full subcategory of isomorphism arrows. -/
def liftFunctor {F G : C ⥤ D} (e : F ≅ G) : C ⥤ IsoArrows D where
  obj X := ⟨Arrow.mk (e.hom.app X), inferInstanceAs (IsIso (e.hom.app X))⟩
  map f := ObjectProperty.homMk (Arrow.homMk (F.map f) (G.map f) (e.hom.naturality f))

/-- Strictness is equality at the chosen zero, in addition to Waldhausen exactness. -/
def StrictExact (V : WaldhausenStructure C) (W : WaldhausenStructure D) (F : C ⥤ D) : Prop :=
  isExact V W F ∧ F.obj V.zero = W.zero

/-- The structure is detected at the source, with the identity arrow at zero as its zero. -/
structure Model (W : WaldhausenStructure D) where
  structureData : WaldhausenStructure (IsoArrows D)
  zero_eq : structureData.zero = identitySection.obj W.zero
  cofibrations_eq : structureData.cofibrations = W.cofibrations.inverseImage source
  weakEquivalences_eq :
    structureData.weakEquivalences = W.weakEquivalences.inverseImage source
  source_exact : StrictExact structureData W source
  target_exact : StrictExact structureData W target
  section_exact : StrictExact W structureData identitySection

def ModelExists : Prop :=
  ∀ {D : Type u} [Category.{u} D] (W : WaldhausenStructure D), Nonempty (Model W)

def SourceFullyFaithful : Prop :=
  ∀ {D : Type u} [Category.{u} D], Nonempty (source (D := D)).FullyFaithful

def SectionSource : Prop :=
  ∀ {D : Type u} [Category.{u} D], identitySection ⋙ source = 𝟭 D

def SectionTarget : Prop :=
  ∀ {D : Type u} [Category.{u} D], identitySection ⋙ target = 𝟭 D

def SourceSectionIso : Prop :=
  ∀ {D : Type u} [Category.{u} D], Nonempty (source ⋙ identitySection ≅ 𝟭 (IsoArrows D))

def LiftFunctorType :=
  ∀ {C D : Type u} [Category.{u} C] [Category.{u} D] {F G : C ⥤ D},
    (F ≅ G) → (C ⥤ IsoArrows D)

def LiftExact : Prop :=
  ∀ {C D : Type u} [Category.{u} C] [Category.{u} D]
    {V : WaldhausenStructure C} {W : WaldhausenStructure D} (M : Model W)
    {F G : C ⥤ D}, StrictExact V W F → StrictExact V W G →
    ∀ e : F ≅ G, StrictExact V M.structureData (liftFunctor e)

def LiftSource : Prop :=
  ∀ {C D : Type u} [Category.{u} C] [Category.{u} D]
    {F G : C ⥤ D} (e : F ≅ G), liftFunctor e ⋙ source = F

def LiftTarget : Prop :=
  ∀ {C D : Type u} [Category.{u} C] [Category.{u} D]
    {F G : C ⥤ D} (e : F ≅ G), liftFunctor e ⋙ target = G

end KTheoryFoundations.Waldhausen.IsomorphismArrowsSpec
