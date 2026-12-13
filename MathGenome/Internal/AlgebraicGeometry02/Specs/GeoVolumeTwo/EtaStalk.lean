import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaBasis
import Mathlib.CategoryTheory.Sites.Point.Skyscraper
import Mathlib.CategoryTheory.Functor.ReflectsIso.Exact
import Mathlib.Algebra.Category.ModuleCat.AB

open AlgebraicGeometry CategoryTheory Limits GeoVolumeTwo.Etale
universe v u
noncomputable section
namespace Specs.GeoVolumeTwo.EtaStalk
set_option maxHeartbeats 800000

def fiberSet : Prop := ∀ (X : Scheme.{u}) (Ω : Type u) [Field Ω] [IsSepClosed Ω] (s : Point X Ω),
  Nonempty (presheafToSheaf X.smallEtaleTopology (Type u) ⋙ stalkSet s ≅
    (Scheme.pointSmallEtale s).presheafFiber) ∧
  PreservesFiniteLimits (stalkSet s) ∧ PreservesColimitsOfSize.{v,v} (stalkSet s)

def isoSetFamily : Prop := ∀ (X : Scheme.{u}) {ι : Type v} (Ω : ι → Type u)
    [∀ i, Field (Ω i)] [∀ i, IsSepClosed (Ω i)]
    (s : ∀ i, Point X (Ω i)), (⋃ i, Set.range (s i)) = Set.univ →
  ∀ {F G : SetSheaf X} (f : F ⟶ G),
  IsIso f ↔ ∀ i, IsIso ((stalkSet (s i)).map f)

def isoSet : Prop := ∀ (X : Scheme.{u}) {F G : SetSheaf X} (f : F ⟶ G),
  IsIso f ↔ ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (s : Point X Ω), IsIso ((stalkSet s).map f)

def fiberAb : Prop := ∀ (X : Scheme.{u}) (Ω : Type u) [Field Ω] [IsSepClosed Ω] (s : Point X Ω),
  Nonempty (presheafToSheaf X.smallEtaleTopology (AddCommGrpCat.{u}) ⋙ stalkAb s ≅
    (Scheme.pointSmallEtale s).presheafFiber) ∧
  PreservesFiniteLimits (stalkAb s) ∧ PreservesColimitsOfSize.{v,v} (stalkAb s)

def isoAbFamily : Prop := ∀ (X : Scheme.{u}) {ι : Type v} (Ω : ι → Type u)
    [∀ i, Field (Ω i)] [∀ i, IsSepClosed (Ω i)]
    (s : ∀ i, Point X (Ω i)), (⋃ i, Set.range (s i)) = Set.univ →
  ∀ {F G : AbSheaf X} (f : F ⟶ G),
  IsIso f ↔ ∀ i, IsIso ((stalkAb (s i)).map f)

def exactAbFamily : Prop := ∀ (X : Scheme.{u}) {ι : Type v} (Ω : ι → Type u)
    [∀ i, Field (Ω i)] [∀ i, IsSepClosed (Ω i)]
    (s : ∀ i, Point X (Ω i)), (⋃ i, Set.range (s i)) = Set.univ →
  ∀ (K : ShortComplex (AbSheaf X)),
  K.Exact ↔ ∀ i, (K.map (stalkAb (s i))).Exact

def isoAb : Prop := ∀ (X : Scheme.{u}) {F G : AbSheaf X} (f : F ⟶ G),
  IsIso f ↔ ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (s : Point X Ω), IsIso ((stalkAb s).map f)

def exactAb : Prop := ∀ (X : Scheme.{u}) (K : ShortComplex (AbSheaf X)),
  K.Exact ↔ ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (s : Point X Ω), (K.map (stalkAb s)).Exact

def freeAbFiber : Prop := ∀ (X : Scheme.{u}) (Ω : Type u) [Field Ω] [IsSepClosed Ω] (s : Point X Ω) (U : X.Etale),
  Nonempty ((stalkAb s).obj (freeAb U) ≅
    (AddCommGrpCat.free).obj ((Scheme.pointSmallEtale s).fiber.obj U))

def fiberMod : Prop := ∀ (X : Scheme.{u}) (R : Type u) [CommRing R] (Ω : Type u) [Field Ω] [IsSepClosed Ω] (s : Point X Ω),
  Nonempty (presheafToSheaf X.smallEtaleTopology (ModuleCat.{u} R) ⋙ stalkMod s R ≅
    (Scheme.pointSmallEtale s).presheafFiber) ∧
  PreservesFiniteLimits (stalkMod s R) ∧ PreservesColimitsOfSize.{v,v} (stalkMod s R)

def isoModFamily : Prop := ∀ (X : Scheme.{u}) (R : Type u) [CommRing R] {ι : Type v} (Ω : ι → Type u)
    [∀ i, Field (Ω i)] [∀ i, IsSepClosed (Ω i)]
    (s : ∀ i, Point X (Ω i)), (⋃ i, Set.range (s i)) = Set.univ →
  ∀ {F G : ModSheaf X R} (f : F ⟶ G),
  IsIso f ↔ ∀ i, IsIso ((stalkMod (s i) R).map f)

def exactModFamily : Prop := ∀ (X : Scheme.{u}) (R : Type u) [CommRing R] {ι : Type v} (Ω : ι → Type u)
    [∀ i, Field (Ω i)] [∀ i, IsSepClosed (Ω i)]
    (s : ∀ i, Point X (Ω i)), (⋃ i, Set.range (s i)) = Set.univ →
  ∀ (K : ShortComplex (ModSheaf X R)),
  K.Exact ↔ ∀ i, (K.map (stalkMod (s i) R)).Exact

def isoMod : Prop := ∀ (X : Scheme.{u}) (R : Type u) [CommRing R] {F G : ModSheaf X R} (f : F ⟶ G),
  IsIso f ↔ ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (s : Point X Ω), IsIso ((stalkMod s R).map f)

def exactMod : Prop := ∀ (X : Scheme.{u}) (R : Type u) [CommRing R] (K : ShortComplex (ModSheaf X R)),
  K.Exact ↔ ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (s : Point X Ω), (K.map (stalkMod s R)).Exact

def freeModFiber : Prop := ∀ (X : Scheme.{u}) (R : Type u) [CommRing R] (Ω : Type u) [Field Ω] [IsSepClosed Ω] (s : Point X Ω) (U : X.Etale),
  Nonempty ((stalkMod s R).obj (free R U) ≅
    (ModuleCat.free R).obj ((Scheme.pointSmallEtale s).fiber.obj U))

end Specs.GeoVolumeTwo.EtaStalk
