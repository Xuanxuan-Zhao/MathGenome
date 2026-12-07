import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.DerivedSheafHomCochains
import Mathlib.CategoryTheory.Triangulated.Opposite.Triangle
import Mathlib.CategoryTheory.Triangulated.Rotate

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open CategoryTheory.Pretriangulated CategoryTheory.Pretriangulated.Opposite
open Specs.SchemeFoundations.DerivedSheafHomCochains
open _root_.SchemeFoundations.LineBundleSpecs (internalHom)

universe u

namespace Specs.SchemeFoundations.DerivedSheafHomCochainConeTriangles

/-- The degree-zero internal Hom laws used in the cone comparison. -/
structure MapLaws (H : InternalMaps.{u}) : Prop where
  map_id {X : Scheme.{u}} (A B : X.Modules) :
    H.map (𝟙 A) (𝟙 B) = 𝟙 (internalHom A B)
  map_comp {X : Scheme.{u}} {A A' A'' B B' B'' : X.Modules}
      (a : A' ⟶ A) (a' : A'' ⟶ A') (b : B ⟶ B') (b' : B' ⟶ B'') :
    H.map a b ≫ H.map a' b' = H.map (a' ≫ a) (b ≫ b')
  map_zero_left {X : Scheme.{u}} {A A' B B' : X.Modules} (b : B ⟶ B') :
    H.map (0 : A' ⟶ A) b = 0
  map_zero_right {X : Scheme.{u}} {A A' B B' : X.Modules} (a : A' ⟶ A) :
    H.map a (0 : B ⟶ B') = 0
  map_neg_left {X : Scheme.{u}} {A A' B B' : X.Modules} (a : A' ⟶ A) (b : B ⟶ B') :
    H.map (-a) b = -H.map a b
  map_neg_right {X : Scheme.{u}} {A A' B B' : X.Modules} (a : A' ⟶ A) (b : B ⟶ B') :
    H.map a (-b) = -H.map a b
  map_add_right {X : Scheme.{u}} {A A' B B' : X.Modules} (a : A' ⟶ A) (b c : B ⟶ B') :
    H.map a (b + c) = H.map a b + H.map a c

open CochainComplex.mappingCone

/-- The cochain triangle obtained by applying signed Hom in the source variable.
The shift at its boundary is the chosen signed source reindexing. -/
def firstConeImage {H : InternalMaps.{u}} {S : SignedModel H} (sh : ShiftComparisons S)
    {X : Scheme.{u}} {A B : Complex X} (f : A ⟶ B) (C : Complex X) :
    Triangle (Complex X) :=
  let T := (Pretriangulated.triangleOpEquivalence (Complex X)).functor.obj (op (triangle f))
  Triangle.mk (totalMap S (inr f) (𝟙 C)) (totalMap S f (𝟙 C))
    (totalMap S T.mor₃.unop (𝟙 C) ≫ (sh.left (CochainComplex.mappingCone f) C (-1)).inv ≫
      eqToHom (congrArg (fun a : ℤ => (totalObj S (CochainComplex.mappingCone f) C)⟦a⟧)
        (show -(-1 : ℤ) = 1 by decide)))

/-- The cochain triangle obtained by applying signed Hom in the coefficient variable. -/
def secondConeImage {H : InternalMaps.{u}} {S : SignedModel H} (sh : ShiftComparisons S)
    {X : Scheme.{u}} (A : Complex X) {B C : Complex X} (f : B ⟶ C) :
    Triangle (Complex X) :=
  Triangle.mk (totalMap S (𝟙 A) f) (totalMap S (𝟙 A) (inr f))
    (totalMap S (𝟙 A) (triangle f).mor₃ ≫ (sh.right A B 1).inv)

structure ConeTriangles {H : InternalMaps.{u}} {S : SignedModel H} (sh : ShiftComparisons S)
    (cone : ConeComparisons S) where
  first {X : Scheme.{u}} {A B : Complex X} (f : A ⟶ B) (C : Complex X) :
    firstConeImage sh f C ≅ (triangle (totalMap S f (𝟙 C))).invRotate
  first_component {X : Scheme.{u}} {A B : Complex X} (f : A ⟶ B) (C : Complex X) :
    (first f C).hom.hom₁ = (cone.left f C).hom ∧
      (first f C).hom.hom₂ = 𝟙 _ ∧ (first f C).hom.hom₃ = 𝟙 _
  second {X : Scheme.{u}} (A : Complex X) {B C : Complex X} (f : B ⟶ C) :
    triangle (totalMap S (𝟙 A) f) ≅ secondConeImage sh A f
  second_component {X : Scheme.{u}} (A : Complex X) {B C : Complex X} (f : B ⟶ C) :
    (second A f).hom.hom₁ = 𝟙 _ ∧ (second A f).hom.hom₂ = 𝟙 _ ∧
      (second A f).hom.hom₃ = (cone.right A f).hom

def firstConeImageType :=
  ∀ {H : InternalMaps.{u}} {S : SignedModel H} (_sh : ShiftComparisons S)
    {X : Scheme.{u}} {A B : Complex X} (_f : A ⟶ B) (_C : Complex X), Triangle (Complex X)

def secondConeImageType :=
  ∀ {H : InternalMaps.{u}} {S : SignedModel H} (_sh : ShiftComparisons S)
    {X : Scheme.{u}} (_A : Complex X) {B C : Complex X} (_f : B ⟶ C), Triangle (Complex X)

def coneTrianglesType :=
  ∀ {H : InternalMaps.{u}} {S : SignedModel H}, MapLaws H →
    ∀ (sh : ShiftComparisons S) (cone : ConeComparisons S), ConeTriangles sh cone

def constructionType : Prop :=
  ∀ {H : InternalMaps.{u}} {S : SignedModel H}, MapLaws H →
    ∀ (sh : ShiftComparisons S) (cone : ConeComparisons S), Nonempty (ConeTriangles sh cone)

end Specs.SchemeFoundations.DerivedSheafHomCochainConeTriangles
