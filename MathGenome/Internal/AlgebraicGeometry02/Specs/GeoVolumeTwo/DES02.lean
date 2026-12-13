import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DesModules
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.RelSpec
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Specs.SchemeFoundations.QuasiCoherentAffineTest Specs.GeoVolumeTwo.RelSpec
universe u t
noncomputable section
namespace GeoVolumeTwo.DES02
set_option backward.isDefEq.respectTransparency false
variable {ι : Type t} {S : Scheme.{u}} {T : ι → Scheme.{u}} (f : ∀ i, T i ⟶ S)

/-- Graph on generalized points of the overlap isomorphism. For fixed
maps to the two bases the graph gives a natural bijection of the fibres.
Transitivity on three lifts is the cocycle. -/
structure Datum (X : ∀ i, Aff (T i)) where
  rel ⦃Z : Scheme.{u}⦄ ⦃i j : ι⦄ : (Z ⟶ (X i).obj.left) → (Z ⟶ (X j).obj.left) → Prop
  base ⦃Z : Scheme.{u}⦄ ⦃i j : ι⦄ {x : Z ⟶ (X i).obj.left} {y : Z ⟶ (X j).obj.left} :
    rel x y → x ≫ (X i).obj.hom ≫ f i = y ≫ (X j).obj.hom ≫ f j
  lift ⦃Z : Scheme.{u}⦄ ⦃i j : ι⦄ (x : Z ⟶ (X i).obj.left) (b : Z ⟶ T j) :
    x ≫ (X i).obj.hom ≫ f i = b ≫ f j →
    ∃! y : Z ⟶ (X j).obj.left, y ≫ (X j).obj.hom = b ∧ rel x y
  natural ⦃Z W : Scheme.{u}⦄ ⦃i j : ι⦄ {x : Z ⟶ (X i).obj.left} {y : Z ⟶ (X j).obj.left} :
    rel x y → ∀ a : W ⟶ Z, rel (a ≫ x) (a ≫ y)
  symm ⦃Z : Scheme.{u}⦄ ⦃i j : ι⦄ {x : Z ⟶ (X i).obj.left} {y : Z ⟶ (X j).obj.left} :
    rel x y → rel y x
  trans ⦃Z : Scheme.{u}⦄ ⦃i j k : ι⦄ {x : Z ⟶ (X i).obj.left}
    {y : Z ⟶ (X j).obj.left} {z : Z ⟶ (X k).obj.left} : rel x y → rel y z → rel x z

variable {f} {X Y : ∀ i, Aff (T i)}
def Compatible (D : Datum f X) (E : Datum f Y) (a : ∀ i, X i ⟶ Y i) : Prop :=
  ∀ ⦃Z : Scheme.{u}⦄ ⦃i j : ι⦄ (x : Z ⟶ (X i).obj.left) (y : Z ⟶ (X j).obj.left),
    D.rel x y → E.rel (x ≫ (a i).hom.left) (y ≫ (a j).hom.left)

structure Solution (D : Datum f X) (A : Aff S) where
  p (i : ι) : (X i).obj.left ⟶ A.obj.left
  square (i : ι) : IsPullback (p i) (X i).obj.hom A.obj.hom (f i)
  exactRel ⦃Z : Scheme.{u}⦄ ⦃i j : ι⦄ (x : Z ⟶ (X i).obj.left) (y : Z ⟶ (X j).obj.left) :
    D.rel x y ↔ x ≫ p i = y ≫ p j

variable (f)
def AffineObjects : Prop :=
  ∀ (X : ∀ i, Aff (T i)) (D : Datum f X), ∃ A : Aff S, Nonempty (Solution D A)

def AffineMaps : Prop :=
  ∀ {X Y : ∀ i, Aff (T i)} {D : Datum f X} {E : Datum f Y} {A B : Aff S}
    (P : Solution D A) (Q : Solution E B) (a : ∀ i, X i ⟶ Y i),
    Compatible D E a ↔ ∃! b : A ⟶ B, ∀ i, (a i).hom.left ≫ Q.p i = P.p i ≫ b.hom.left

/-- Transport through the opposite equivalence, so that a local algebra
is represented by its relative spectrum. -/
abbrev space {U : Scheme.{u}} [(direct U).IsEquivalence] (A : QCAlgebra U) :=
  ((direct U).inv.obj A).unop

abbrev spatial {U : Scheme.{u}} [(direct U).IsEquivalence] {A B : QCAlgebra U}
    (a : A ⟶ B) : space B ⟶ space A := ((direct U).inv.map a).unop

def Algebras [∀ U : Scheme.{u}, (direct U).IsEquivalence] : Prop :=
  (∀ (L : ∀ i, QCAlgebra (T i)) (D : Datum f (fun i => space (L i))),
    ∃ A : QCAlgebra S, Nonempty (Solution D (space A))) ∧
  ∀ {L K : ∀ i, QCAlgebra (T i)} {D : Datum f (fun i => space (L i))}
    {E : Datum f (fun i => space (K i))} {A B : QCAlgebra S}
    (P : Solution D (space A)) (Q : Solution E (space B)) (a : ∀ i, K i ⟶ L i),
    Compatible D E (fun i => spatial (a i)) ↔
      ∃! b : B ⟶ A, ∀ i, (spatial (a i)).hom.left ≫ Q.p i = P.p i ≫ (spatial b).hom.left

/-- Local quotient schemes, with their kernels as quasi-coherent ideals. -/
def Closed : Prop :=
  ∀ (X : ∀ i, Aff (T i)) (D : Datum f X), (∀ i, IsClosedImmersion (X i).obj.hom) →
    ∃ A : Aff S, Nonempty (Solution D A) ∧ IsClosedImmersion A.obj.hom ∧
      (∀ U : S.Opens, IsAffineOpen U → Function.Surjective (A.obj.hom.app U)) ∧
      (∀ i, (pullback.snd A.obj.hom (f i)).ker = (X i).obj.hom.ker) ∧
      ∀ I : S.IdealSheafData, (∀ i, (pullback.snd I.subschemeι (f i)).ker =
        (X i).obj.hom.ker) → I = A.obj.hom.ker

def Restricts : Prop :=
  ∀ A : Aff S, ∃ D : Datum f (fun i => (affinePull (f i)).obj A),
    ∃ P : Solution D A, ∀ i, P.p i = projection A.obj (f i)

end GeoVolumeTwo.DES02

namespace Specs.GeoVolumeTwo.DES02
open _root_.GeoVolumeTwo _root_.GeoVolumeTwo.DES02
def effective : Prop :=
  DesModules.quasiCoherent.{u,t} ∧ DesModules.finiteLocallyFree.{u,t} ∧
  RelSpec.duality.{u} ∧ RelSpec.comparison.{u} ∧ RelSpec.tensor.{u} ∧
  ∀ {ι : Type t} {S : Scheme.{u}} {T : ι → Scheme.{u}} (f : ∀ i, T i ⟶ S),
    Presieve.ofArrows T f ∈ Descent.fpqcPrecoverage S →
    Restricts f ∧ AffineObjects f ∧ AffineMaps f ∧ (∀ [_e : ∀ U : Scheme.{u}, (direct U).IsEquivalence],
      Algebras f) ∧ Closed f
end Specs.GeoVolumeTwo.DES02
