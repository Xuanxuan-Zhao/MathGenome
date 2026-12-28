import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Complexes
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.GroupTheory.QuotientGroup.Basic

open CategoryTheory CategoryTheory.Limits

namespace Specs.JointFoundations.FND08

universe v u v' u'

def complexAdditivity : Prop :=
  ∀ (A : Type u) [Category.{v} A] [Preadditive A] [HasFiniteBiproducts A],
    HasFiniteBiproducts (Cochains A) ∧ HasFiniteBiproducts (CochainHomotopyCategory A) ∧
    ∀ {X Y : Cochains A} (f g : X ⟶ Y) (n : ℤ), (f + g).f n = f.f n + g.f n

def cochainHomotopyFormula : Prop :=
  ∀ {A : Type u} [Category.{v} A] [Preadditive A] {X Y : Cochains A} (f g : X ⟶ Y),
    Nonempty (CochainHomotopy f g) ↔
      ∃ h : ∀ i j : ℤ, X.X i ⟶ Y.X j,
        (∀ i j, j + 1 ≠ i → h i j = 0) ∧
        ∀ n, f.f n - g.f n =
          X.d n (n + 1) ≫ h (n + 1) n + h n (n - 1) ≫ Y.d (n - 1) n

def cochainHomQuotient : Prop :=
  ∀ (A : Type u) [Category.{v} A] [Preadditive A],
    let Q := cochainQuotient A
    Q.Additive ∧ Function.Surjective Q.obj ∧
    (∀ X Y : Cochains A,
      let p : (X ⟶ Y) →+ (Q.obj X ⟶ Q.obj Y) := Q.mapAddHom
      (∀ f, f ∈ p.ker ↔ Nonempty (CochainHomotopy f 0)) ∧
      (∃ e : ((X ⟶ Y) ⧸ p.ker) ≃+ (Q.obj X ⟶ Q.obj Y),
        ∀ f : X ⟶ Y, e (QuotientAddGroup.mk f) = Q.map f)) ∧
    (∀ {X Y Z : Cochains A} (f : X ⟶ Y) (g : Y ⟶ Z),
      Q.map (f ≫ g) = Q.map f ≫ Q.map g)

def degreewiseAdditiveAction : Prop :=
  ∀ {A : Type u} [Category.{v} A] [Preadditive A]
    {B : Type u'} [Category.{v'} B] [Preadditive B] (F : A ⥤ B) [F.Additive],
    let T := F.mapHomologicalComplex (ComplexShape.up ℤ)
    let K := F.mapHomotopyCategory (ComplexShape.up ℤ)
    T.Additive ∧ K.Additive ∧
    (∀ (X : Cochains A) (i : ℤ), (T.obj X).X i = F.obj (X.X i)) ∧
    (∀ (X : Cochains A) (i j : ℤ), (T.obj X).d i j = F.map (X.d i j)) ∧
    (∀ {X Y : Cochains A} (f : X ⟶ Y) (i : ℤ), (T.map f).f i = F.map (f.f i)) ∧
    (∀ {X Y : Cochains A} {f g : X ⟶ Y} (h : CochainHomotopy f g) (i j : ℤ),
      (F.mapHomotopy h).hom i j = F.map (h.hom i j)) ∧
    Nonempty (cochainQuotient A ⋙ K ≅ T ⋙ cochainQuotient B)

def cohomologyDescent : Prop :=
  ∀ (A : Type u) [Category.{v} A] [Abelian A] (n : ℤ),
    Nonempty (cochainQuotient A ⋙ homotopyCohomology A n ≅ cohomology A n)

end Specs.JointFoundations.FND08
