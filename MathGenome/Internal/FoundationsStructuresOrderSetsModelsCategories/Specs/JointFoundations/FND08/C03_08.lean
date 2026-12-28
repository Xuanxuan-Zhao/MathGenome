import Mathlib.CategoryTheory.Monad.Monadicity
import Mathlib.CategoryTheory.Monad.Comonadicity

open CategoryTheory CategoryTheory.Limits
universe u w v

namespace Specs.JointFoundations.FND08

variable {A : Type u} [Category.{v} A] {B : Type w} [Category.{v} B]

-- Mathlib splits the second arrow. We index both universal properties by
-- (g,f) so that f is the arrow split in the source convention.
def PreservesSplitQuotients (U : B ⥤ A) : Prop :=
  ∀ {X Y : B} (f g : X ⟶ Y), U.IsSplitPair g f →
    HasCoequalizer g f ∧ PreservesColimit (parallelPair g f) U

def LiftsSplitQuotients (U : B ⥤ A) : Prop :=
  ∀ {X Y : B} (f g : X ⟶ Y) {Q : A} (q : U.obj Y ⟶ Q)
    (s : IsSplitCoequalizer (U.map g) (U.map f) q),
    ∃ (P : B) (p : Y ⟶ P) (h : g ≫ p = f ≫ p),
      Nonempty (IsColimit (Cofork.ofπ p h)) ∧
      Nonempty ((Cofork.ofπ (U.map p) (by simp only [← U.map_comp, h]) :
        Cofork (U.map g) (U.map f)) ≅ s.asCofork)

def PreservesSplitSubobjects (U : B ⥤ A) : Prop :=
  ∀ {X Y : B} (f g : X ⟶ Y), U.IsCosplitPair g f →
    HasEqualizer g f ∧ PreservesLimit (parallelPair g f) U

def LiftsSplitSubobjects (U : B ⥤ A) : Prop :=
  ∀ {X Y : B} (f g : X ⟶ Y) {Q : A} (q : Q ⟶ U.obj X)
    (s : IsSplitEqualizer (U.map g) (U.map f) q),
    ∃ (P : B) (p : P ⟶ X) (h : p ≫ g = p ≫ f),
      Nonempty (IsLimit (Fork.ofι p h)) ∧
      Nonempty ((Fork.ofι (U.map p) (by simp only [← U.map_comp, h]) :
        Fork (U.map g) (U.map f)) ≅ s.asFork)

def splitMonadicity : Prop :=
  ∀ {A : Type u} [Category.{v} A] {B : Type w} [Category.{v} B]
    {F : A ⥤ B} {U : B ⥤ A} (a : F ⊣ U),
    ((Monad.comparison a).IsEquivalence ↔ U.ReflectsIsomorphisms ∧ PreservesSplitQuotients U) ∧
    ((Monad.comparison a).IsEquivalence ↔ U.ReflectsIsomorphisms ∧ LiftsSplitQuotients U)

def splitComonadicity : Prop :=
  ∀ {A : Type u} [Category.{v} A] {B : Type w} [Category.{v} B]
    {F : A ⥤ B} {U : B ⥤ A} (a : U ⊣ F),
    ((Comonad.comparison a).IsEquivalence ↔ U.ReflectsIsomorphisms ∧ PreservesSplitSubobjects U) ∧
    ((Comonad.comparison a).IsEquivalence ↔ U.ReflectsIsomorphisms ∧ LiftsSplitSubobjects U)

end Specs.JointFoundations.FND08
