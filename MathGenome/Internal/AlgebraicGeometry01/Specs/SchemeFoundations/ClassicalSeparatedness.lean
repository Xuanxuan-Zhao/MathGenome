import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ReducedSchemeProducts
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.DiagonalCriteria

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Specs.SchemeFoundations.ClassicalPrevarieties
open Specs.SchemeFoundations.ClassicalComparisonMorphisms
open Specs.SchemeFoundations.ReducedSchemeProducts

universe u

namespace Specs.SchemeFoundations.ClassicalSeparatedness

variable {k : Type u} [Field k] [IsAlgClosed k]

/-- The diagonal in the space of the glued algebraic product. -/
def diagonalSet {P : Prevariety k} (A : AlgebraicProduct P P) : Set A.obj.space :=
  {z | A.fst.val z = A.snd.val z}

/-- A classical variety is a prevariety whose algebraic diagonal is closed. -/
def IsVariety (P : Prevariety k) : Prop :=
  ∃ A : AlgebraicProduct P P, IsClosed (diagonalSet A)

def DiagonalSetType :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {P : Prevariety k}
    (A : AlgebraicProduct P P), Set A.obj.space

def IsVarietyType :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k], Prevariety k → Prop

def DiagonalSetEqRange : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {P : Prevariety k} (A : AlgebraicProduct P P),
    diagonalSet A = Set.range (A.isLimit.lift (BinaryFan.mk (𝟙 P) (𝟙 P))).val

def IsVarietyIffClosed : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {P : Prevariety k} (A : AlgebraicProduct P P),
    IsVariety P ↔ IsClosed (diagonalSet A)

def ClosedDiagonalComparison : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] (X : ReducedFiniteType k) (A : ComparisonModel X),
    IsVariety A.prevariety ↔ IsSeparated X.obj.hom

def separatedProperty (k : Type u) [Field k] : ObjectProperty (ReducedFiniteType k) :=
  fun X => IsSeparated X.obj.hom

def varietyProperty (k : Type u) [Field k] [IsAlgClosed k] : ObjectProperty (Prevariety k) :=
  IsVariety

abbrev Variety (k : Type u) [Field k] [IsAlgClosed k] :=
  (varietyProperty k).FullSubcategory

abbrev ReducedSeparatedFiniteType (k : Type u) [Field k] :=
  (separatedProperty k).FullSubcategory

/-- The equivalence on the full subcategories commutes with their inclusions. -/
def IsRestriction (E : ReducedFiniteType k ≌ Prevariety k) : Prop :=
  ∃ e : ReducedSeparatedFiniteType k ≌ Variety k,
    e.functor ⋙ (varietyProperty k).ι =
      (separatedProperty k).ι ⋙ E.functor

def RestrictedEquivalence : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] (E : ReducedFiniteType k ≌ Prevariety k)
    (α : ∀ X, (E.functor.obj X).space.toPresheafedSpace ≅ closedSpace X),
    (∀ ⦃X Y⦄ (f : X ⟶ Y),
      IsComparisonMap ⟨E.functor.obj X, α X⟩ ⟨E.functor.obj Y, α Y⟩ f (E.functor.map f)) →
    IsRestriction E

def VarietyEquivalence : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k],
    ∃ (E : ReducedFiniteType k ≌ Prevariety k)
      (α : ∀ X, (E.functor.obj X).space.toPresheafedSpace ≅ closedSpace X),
      (∀ ⦃X Y⦄ (f : X ⟶ Y),
        IsComparisonMap ⟨E.functor.obj X, α X⟩ ⟨E.functor.obj Y, α Y⟩ f (E.functor.map f)) ∧
      IsRestriction E

end Specs.SchemeFoundations.ClassicalSeparatedness
