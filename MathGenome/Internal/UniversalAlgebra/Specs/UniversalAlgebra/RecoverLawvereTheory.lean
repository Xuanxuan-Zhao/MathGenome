import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Limits.Preserves.Filtered
import Mathlib.CategoryTheory.Limits.Yoneda
import Mathlib.CategoryTheory.Monad.Adjunction
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.FinitaryTermMonad
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.FiniteKleisliLawvereTheory
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.PresentationOfLawvereTheory

universe u

open CategoryTheory CategoryTheory.Limits

namespace UniversalAlgebra.RecoverLawvereTheorySpec

open Specs.UniversalAlgebra.LawvereTheory (model underlying category)
open PresentationOfLawvereTheorySpec (signatureValue equationsValue)
open FiniteKleisliLawvereTheory (Arity)

/-- The free functor for a theory is the free functor for its presentation
followed by the equivalence from equational algebras to models, over Set. -/
def TransportedAdjunction : Prop :=
  ∀ L : LawvereTheory.{u},
    let S := signatureValue L
    let E := equationsValue L
    letI := EquationalSetAlgebraSpec.categoryValue.{u, u} S E
    ∃ (e : EquationalSetAlgebraSpec.objectValue.{u, u} S E ≌ model.{u, u} L)
      (over : e.functor ⋙ underlying L ≅ EquationalSetAlgebraSpec.forgetValue S E)
      (a : FreeEquationalSetAlgebraSpec.freeFunctorValue S E ⋙ e.functor ⊣ underlying L),
      a.unit.app = fun X =>
        (FreeEquationalSetAlgebraSpec.adjunctionValue S E).unit.app X ≫
          over.inv.app ((FreeEquationalSetAlgebraSpec.freeFunctorValue S E).obj X)

/-- The monad of any free–forgetful adjunction for the Set-models is finitary. -/
def Finitary : Prop :=
  ∀ (L : LawvereTheory.{u}) (F : Type u ⥤ model.{u, u} L) (a : F ⊣ underlying L),
    PreservesFilteredColimitsOfSize.{u, u} a.toMonad.toFunctor

/-- The comparison isomorphism has underlying map given by the canonical
comparison of left adjoints, evaluated by the common right adjoint. -/
def MonadComparison : Prop :=
  ∀ (L : LawvereTheory.{u}) (F G : Type u ⥤ model.{u, u} L)
    (a : F ⊣ underlying L) (b : G ⊣ underlying L),
    ∃ e : a.toMonad ≅ b.toMonad,
      MonadIso.toNatIso e = Functor.isoWhiskerRight (a.leftAdjointUniq b) (underlying L)

/-- The representable is a model and restriction to the chosen projections
gives its free universal property, including at arity zero. -/
def RepresentableFree : Prop :=
  ∀ (L : LawvereTheory.{u}) (n : Nat),
    ∃ (h : PreservesFiniteProducts (coyoneda.obj (Opposite.op (L.obj n)))),
      let P : model.{u, u} L := ⟨_, h⟩
      ∀ M : model.{u, u} L,
        ∃ e : (P ⟶ M) ≃ (Fin n → (underlying L).obj M),
          ∀ (f : P ⟶ M) i, e f i = (underlying L).map f (L.π i)

/-- The recovered isomorphism is in the category with morphisms preserving J.
Its operation bijections send units to projections, and on every arrow the
map to the finite Kleisli theory consists of the corresponding components. -/
def TheoryRecovery : Prop :=
  letI : Category.{u} LawvereTheory.{u} := category
  ∀ (L : LawvereTheory.{u}) (F : Type u ⥤ model.{u, u} L) (a : F ⊣ underlying L),
    ∃ (e : L ≅ Specs.UniversalAlgebra.FiniteKleisliLawvereTheory.ofMonad a.toMonad)
      (ops : ∀ n : Nat, a.toMonad.obj (Arity.{u} n) ≃ L.Hom n 1),
      (∀ (n : Nat) (i : Fin n), ops n (a.unit.app (Arity n) (ULift.up i)) = L.π i) ∧
      ∀ {n m : Nat} (f : L.Hom n m) (i : Fin m),
        ops n (e.hom.map f i) = L.comp f (L.π i)

end UniversalAlgebra.RecoverLawvereTheorySpec
