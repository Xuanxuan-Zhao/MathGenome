import MathGenome.AlgebraCore.Topics.P103.Ch03
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.RingTheory.Finiteness.Prod

/-! The right-module and finite-projective constructions used in A01. -/

noncomputable section

universe u v

namespace KTheoryFoundations.Specs

open CategoryTheory CategoryTheory.Limits MulOpposite
open scoped Matrix

abbrev RightModuleCat (R : Type u) [Ring R] := ModuleCat.{v} Rᵐᵒᵖ

abbrev IsFiniteProjective (R : Type u) [Ring R] : ObjectProperty (RightModuleCat.{u,v} R) :=
  fun P => Module.Finite Rᵐᵒᵖ P ∧ Module.Projective Rᵐᵒᵖ P

abbrev FiniteProjective (R : Type u) [Ring R] :=
  (IsFiniteProjective.{u,v} R).FullSubcategory

abbrev inclusion (R : Type u) [Ring R] :
    FiniteProjective.{u,v} R ⥤ RightModuleCat.{u,v} R :=
  (IsFiniteProjective R).ι

abbrev zero (R : Type u) [Ring R] : FiniteProjective.{u,v} R :=
  ⟨ModuleCat.of Rᵐᵒᵖ (PUnit : Type v), inferInstance, inferInstance⟩

abbrev directSum {R : Type u} [Ring R] (P Q : FiniteProjective.{u,v} R) :
    FiniteProjective.{u,v} R :=
  letI : Module.Finite Rᵐᵒᵖ P.obj := P.property.1
  letI : Module.Projective Rᵐᵒᵖ P.obj := P.property.2
  letI : Module.Finite Rᵐᵒᵖ Q.obj := Q.property.1
  letI : Module.Projective Rᵐᵒᵖ Q.obj := Q.property.2
  ⟨ModuleCat.of Rᵐᵒᵖ (P.obj × Q.obj), inferInstance, inferInstance⟩

abbrev directSumBicone {R : Type u} [Ring R] (P Q : FiniteProjective.{u,v} R) :
    BinaryBicone P Q where
  pt := directSum P Q
  fst := ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.fst Rᵐᵒᵖ P.obj Q.obj))
  snd := ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.snd Rᵐᵒᵖ P.obj Q.obj))
  inl := ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.inl Rᵐᵒᵖ P.obj Q.obj))
  inr := ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.inr Rᵐᵒᵖ P.obj Q.obj))
  inl_fst := rfl
  inl_snd := rfl
  inr_fst := rfl
  inr_snd := rfl

open P103.Ch03.MoritaEquivalence in
abbrev freeColumns (R : Type u) [Ring R] (n : ℕ) : FiniteProjective.{u,u} R :=
  ⟨ModuleCat.of Rᵐᵒᵖ (Fin n → R), rightVector_finite R n, rightVector_projective R n⟩

abbrev matrixToEnd (R : Type u) [Ring R] (n : ℕ) :
    Matrix (Fin n) (Fin n) R ≃+* Module.End Rᵐᵒᵖ (Fin n → R) :=
  (P103.Ch03.MoritaEquivalence.rightVectorEndRing R n).symm

section DefinitionTypes

-- These whole polymorphic types have sorts involving both universe parameters.
set_option linter.checkUnivs false

abbrev RightModuleCatType := ∀ (R : Type u) [Ring R], Type (max u (v + 1))
abbrev IsFiniteProjectiveType :=
  ∀ (R : Type u) [Ring R], ObjectProperty (ModuleCat.{v} Rᵐᵒᵖ)
abbrev FiniteProjectiveType := ∀ (R : Type u) [Ring R], Type (max u (v + 1))
abbrev InclusionType :=
  ∀ (R : Type u) [Ring R], FiniteProjective.{u,v} R ⥤ RightModuleCat.{u,v} R
abbrev ZeroType := ∀ (R : Type u) [Ring R], FiniteProjective.{u,v} R
abbrev DirectSumType :=
  ∀ {R : Type u} [Ring R], FiniteProjective.{u,v} R → FiniteProjective.{u,v} R →
    FiniteProjective.{u,v} R
abbrev DirectSumBiconeType :=
  ∀ {R : Type u} [Ring R] (P Q : FiniteProjective.{u,v} R), BinaryBicone P Q
abbrev FreeColumnsType := ∀ (R : Type u) [Ring R], ℕ → FiniteProjective.{u,u} R
abbrev MatrixToEndType :=
  ∀ (R : Type u) [Ring R] (n : ℕ),
    Matrix (Fin n) (Fin n) R ≃+* Module.End Rᵐᵒᵖ (Fin n → R)

end DefinitionTypes

def ZeroIsZero : Prop :=
  ∀ (R : Type u) [Ring R], IsZero (zero.{u,v} R)

def DirectSumIsBilimit : Prop :=
  ∀ {R : Type u} [Ring R] (P Q : FiniteProjective.{u,v} R),
    Nonempty (directSumBicone P Q).IsBilimit

def ColumnRightAction : Prop :=
  ∀ (R : Type u) [Ring R] (n : ℕ) (r : R) (x : Fin n → R) (i : Fin n),
    (op r • x) i = x i * r

def MatrixToEndApply : Prop :=
  ∀ (R : Type u) [Ring R] (n : ℕ) (A : Matrix (Fin n) (Fin n) R) (x : Fin n → R),
    matrixToEnd R n A x = A *ᵥ x

def EndToMatrixApply : Prop :=
  ∀ (R : Type u) [Ring R] (n : ℕ) (f : Module.End Rᵐᵒᵖ (Fin n → R)) (i j : Fin n),
    (matrixToEnd R n).symm f i j = f (Pi.single j 1) i

def MatrixToEndMul : Prop :=
  ∀ (R : Type u) [Ring R] (n : ℕ) (A B : Matrix (Fin n) (Fin n) R),
    matrixToEnd R n (A * B) = (matrixToEnd R n A).comp (matrixToEnd R n B)

end KTheoryFoundations.Specs
