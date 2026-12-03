import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.FiniteProjective
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.MonoidCompletion
import Mathlib.CategoryTheory.IsomorphismClasses
import Mathlib.RingTheory.Finiteness.Cardinality

/-! The small monoid of projective classes and its additive group completion. -/

noncomputable section

universe u v w

namespace KTheoryFoundations.Specs

open CategoryTheory MulOpposite

/-- A finite free presentation whose quotient is projective. The free module is written
using left coefficients in the opposite ring. -/
private structure Presentation (R : Type u) [Ring R] where
  rank : ℕ
  relations : Submodule Rᵐᵒᵖ (Fin rank → Rᵐᵒᵖ)
  projective : Module.Projective Rᵐᵒᵖ ((Fin rank → Rᵐᵒᵖ) ⧸ relations)

variable {R : Type u} [Ring R]

private def Presentation.toProjective (A : Presentation R) : FiniteProjective.{u,u} R :=
  ⟨ModuleCat.of Rᵐᵒᵖ ((Fin A.rank → Rᵐᵒᵖ) ⧸ A.relations), inferInstance, A.projective⟩

private theorem existsPresentation (P : FiniteProjective.{u,v} R) :
    ∃ A : Presentation R, Nonempty (A.toProjective.obj ≃ₗ[Rᵐᵒᵖ] P.obj) := by
  let := P.property.1
  let := P.property.2
  obtain ⟨n, S, ⟨e⟩⟩ := Module.Finite.exists_fin_quot_equiv Rᵐᵒᵖ P.obj
  exact ⟨⟨n, S, Module.Projective.of_equiv' e.symm⟩, ⟨e⟩⟩

private def presentationOf (P : FiniteProjective.{u,v} R) : Presentation R :=
  (existsPresentation P).choose

private def presentationEquiv (P : FiniteProjective.{u,v} R) :
    (presentationOf P).toProjective.obj ≃ₗ[Rᵐᵒᵖ] P.obj :=
  (existsPresentation P).choose_spec.some

private def presentationSetoid (R : Type u) [Ring R] : Setoid (Presentation R) where
  r A B := Nonempty (A.toProjective.obj ≃ₗ[Rᵐᵒᵖ] B.toProjective.obj)
  iseqv :=
    ⟨fun _ => ⟨LinearEquiv.refl _ _⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩

/-- The isomorphism classes of finite projective right modules, in the ring's universe. -/
def ProjectiveClass (R : Type u) [Ring R] : Type u := Quotient (presentationSetoid R)

namespace ProjectiveClass

/-- A finite projective determines a class through any of its finite presentations. -/
def of (P : FiniteProjective.{u,v} R) : ProjectiveClass R :=
  Quotient.mk _ (presentationOf P)

theorem of_eq_iff (P : FiniteProjective.{u,v} R) (Q : FiniteProjective.{u,w} R) :
    of P = of Q ↔ Nonempty (P.obj ≃ₗ[Rᵐᵒᵖ] Q.obj) := by
  constructor
  · intro h
    obtain ⟨e⟩ := Quotient.exact h
    exact ⟨(presentationEquiv P).symm.trans (e.trans (presentationEquiv Q))⟩
  · rintro ⟨e⟩
    exact Quotient.sound ⟨(presentationEquiv P).trans (e.trans (presentationEquiv Q).symm)⟩

private theorem of_presentation (A : Presentation R) :
    of A.toProjective = Quotient.mk (presentationSetoid R) A :=
  Quotient.sound ⟨presentationEquiv A.toProjective⟩

theorem of_surjective : Function.Surjective (of : FiniteProjective.{u,u} R → ProjectiveClass R) :=
  fun x => Quotient.inductionOn x fun A => ⟨A.toProjective, of_presentation A⟩

private def addClass (a b : ProjectiveClass R) : ProjectiveClass R :=
  Quotient.liftOn₂ a b (fun A B => of (directSum A.toProjective B.toProjective))
    fun _ _ _ _ ⟨e⟩ ⟨f⟩ => (of_eq_iff _ _).2 ⟨e.prodCongr f⟩

private theorem addClass_of (P Q : FiniteProjective.{u,v} R) :
    addClass (of P) (of Q) = of (directSum P Q) :=
  (of_eq_iff _ _).2 ⟨(presentationEquiv P).prodCongr (presentationEquiv Q)⟩

instance instAddCommMonoid : AddCommMonoid (ProjectiveClass R) where
  zero := of (zero.{u,u} R)
  add := addClass
  add_assoc := by
    intro a b c
    obtain ⟨P, rfl⟩ := of_surjective a
    obtain ⟨Q, rfl⟩ := of_surjective b
    obtain ⟨T, rfl⟩ := of_surjective c
    change addClass (addClass (of P) (of Q)) (of T) =
      addClass (of P) (addClass (of Q) (of T))
    simp only [addClass_of]
    exact (of_eq_iff _ _).2 ⟨LinearEquiv.prodAssoc _ _ _ _⟩
  zero_add := by
    intro a
    obtain ⟨P, rfl⟩ := of_surjective a
    change addClass (of (zero R)) (of P) = of P
    rw [addClass_of]
    exact (of_eq_iff _ _).2 ⟨LinearEquiv.uniqueProd⟩
  add_zero := by
    intro a
    obtain ⟨P, rfl⟩ := of_surjective a
    change addClass (of P) (of (zero R)) = of P
    rw [addClass_of]
    exact (of_eq_iff _ _).2 ⟨LinearEquiv.prodUnique⟩
  add_comm := by
    intro a b
    obtain ⟨P, rfl⟩ := of_surjective a
    obtain ⟨Q, rfl⟩ := of_surjective b
    change addClass (of P) (of Q) = addClass (of Q) (of P)
    simp only [addClass_of]
    exact (of_eq_iff _ _).2 ⟨LinearEquiv.prodComm _ _ _⟩
  nsmul := @nsmulRec _ ⟨of (zero.{u,u} R)⟩ ⟨addClass⟩

theorem of_zero (R : Type u) [Ring R] : of (zero.{u,v} R) = 0 :=
  (of_eq_iff _ _).2 ⟨LinearEquiv.ofSubsingleton _ _⟩

theorem of_directSum (P Q : FiniteProjective.{u,v} R) :
    of (directSum P Q) = of P + of Q :=
  (addClass_of P Q).symm

/-- Comparison with the categorical quotient by isomorphism. -/
def fromIsomorphismClasses :
    Quotient (isIsomorphicSetoid (FiniteProjective.{u,u} R)) → ProjectiveClass R :=
  Quotient.lift of fun P Q ⟨i⟩ => (of_eq_iff P Q).2 ⟨((inclusion R).mapIso i).toLinearEquiv⟩

end ProjectiveClass

/-- The projective Grothendieck group of a unital associative ring. -/
abbrev KZero (R : Type u) [Ring R] : Type u :=
  _root_.Specs.KTheoryFoundations.MonoidCompletion (ProjectiveClass R)

namespace KZero

/-- The regular right module, with underlying type `R` and action by right multiplication. -/
def regularModule (R : Type u) [Ring R] : FiniteProjective.{u,u} R :=
  let e := LinearEquiv.funUnique (Fin 1) Rᵐᵒᵖ R
  letI := (freeColumns R 1).property.1
  letI := (freeColumns R 1).property.2
  ⟨ModuleCat.of Rᵐᵒᵖ R, Module.Finite.equiv e, Module.Projective.of_equiv' e⟩

/-- The group-completion map on projective isomorphism classes. -/
def ofClass : ProjectiveClass R →+ KZero R :=
  _root_.Specs.KTheoryFoundations.MonoidCompletion.of

/-- The class of a finite projective right module in the Grothendieck group. -/
def of (P : FiniteProjective.{u,v} R) : KZero R :=
  ofClass (ProjectiveClass.of P)

/-- The class of the rank-one free right module. -/
def freeClass (R : Type u) [Ring R] : KZero R :=
  of (freeColumns R 1)

/-- The additive homomorphism generated by the rank-one free class. -/
def freeClassHom (R : Type u) [Ring R] : ℤ →+ KZero R :=
  zmultiplesHom (KZero R) (freeClass R)

end KZero

def ProjectiveClassType.{z} := ∀ (R : Type z) [Ring R], Type z

set_option linter.checkUnivs false in
def ProjectiveClassOfType :=
  ∀ {R : Type u} [Ring R], FiniteProjective.{u,v} R → ProjectiveClass R

def ProjectiveClassMonoidType :=
  ∀ {R : Type u} [Ring R], AddCommMonoid (ProjectiveClass R)

def ProjectiveClassComparisonType :=
  ∀ {R : Type u} [Ring R],
    Quotient (isIsomorphicSetoid (FiniteProjective.{u,u} R)) → ProjectiveClass R

def KZeroType.{z} := ∀ (R : Type z) [Ring R], Type z

def KZeroOfClassType :=
  ∀ {R : Type u} [Ring R], ProjectiveClass R →+ KZero R

set_option linter.checkUnivs false in
def KZeroOfType :=
  ∀ {R : Type u} [Ring R], FiniteProjective.{u,v} R → KZero R

def RegularModuleType := ∀ (R : Type u) [Ring R], FiniteProjective.{u,u} R

def FreeClassType := ∀ (R : Type u) [Ring R], KZero R
def FreeClassHomType := ∀ (R : Type u) [Ring R], ℤ →+ KZero R

def ProjectiveClassOfEqIff : Prop :=
  ∀ {R : Type u} [Ring R] (P : FiniteProjective.{u,v} R) (Q : FiniteProjective.{u,w} R),
    ProjectiveClass.of P = ProjectiveClass.of Q ↔ Nonempty (P.obj ≃ₗ[Rᵐᵒᵖ] Q.obj)

def ProjectiveClassOfSurjective : Prop :=
  ∀ {R : Type u} [Ring R],
    Function.Surjective (ProjectiveClass.of : FiniteProjective.{u,u} R → ProjectiveClass R)

def ProjectiveClassComparisonBijective : Prop :=
  ∀ {R : Type u} [Ring R], Function.Bijective (ProjectiveClass.fromIsomorphismClasses (R := R))

def ProjectiveClassOfEqIffIso : Prop :=
  ∀ {R : Type u} [Ring R] (P Q : FiniteProjective.{u,v} R),
    ProjectiveClass.of P = ProjectiveClass.of Q ↔ Nonempty (P ≅ Q)

def ProjectiveClassOfZero : Prop :=
  ∀ (R : Type u) [Ring R], ProjectiveClass.of (zero.{u,v} R) = 0

def ProjectiveClassOfDirectSum : Prop :=
  ∀ {R : Type u} [Ring R] (P Q : FiniteProjective.{u,v} R),
    ProjectiveClass.of (directSum P Q) = ProjectiveClass.of P + ProjectiveClass.of Q

def KZeroOfZero : Prop :=
  ∀ (R : Type u) [Ring R], KZero.of (zero.{u,v} R) = 0

def KZeroOfDirectSum : Prop :=
  ∀ {R : Type u} [Ring R] (P Q : FiniteProjective.{u,v} R),
    KZero.of (directSum P Q) = KZero.of P + KZero.of Q

def FreeClassEqRegular : Prop :=
  ∀ (R : Type u) [Ring R], KZero.freeClass R = KZero.of (KZero.regularModule R)

def FreeClassHomOne : Prop :=
  ∀ (R : Type u) [Ring R], KZero.freeClassHom R 1 = KZero.freeClass R

end KTheoryFoundations.Specs
