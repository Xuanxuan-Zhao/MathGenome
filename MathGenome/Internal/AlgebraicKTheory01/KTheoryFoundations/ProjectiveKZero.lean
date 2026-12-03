import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.FiniteProjective
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.MonoidCompletion
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.ProjectiveKZero

/-! The projective Grothendieck group of a unital ring. -/

noncomputable section

universe u v w

namespace KTheoryFoundations

open CategoryTheory MulOpposite

/-- The small additive monoid of isomorphism classes of finite projective right modules. -/
abbrev ProjectiveClass (R : Type u) [Ring R] : Type u :=
  Specs.ProjectiveClass R

namespace ProjectiveClass

variable {R : Type u} [Ring R]

abbrev instAddCommMonoid : AddCommMonoid (ProjectiveClass R) :=
  Specs.ProjectiveClass.instAddCommMonoid

/-- The isomorphism class of a finite projective right module. -/
abbrev of (P : FiniteProjective.{u,v} R) : ProjectiveClass R :=
  Specs.ProjectiveClass.of P

theorem of_eq_iff (P : FiniteProjective.{u,v} R) (Q : FiniteProjective.{u,w} R) :
    of P = of Q ↔ Nonempty (P.obj ≃ₗ[Rᵐᵒᵖ] Q.obj) :=
  Specs.ProjectiveClass.of_eq_iff P Q

theorem of_eq_iff_iso (P Q : FiniteProjective.{u,v} R) :
    of P = of Q ↔ Nonempty (P ≅ Q) := by
  rw [of_eq_iff]
  constructor
  · rintro ⟨e⟩
    exact ⟨ObjectProperty.isoMk (IsFiniteProjective R) e.toModuleIso⟩
  · rintro ⟨e⟩
    exact ⟨((FiniteProjective.inclusion R).mapIso e).toLinearEquiv⟩

theorem of_surjective : Function.Surjective (of : FiniteProjective.{u,u} R → ProjectiveClass R) :=
  Specs.ProjectiveClass.of_surjective

/-- The comparison map from the usual quotient of objects by categorical isomorphism. -/
abbrev fromIsomorphismClasses :
    Quotient (isIsomorphicSetoid (FiniteProjective.{u,u} R)) → ProjectiveClass R :=
  Specs.ProjectiveClass.fromIsomorphismClasses

theorem fromIsomorphismClasses_bijective :
    Function.Bijective (fromIsomorphismClasses (R := R)) := by
  constructor
  · intro a b
    refine Quotient.inductionOn₂ a b ?_
    intro P Q h
    exact Quotient.sound ((of_eq_iff_iso P Q).1 h)
  · intro x
    obtain ⟨P, h⟩ := of_surjective x
    exact ⟨Quotient.mk _ P, h⟩

@[simp]
theorem of_zero (R : Type u) [Ring R] : of (FiniteProjective.zero.{u,v} R) = 0 :=
  Specs.ProjectiveClass.of_zero R

@[simp]
theorem of_directSum (P Q : FiniteProjective.{u,v} R) :
    of (FiniteProjective.directSum P Q) = of P + of Q :=
  Specs.ProjectiveClass.of_directSum P Q

end ProjectiveClass

/-- The additive group completion of the monoid of finite projective right modules. -/
abbrev KZero (R : Type u) [Ring R] : Type u := MonoidCompletion (ProjectiveClass R)

namespace KZero

variable {R : Type u} [Ring R]

/-- The canonical homomorphism from the projective class monoid. -/
def ofClass : ProjectiveClass R →+ KZero R := MonoidCompletion.of

/-- The class of a finite projective right module in `KZero R`. -/
def of (P : FiniteProjective.{u,v} R) : KZero R :=
  ofClass (ProjectiveClass.of P)

@[simp]
theorem of_zero (R : Type u) [Ring R] : of (FiniteProjective.zero.{u,v} R) = 0 := by
  rw [of, ProjectiveClass.of_zero, map_zero]

@[simp]
theorem of_directSum (P Q : FiniteProjective.{u,v} R) :
    of (FiniteProjective.directSum P Q) = of P + of Q := by
  simp only [of, ProjectiveClass.of_directSum, map_add]

/-- The regular right module, with its underlying type `R`. -/
abbrev regularModule (R : Type u) [Ring R] : FiniteProjective.{u,u} R :=
  Specs.KZero.regularModule R

/-- The class of the rank-one free right module. -/
def freeClass (R : Type u) [Ring R] : KZero R :=
  of (FiniteProjective.freeColumns R 1)

theorem freeClass_eq_regular (R : Type u) [Ring R] :
    freeClass R = of (regularModule R) := by
  apply congrArg ofClass
  exact (ProjectiveClass.of_eq_iff _ _).2 ⟨LinearEquiv.funUnique (Fin 1) Rᵐᵒᵖ R⟩

/-- The homomorphism from the integers sending one to the free class. -/
def freeClassHom (R : Type u) [Ring R] : ℤ →+ KZero R :=
  zmultiplesHom (KZero R) (freeClass R)

@[simp]
theorem freeClassHom_one (R : Type u) [Ring R] : freeClassHom R 1 = freeClass R := by
  simp [freeClassHom]

end KZero

end KTheoryFoundations
