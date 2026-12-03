import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.ProjectiveBaseChange
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Defs

/-! Nilpotent invariance of the monoid of projective classes and its group completion. -/

noncomputable section

universe u v

namespace KTheoryFoundations.Specs.NilpotentReduction

open MulOpposite

variable {R : Type u} [Ring R]

/-- The same two-sided ideal viewed in the opposite ring. -/
def oppositeIdeal (I : Ideal R) [I.IsTwoSided] : Ideal Rᵐᵒᵖ where
  carrier := { r | unop r ∈ I }
  zero_mem' := I.zero_mem
  add_mem' ha hb := I.add_mem ha hb
  smul_mem' r _ ha := I.mul_mem_right (unop r) ha

/-- The tensor reduction is a quotient by the right submodule (PI). -/
def ReductionUnit : Prop :=
  ∀ {R : Type u} [Ring R] (I : Ideal R) [I.IsTwoSided] (P : FiniteProjective.{u,v} R),
    let π := Ideal.Quotient.mk I
    Function.Surjective (fun p : P.obj => BaseChange.tmul π p 1) ∧
      ∀ p : P.obj,
        BaseChange.tmul π p 1 = 0 ↔ p ∈ oppositeIdeal I • (⊤ : Submodule Rᵐᵒᵖ P.obj)

/-- The isomorphism on direct-sum monoids sends each class to its quotient reduction. -/
def ProjectiveClassReduction : Prop :=
  ∀ {R : Type u} [Ring R] (I : Ideal R) [I.IsTwoSided], IsNilpotent I →
    ∃ e : ProjectiveClass R ≃+ ProjectiveClass (R ⧸ I),
      ∀ P : FiniteProjective.{u,u} R,
        ∃ h : IsFiniteProjective (R ⧸ I) (BaseChange.obj (Ideal.Quotient.mk I) P.obj),
          e (ProjectiveClass.of P) =
            ProjectiveClass.of (⟨BaseChange.obj (Ideal.Quotient.mk I) P.obj, h⟩ :
              FiniteProjective (R ⧸ I))

/-- The group isomorphism is induced by reduction on every projective generator. -/
def KZeroReduction : Prop :=
  ∀ {R : Type u} [Ring R] (I : Ideal R) [I.IsTwoSided], IsNilpotent I →
    ∃ e : KZero R ≃+ KZero (R ⧸ I),
      BaseChange.KZeroMapFormula (Ideal.Quotient.mk I) e.toAddMonoidHom

end KTheoryFoundations.Specs.NilpotentReduction
