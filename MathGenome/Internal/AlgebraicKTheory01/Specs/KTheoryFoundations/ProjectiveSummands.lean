import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.FiniteProjective

/-! Statements of the finite free summand and idempotent characterizations in A01. -/

universe u v

namespace KTheoryFoundations.Specs

open MulOpposite

/-- Projectivity of a finitely generated right module is equivalent to being a
summand of a finite free right module, with the complement in the universe of the columns. -/
def ProjectiveIffExistsSummand : Prop :=
  ∀ (R : Type u) [Ring R] (P : Type v) [AddCommGroup P] [Module Rᵐᵒᵖ P] [Module.Finite Rᵐᵒᵖ P],
    Module.Projective Rᵐᵒᵖ P ↔
      ∃ (n : ℕ) (Q : RightModuleCat.{u,u} R), Nonempty ((P × Q) ≃ₗ[Rᵐᵒᵖ] (Fin n → R))

/-- The complement can be chosen finitely generated and projective. -/
def ProjectiveIffExistsFiniteProjectiveSummand : Prop :=
  ∀ (R : Type u) [Ring R] (P : Type v) [AddCommGroup P] [Module Rᵐᵒᵖ P] [Module.Finite Rᵐᵒᵖ P],
    Module.Projective Rᵐᵒᵖ P ↔
      ∃ (n : ℕ) (Q : FiniteProjective.{u,u} R), Nonempty ((P × Q.obj) ≃ₗ[Rᵐᵒᵖ] (Fin n → R))

/-- The idempotent acts on the standard free columns by left matrix multiplication. -/
def ProjectiveIffExistsIdempotent : Prop :=
  ∀ (R : Type u) [Ring R] (P : Type v) [AddCommGroup P] [Module Rᵐᵒᵖ P] [Module.Finite Rᵐᵒᵖ P],
    Module.Projective Rᵐᵒᵖ P ↔
      ∃ (n : ℕ) (e : Matrix (Fin n) (Fin n) R), e * e = e ∧
        Nonempty (P ≃ₗ[Rᵐᵒᵖ] (matrixToEnd R n e).range)

/-- The images of an idempotent and its complementary idempotent are
complementary submodules of the column module, and each is finite projective. -/
def IdempotentRangeComplement : Prop :=
  ∀ (R : Type u) [Ring R] (n : ℕ) (e : Matrix (Fin n) (Fin n) R), e * e = e →
    let P := (matrixToEnd R n e).range
    let Q := (matrixToEnd R n (1 - e)).range
    IsCompl P Q ∧
      (Module.Finite Rᵐᵒᵖ P ∧ Module.Projective Rᵐᵒᵖ P) ∧
      (Module.Finite Rᵐᵒᵖ Q ∧ Module.Projective Rᵐᵒᵖ Q)

end KTheoryFoundations.Specs
