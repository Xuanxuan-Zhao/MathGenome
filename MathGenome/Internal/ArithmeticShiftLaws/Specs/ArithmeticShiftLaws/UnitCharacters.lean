import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality

open scoped BigOperators

namespace Specs.ArithmeticShiftLaws.UnitCharacters

/-- Inversion of a unit conjugates its character value. -/
def applyInvEqConjType : Prop :=
  ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (b : (ZMod Q)ˣ),
    χ ((b⁻¹ : (ZMod Q)ˣ) : ZMod Q) = star (χ (b : ZMod Q))

/-- The inner products of the restricted characters for counting measure. -/
noncomputable def orthogonalityType : Prop := by
  classical
  exact ∀ (Q : ℕ) [NeZero Q] (χ ψ : DirichletCharacter ℂ Q),
    (∑ b : (ZMod Q)ˣ, star (χ (b : ZMod Q)) * ψ (b : ZMod Q)) =
      if χ = ψ then (Q.totient : ℂ) else 0

/-- Every complex function on the unit group has a unique character expansion. -/
noncomputable def basisType : Prop :=
  ∀ (Q : ℕ) [NeZero Q] (f : (ZMod Q)ˣ → ℂ),
    ∃! c : DirichletCharacter ℂ Q → ℂ,
      ∀ a : (ZMod Q)ˣ, f a = ∑ χ : DirichletCharacter ℂ Q, c χ * χ (a : ZMod Q)

/-- The residue-class indicator at a unit, evaluated on any residue. -/
noncomputable def residueIndicatorType : Prop :=
  ∀ (Q : ℕ) [NeZero Q] (b : (ZMod Q)ˣ) (a : ZMod Q),
    (if a = (b : ZMod Q) then (1 : ℂ) else 0) =
      (Q.totient : ℂ)⁻¹ *
        ∑ χ : DirichletCharacter ℂ Q, star (χ (b : ZMod Q)) * χ a

/-- The progression indicator on all integers, with the class given by a unit residue. -/
noncomputable def intCastIndicatorType : Prop :=
  ∀ (Q : ℕ) [NeZero Q] (b : (ZMod Q)ˣ) (n : ℤ),
    (if (n : ZMod Q) = (b : ZMod Q) then (1 : ℂ) else 0) =
      (Q.totient : ℂ)⁻¹ *
        ∑ χ : DirichletCharacter ℂ Q, star (χ (b : ZMod Q)) * χ (n : ZMod Q)

/-- The progression indicator with an arbitrary coprime integer representative. -/
noncomputable def progressionIndicatorType : Prop := by
  classical
  exact ∀ (Q : ℕ) [NeZero Q] (b n : ℤ), IsCoprime b (Q : ℤ) →
    (if n ≡ b [ZMOD (Q : ℤ)] then (1 : ℂ) else 0) =
      (Q.totient : ℂ)⁻¹ *
        ∑ χ : DirichletCharacter ℂ Q, star (χ (b : ZMod Q)) * χ (n : ZMod Q)

/-- The periodic extension of a unit character vanishes exactly on nonunits. -/
def intApplyEqZeroType : Prop :=
  ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (n : ℤ),
    χ (n : ZMod Q) = 0 ↔ ¬ IsCoprime n (Q : ℤ)

end Specs.ArithmeticShiftLaws.UnitCharacters
