import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.Core
import Mathlib.Data.ENat.Lattice

namespace ArithmeticShiftLaws.FiniteObstructionsSpec

open CoreSpec

/-- A representation of dimension `k` agreeing with `F` at the first `H` positive integers. -/
def HasPrefixRepresentation (F : ℕ → ℂ) (H k : ℕ) : Prop :=
  ∃ (A : Type) (_ : CommRing A) (_ : Algebra ℂ A) (_ : FiniteDimensional ℂ A),
    Module.finrank ℂ A = k ∧
    ∃ (V : ℕ → A) (L : A →ₗ[ℂ] ℂ),
      IsMultiplicative V ∧ ∀ n : ℕ, 0 < n → n ≤ H → F n = L (V n)

/-- The least positive dimension of a representation fitting the prefix. -/
noncomputable def prefixMinimumDimension (F : ℕ → ℂ) (H : ℕ) : ℕ∞ :=
  ⨅ k : {k : ℕ // 0 < k ∧ HasPrefixRepresentation F H k}, (k.val : ℕ∞)

abbrev HasPrefixRepresentationType := type_of% @HasPrefixRepresentation
abbrev prefixMinimumDimensionType := type_of% @prefixMinimumDimension

def prefixMinimumDimension_attainedStatement : Prop :=
  ∀ (F : ℕ → ℂ) (H : ℕ), ∃ k : ℕ,
    0 < k ∧ HasPrefixRepresentation F H k ∧ prefixMinimumDimension F H = (k : ℕ∞)

def finiteObstructionsStatement : Prop :=
  ∀ F : ℕ → ℂ, minimumDimension F = ⨆ H : ℕ+, prefixMinimumDimension F H

def finiteObstructions_zeroStatement : Prop :=
  ∀ F : ℕ → ℂ, EqOnPositive F (fun _ => 0) →
    minimumDimension F = 1 ∧ ∀ H : ℕ, prefixMinimumDimension F H = 1

end ArithmeticShiftLaws.FiniteObstructionsSpec
