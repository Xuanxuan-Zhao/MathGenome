import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.Core
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace ArithmeticShiftLaws.PrimeSpacesSpec

open Module Set Submodule

noncomputable section

/-- Positive integers away from the prime under consideration. -/
abbrev PrimeSliceIndex (p : ℕ) := {n : ℕ+ // ¬ p ∣ (n : ℕ)}

/-- The function obtained from the row of the rectangle at the power `p ^ ν`. -/
def primeSlice (F : ℕ → ℂ) (p ν : ℕ) : PrimeSliceIndex p → ℂ :=
  fun n => F (p ^ ν * (n.val : ℕ))

def ForcedPrime (F : ℕ → ℂ) (p : ℕ) : Prop :=
  p.Prime ∧ primeSlice F p 0 = 0

def primeSliceSpan (F : ℕ → ℂ) (p : ℕ) : Submodule ℂ (PrimeSliceIndex p → ℂ) :=
  span ℂ (range (primeSlice F p))

/-- The extra coordinate is available precisely when the zeroth slice vanishes. -/
def primeUnitLine (F : ℕ → ℂ) (p : ℕ) : Submodule ℂ ℂ := by
  classical
  exact if primeSlice F p 0 = 0 then ⊤ else ⊥

abbrev PrimeSpace (F : ℕ → ℂ) (p : ℕ) :=
  primeSliceSpan F p × primeUnitLine F p

def primeSpaceLabel (F : ℕ → ℂ) (p ν : ℕ) : PrimeSpace F p := by
  classical
  refine ⟨⟨primeSlice F p ν, subset_span (mem_range_self ν)⟩,
    ⟨if ν = 0 ∧ primeSlice F p 0 = 0 then 1 else 0, ?_⟩⟩
  by_cases h : primeSlice F p 0 = 0 <;> simp [primeUnitLine, h]

def primeSpaceUnit (F : ℕ → ℂ) (p : ℕ) : PrimeSpace F p :=
  primeSpaceLabel F p 0

/-- Forget the added unit coordinate and read the original slice. -/
def primeSpaceToSlice (F : ℕ → ℂ) (p : ℕ) : PrimeSpace F p →ₗ[ℂ] (PrimeSliceIndex p → ℂ) :=
  (primeSliceSpan F p).subtype.comp (LinearMap.fst ℂ _ _)

def forcedPrimes_finiteStatement : Prop :=
  ∀ F : ℕ → ℂ, (∃ n : ℕ, 0 < n ∧ F n ≠ 0) → {p | ForcedPrime F p}.Finite

def primeSliceSpan_rank_leStatement : Prop :=
  ∀ (F : ℕ → ℂ) (p r : ℕ), p.Prime → CoreSpec.coprimeRank F ≤ (r : ℕ∞) →
    Module.rank ℂ (primeSliceSpan F p) ≤ (r : Cardinal)

def primeSpace_finiteStatement : Prop :=
  ∀ (F : ℕ → ℂ) (p r : ℕ), p.Prime → CoreSpec.coprimeRank F ≤ (r : ℕ∞) →
    FiniteDimensional ℂ (PrimeSpace F p)

def primeSpace_finrank_leStatement : Prop :=
  ∀ (F : ℕ → ℂ) (p r : ℕ), p.Prime → CoreSpec.coprimeRank F ≤ (r : ℕ∞) →
    Module.finrank ℂ (PrimeSpace F p) ≤ r + 1

def primeSpaceUnit_ne_zeroStatement : Prop :=
  ∀ (F : ℕ → ℂ) (p : ℕ), primeSpaceUnit F p ≠ 0

def primeSpaceLabel_spanStatement : Prop :=
  ∀ (F : ℕ → ℂ) (p : ℕ), span ℂ (range (primeSpaceLabel F p)) = ⊤

def exists_primeSpace_basisStatement : Prop :=
  ∀ (F : ℕ → ℂ) (p : ℕ),
    ∃ (s : Set ℕ) (b : Basis s ℂ (PrimeSpace F p)),
      0 ∈ s ∧ ∀ i : s, b i = primeSpaceLabel F p i

def primeSpaceToSlice_labelStatement : Prop :=
  ∀ (F : ℕ → ℂ) (p ν : ℕ),
    primeSpaceToSlice F p (primeSpaceLabel F p ν) = primeSlice F p ν

def primeSlice_relationStatement : Prop :=
  ∀ (F : ℕ → ℂ) (p : ℕ) (c : ℕ →₀ ℂ),
    Finsupp.linearCombination ℂ (primeSpaceLabel F p) c = 0 →
    Finsupp.linearCombination ℂ (primeSlice F p) c = 0

abbrev PrimeSliceIndexType := type_of% @PrimeSliceIndex
abbrev primeSliceType := type_of% @primeSlice
abbrev ForcedPrimeType := type_of% @ForcedPrime
abbrev primeSliceSpanType := type_of% @primeSliceSpan
abbrev primeUnitLineType := type_of% @primeUnitLine
abbrev PrimeSpaceType := type_of% @PrimeSpace
abbrev primeSpaceLabelType := type_of% @primeSpaceLabel
abbrev primeSpaceUnitType := type_of% @primeSpaceUnit
abbrev primeSpaceToSliceType := type_of% @primeSpaceToSlice

end

end ArithmeticShiftLaws.PrimeSpacesSpec
