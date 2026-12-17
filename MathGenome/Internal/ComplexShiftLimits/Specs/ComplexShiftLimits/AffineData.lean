import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Residues

open scoped BigOperators

namespace ComplexShiftLimits.AffineDataSpec

noncomputable section

/-- Fixed affine forms with positive slopes and distinct ratios of intercept to slope. -/
structure AffineForms (k : ℕ) where
  positiveArity : 0 < k
  slope : Fin k → ShiftSpec.Positive
  intercept : Fin k → ℤ
  distinctRatios : Function.Injective
    (fun j => (intercept j : ℝ) / ((slope j : ℕ) : ℝ))

def affineArgument {k : ℕ} (forms : AffineForms k) (j : Fin k) (n : ℤ) : ℤ :=
  ((forms.slope j : ℕ) : ℤ) * n + forms.intercept j

def affineRatio {k : ℕ} (forms : AffineForms k) (j : Fin k) : ℝ :=
  (forms.intercept j : ℝ) / ((forms.slope j : ℕ) : ℝ)

/-- A single row at the cutoff, with fixed arity and period. Rows may be chosen
independently at each cutoff. -/
structure AffineRow (k : ℕ) (period : ShiftSpec.Positive) where
  functions : Fin k → ShiftSpec.Positive → ℂ
  multiplicative : ∀ j, ShiftSpec.IsMultiplicative (functions j)
  atOne : ∀ j, functions j 1 = 1
  bounded : ∀ j n, ‖functions j n‖ ≤ 1
  weight : ℤ → ℂ
  periodic : Function.Periodic weight ((period : ℕ) : ℤ)
  weightBounded : ∀ n, ‖weight n‖ ≤ 1

/-- Weight times the product at the affine readings, with any invalid reading
causing the whole summand to be omitted. -/
def affineSummand {k : ℕ} {q₀ : ShiftSpec.Positive} (forms : AffineForms k)
    (row : AffineRow k q₀) (n : ℕ) : ℂ :=
  if h : ∀ j, 0 < affineArgument forms j (n : ℤ) then
    row.weight (n : ℤ) * ∏ j, row.functions j
      ⟨(affineArgument forms j (n : ℤ)).toNat, Int.pos_iff_toNat_pos.mp (h j)⟩
  else 0

def affineCorrelation {k : ℕ} {q₀ : ShiftSpec.Positive} (forms : AffineForms k)
    (row : AffineRow k q₀) (N : ShiftSpec.Positive) : ℂ :=
  (∑ n ∈ Finset.Icc 1 (N : ℕ), affineSummand forms row n) / ((N : ℕ) : ℂ)

def affineDistance (N : ℕ) (f : ShiftSpec.Positive → ℂ) (χ : ResidueSpec.ModelCharacter)
    (t : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
    (1 - (f ⟨max p 1, by omega⟩ * star (ResidueSpec.characterStar χ p : ℂ) *
      (ShiftSpec.twist (-t) p : ℂ)).re) / (p : ℝ)

def affineDistanceZero (N : ℕ) (f : ShiftSpec.Positive → ℂ)
    (χ : ResidueSpec.ModelCharacter) (t : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
    (1 - (f ⟨max p 1, by omega⟩ * star (χ.character (p : ZMod (χ.level : ℕ))) *
      (ShiftSpec.twist (-t) p : ℂ)).re) / (p : ℝ)

def affineEndpointCostStatement : Prop :=
  ∀ {k : ℕ} {q₀ : ShiftSpec.Positive} (forms : AffineForms k)
    (row : AffineRow k q₀) (N : ShiftSpec.Positive) (F : Fin k → ℤ → ℂ),
    (∀ j m, ‖F j m‖ ≤ 1) →
    (∀ j (m : ShiftSpec.Positive), F j ((m : ℕ) : ℤ) = row.functions j m) →
    ‖(∑ n ∈ Finset.Icc 1 (N : ℕ),
        row.weight (n : ℤ) * ∏ j, F j (affineArgument forms j (n : ℤ))) /
      ((N : ℕ) : ℂ) - affineCorrelation forms row N‖ ≤
      (↑(∑ j, (forms.intercept j).natAbs) : ℝ) / ((N : ℕ) : ℝ)

def affineDistanceDeltaStatement : Prop :=
  ∀ (N : ℕ) (v : ShiftSpec.Phase) (χ : ResidueSpec.ModelCharacter) (t : ℝ),
    ShiftSpec.delta N v (ResidueSpec.characterStar χ * ShiftSpec.twist t) =
      2 * affineDistance N (fun n => (v (n : ℕ) : ℂ)) χ t

def affineDistanceZeroCostStatement : Prop :=
  ∀ (N : ℕ) (f : ShiftSpec.Positive → ℂ) (χ : ResidueSpec.ModelCharacter) (t : ℝ),
    (∀ m, ‖f m‖ ≤ 1) →
    |affineDistanceZero N f χ t - affineDistance N f χ t| ≤
      ∑ p ∈ χ.character.conductor.primeFactors, 1 / (p : ℝ)

abbrev AffineFormsValue := AffineForms
abbrev AffineRowValue := AffineRow

abbrev AffineFormsType := type_of% AffineForms
abbrev affineArgumentType := type_of% @affineArgument
abbrev affineRatioType := type_of% @affineRatio
abbrev AffineRowType := type_of% AffineRow
abbrev affineSummandType := type_of% @affineSummand
abbrev affineCorrelationType := type_of% @affineCorrelation
abbrev affineDistanceType := type_of% affineDistance
abbrev affineDistanceZeroType := type_of% affineDistanceZero

end
end ComplexShiftLimits.AffineDataSpec
