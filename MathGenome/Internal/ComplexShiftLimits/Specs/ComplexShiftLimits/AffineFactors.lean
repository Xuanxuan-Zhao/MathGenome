import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.AffineData
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.CombinationPhase

open MeasureTheory
open scoped BigOperators

namespace ComplexShiftLimits.AffineFactorsSpec

noncomputable section

open AffineDataSpec

/-- The fixed bounds and small-prime cutoff in the affine formula. -/
def AffineCutoffAdmissible {k : ℕ}
    (forms : AffineForms k) (q₀ : ShiftSpec.Positive) (K : ℕ) (C : ℝ) (Y : ℕ) : Prop :=
  k ≤ K ∧ 3 ≤ Y ∧ C ≤ (Y : ℝ) ∧ (q₀ : ℕ) ≤ Y ∧
    (∀ j, (forms.slope j : ℕ) < Y) ∧
    (∀ i j, i ≠ j →
      (((forms.slope i : ℕ) : ℤ) * forms.intercept j -
        ((forms.slope j : ℕ) : ℤ) * forms.intercept i).natAbs < Y)

/-- The approximations supplied for an individual row at cutoff `N`. -/
def AffineModelsAdmissible {k : ℕ} {q₀ : ShiftSpec.Positive}
    (row : AffineRow k q₀) (N : ShiftSpec.Positive) (K : ℕ) (C : ℝ)
    (χ : Fin k → ResidueSpec.ModelCharacter) (t : Fin k → ℝ) : Prop :=
  ∀ j, (↑(χ j).character.conductor : ℝ) ≤ C ∧
    affineDistance N (row.functions j) (χ j) (t j) ≤ C ∧
    |t j| ≤ C * ((N : ℕ) : ℝ) ^ K

/-- The arithmetic factors after removing the completed characters and twists. -/
def affineUntwisted {k : ℕ} {q₀ : ShiftSpec.Positive}
    (row : AffineRow k q₀) (χ : Fin k → ResidueSpec.ModelCharacter) (t : Fin k → ℝ)
    (j : Fin k) (n : ShiftSpec.Positive) : ℂ :=
  row.functions j n * star (ResidueSpec.characterStar (χ j) n : ℂ) *
    (ShiftSpec.twist (-t j) n : ℂ)

def affineCoefficients {k : ℕ} (forms : AffineForms k) (N : ShiftSpec.Positive)
    (K : ℕ) (t : Fin k → ℝ) (l : Fin (K + 1)) : ℝ :=
  (∑ j, t j * affineRatio forms j ^ l.val) / ((N : ℕ) : ℝ) ^ l.val

/-- A prime-power argument with its positivity witness. -/
def affinePrimePower (p : Nat.Primes) (v : ℕ) : ShiftSpec.Positive :=
  ⟨p.val ^ v, pow_pos p.property.pos v⟩

/-- Keep the original values at powers of the selected primes. -/
def restrictAffinePrimes (keep : ℕ → Prop) [DecidablePred keep]
    (H : ShiftSpec.Positive → ℂ) (n : ShiftSpec.Positive) : ℂ :=
  ∏ p ∈ n.val.primeFactors.attach,
    if keep p.val then
      H (affinePrimePower ⟨p.val, Nat.prime_of_mem_primeFactors p.property⟩
        (n.val.factorization p.val))
    else 1

/-- Affine substitution in the same profinite sample for every coordinate. -/
def profiniteAffineArgument {k : ℕ} (forms : AffineForms k) (j : Fin k)
    (z : ResidueSpec.ProfiniteInt) : ResidueSpec.ProfiniteInt :=
  ResidueSpec.diagonal ((forms.slope j : ℕ) : ℤ) * z +
    ResidueSpec.diagonal (forms.intercept j)

/-- Extend the periodic word using the residue modulo its period. -/
def profiniteAffineWeight {k : ℕ} {q₀ : ShiftSpec.Positive} (row : AffineRow k q₀)
    (z : ResidueSpec.ProfiniteInt) : ℂ :=
  letI : NeZero (q₀ : ℕ) := ⟨q₀.ne_zero⟩
  row.weight ((ResidueSpec.residue (q₀ : ℕ) z).val : ℤ)

/-- Evaluate the small-prime restriction using the finite-valued
representatives of the valuations. -/
def profiniteSmallPrimePart (Y : ℕ) (H : ShiftSpec.Positive → ℂ)
    (z : ResidueSpec.ProfiniteInt) : ℂ :=
  ∏ p ∈ ResidueSpec.primesThrough Y, H (affinePrimePower p (ResidueSpec.valuation p z))

def affineSmallPrimeMean {k : ℕ} {q₀ : ShiftSpec.Positive} (forms : AffineForms k)
    (row : AffineRow k q₀) (χ : Fin k → ResidueSpec.ModelCharacter) (t : Fin k → ℝ)
    (Y : ℕ) : ℂ :=
  ∫ z, profiniteAffineWeight row z * (∏ j,
    let x := profiniteAffineArgument forms j z
    (ResidueSpec.localCharacter (χ j) x : ℂ) * profiniteSmallPrimePart Y (affineUntwisted row χ t j) x)
    ∂ResidueSpec.residueHaar

def affinePrimeMean (H : ShiftSpec.Positive → ℂ) (p : Nat.Primes) : ℂ :=
  (1 - 1 / (p.val : ℂ)) * ∑' v : ℕ, H (affinePrimePower p v) / (p.val : ℂ) ^ v

def affineLargePrimeMean (H : ShiftSpec.Positive → ℂ) (N : ShiftSpec.Positive) (Y : ℕ) : ℂ :=
  (∑ n ∈ (Finset.Icc 1 N.val).attach,
    restrictAffinePrimes (fun p => Y < p) H
      ⟨n.val, (Finset.mem_Icc.mp n.property).1⟩) /
    (N.val : ℂ)

def affineSingularFactor {k : ℕ} (H : Fin k → ShiftSpec.Positive → ℂ)
    (p : Nat.Primes) : ℂ :=
  (1 + ∑ j, (affinePrimeMean (H j) p - 1)) / ∏ j, affinePrimeMean (H j) p

def affineSingularProduct {k : ℕ} (H : Fin k → ShiftSpec.Positive → ℂ) (Y : ℕ) : ℂ :=
  ∏' p : {p : Nat.Primes // Y < p.val}, affineSingularFactor H p.val

def affineOscillatoryIntegral {k : ℕ} (forms : AffineForms k) (N : ShiftSpec.Positive)
    (K : ℕ) (t : Fin k → ℝ) : ℂ :=
  Specs.combinationIntegralValue K (affineCoefficients forms N K t)

abbrev AffineCutoffAdmissibleType := type_of% @AffineCutoffAdmissible
abbrev AffineModelsAdmissibleType := type_of% @AffineModelsAdmissible
abbrev affineUntwistedType := type_of% @affineUntwisted
abbrev affineCoefficientsType := type_of% @affineCoefficients
abbrev affinePrimePowerType := type_of% @affinePrimePower
abbrev restrictAffinePrimesType := type_of% @restrictAffinePrimes
abbrev profiniteAffineArgumentType := type_of% @profiniteAffineArgument
abbrev profiniteAffineWeightType := type_of% @profiniteAffineWeight
abbrev profiniteSmallPrimePartType := type_of% @profiniteSmallPrimePart
abbrev affineSmallPrimeMeanType := type_of% @affineSmallPrimeMean
abbrev affinePrimeMeanType := type_of% @affinePrimeMean
abbrev affineLargePrimeMeanType := type_of% @affineLargePrimeMean
abbrev affineSingularFactorType := type_of% @affineSingularFactor
abbrev affineSingularProductType := type_of% @affineSingularProduct
abbrev affineOscillatoryIntegralType := type_of% @affineOscillatoryIntegral

end
end ComplexShiftLimits.AffineFactorsSpec
