import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.CubeWindows
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.SieveWeights

open scoped BigOperators

namespace ComplexShiftLimits.Companion.CubeSieveDensitySpec

open LocalUniformity (CubeVertex)
open LocalUniformity.CubeSpec (position)
open LocalUniformity.SieveWeightSpec

noncomputable section

def rows (s : ℕ) : Rows (Fintype.card (CubeVertex s)) (s + 1) :=
  fun i => Fin.cases 1 (fun j => if j ∈ (Fintype.equivFin (CubeVertex s)).symm i then 1 else 0)

def productValue (s : ℕ) (x : ℤ) (h : Fin s → ℤ) : ℤ :=
  ∏ ω : CubeVertex s, position x h ω

def residueValue (s a : ℕ) : ℝ :=
  residueDensity (rows s) 0 a

def densityValue (s a : ℕ) : ℝ :=
  ∏ p ∈ a.primeFactors, residueValue s p

def cutoffValue (P : ℕ) : ℕ := ⌊(P : ℝ) ^ (1 / 10 : ℝ)⌋₊

def moduliValue (s P : ℕ) : Finset ℕ :=
  sieveDivisors (2 * 2 ^ s) (cutoffValue P)

def truncatedValue (s P : ℕ) : ℝ :=
  ∑ a ∈ moduliValue s P, ∏ p ∈ a.primeFactors, residueValue s p / (1 - residueValue s p)

/-- Coordinates enumerate precisely the integer box with base in `(P, 2P]`
and steps in `[-P, P]`. -/
def boxCountValue (s P a : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun c : Fin P × (Fin s → Fin (2 * P + 1)) =>
    (a : ℤ) ∣ productValue s ((P : ℤ) + 1 + c.1.val) (fun j => (c.2 j).val - (P : ℤ))).card

def productType := (s : ℕ) → ℤ → (Fin s → ℤ) → ℤ
def residueType := ℕ → ℕ → ℝ
def densityType := ℕ → ℕ → ℝ
def cutoffType := ℕ → ℕ
def moduliType := ℕ → ℕ → Finset ℕ
def truncatedType := ℕ → ℕ → ℝ
def boxCountType := ℕ → ℕ → ℕ → ℕ

def residueFormulaStatement : Prop := by
  classical
  exact ∀ (s a : ℕ) [NeZero a],
    residueValue s a = 𝔼 c : ZMod a × (Fin s → ZMod a),
      if (∏ ω : CubeVertex s, position c.1 c.2 ω) = 0 then 1 else 0

def primeBoundsStatement : Prop :=
  ∀ (s p : ℕ), p.Prime →
    (2 ^ s : ℝ) / p - ((2 ^ s : ℕ).choose 2 : ℝ) / (p : ℝ)^2 ≤ residueValue s p ∧
    residueValue s p ≤ (2 ^ s : ℝ) / p

def squarefreeStatement : Prop :=
  ∀ (s a : ℕ), Squarefree a → residueValue s a = densityValue s a

def moduliStatement : Prop :=
  ∀ s P a, a ∈ moduliValue s P ↔
    Squarefree a ∧ a ≤ cutoffValue P ∧ ∀ p ∈ a.primeFactors, 2 * 2 ^ s < p

/-- The error estimate holds for every positive box size and squarefree modulus,
including the moduli supported on the sieving primes up to the squared cutoff. -/
def boxEstimateStatement : Prop :=
  ∀ s : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ P a : ℕ, 0 < P → Squarefree a →
      |(boxCountValue s P a : ℝ) - (P : ℝ) * (2 * (P : ℝ) + 1)^s * densityValue s a| ≤
        C * (P : ℝ)^s * a

end

end ComplexShiftLimits.Companion.CubeSieveDensitySpec
