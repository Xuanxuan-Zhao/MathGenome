import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.AffineFactors
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.Floor.Ring

open Filter
open scoped BigOperators Topology

namespace ComplexShiftLimits.AffineOscillationSpec

open AffineDataSpec AffineFactorsSpec

noncomputable section

/-- The real phase after removing the constant twists at the cutoff. -/
def normalizedAffinePhase {k : ℕ} (forms : AffineForms k) (N : ShiftSpec.Positive)
    (t : Fin k → ℝ) (x : ℝ) : ℝ :=
  ∑ j, t j * Real.log ((x + affineRatio forms j) / (N.val : ℝ))

/-- Integer indices of the points (q m + r) in the interval ((a,b]). -/
def residueIndices (q : ShiftSpec.Positive) (r : ℤ) (a b : ℝ) : Finset ℤ :=
  Finset.Ioc ⌊(a - (r : ℝ)) / (q.val : ℝ)⌋ ⌊(b - (r : ℝ)) / (q.val : ℝ)⌋

/-- The contributions of a residue class, normalized by the full prefix length. -/
def affineTwistMean {k : ℕ} (forms : AffineForms k) (q : ShiftSpec.Positive)
    (r : ℤ) (N : ShiftSpec.Positive) (t : Fin k → ℝ) : ℂ :=
  (∑ m ∈ residueIndices q r 0 N.val,
      let n := (q.val : ℤ) * m + r
      if ∀ j, 0 < affineArgument forms j n then
        ∏ j, (ShiftSpec.twist (t j) (affineArgument forms j n).toNat : ℂ)
      else 0) /
    ((N.val : ℂ) * ∏ j, (ShiftSpec.twist (t j) ((forms.slope j).val * N.val) : ℂ))

def affinePhaseTaylorStatement : Prop :=
  ∀ {k : ℕ} (forms : AffineForms k) (K : ℕ) (C ε : ℝ), 0 ≤ C → 0 < ε →
    ∃ D ≥ (0 : ℝ), ∃ N₀ : ℕ, ∀ (N : ShiftSpec.Positive), N₀ ≤ N.val →
      ∀ (t : Fin k → ℝ), (∀ j, |t j| ≤ C * (N.val : ℝ) ^ K) →
      ∀ x : ℝ, ε * (N.val : ℝ) ≤ x → x ≤ (N.val : ℝ) →
        |normalizedAffinePhase forms N t x -
          Specs.combinationPhaseValue K (affineCoefficients forms N K t) (x / (N.val : ℝ))|
          ≤ D / (N.val : ℝ)

/-- Uniform over the frequencies in the stated height bound. The distance and
conductor bounds in the affine main term are unnecessary for this estimate. -/
def affineTwistAsymptoticStatement : Prop :=
  ∀ {k : ℕ} (forms : AffineForms k) (K : ℕ) (C : ℝ) (q : ShiftSpec.Positive)
    (r : ℤ), k ≤ K → 0 ≤ C →
    ∀ η > (0 : ℝ), ∃ N₀ : ℕ, ∀ (N : ShiftSpec.Positive), N₀ ≤ N.val →
      ∀ (t : Fin k → ℝ), (∀ j, |t j| ≤ C * (N.val : ℝ) ^ K) →
        ‖affineTwistMean forms q r N t -
          (1 / (q.val : ℂ)) * affineOscillatoryIntegral forms N K t‖ < η

end

end ComplexShiftLimits.AffineOscillationSpec
