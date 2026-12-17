import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.AffineOscillation
import Mathlib.Analysis.Asymptotics.Defs

open Filter
open scoped BigOperators Topology

namespace ComplexShiftLimits.SharpExamplesSpec

open ShiftSpec AffineDataSpec

noncomputable section

/-- The arity is (m+1), and the entry indexed by (j) reads (n+j). -/
def sharpForms (m : ℕ) : AffineForms (m + 1) where
  positiveArity := Nat.succ_pos _
  slope := fun _ => 1
  intercept := fun j => (j.val : ℤ)
  distinctRatios := by
    intro i j h
    apply Fin.ext
    simp only [PNat.val_ofNat, Nat.cast_one, div_one, Int.cast_natCast] at h
    exact_mod_cast h

def sharpFrequency (m : ℕ) (ε : ℝ) (N : Positive) (j : Fin (m + 1)) : ℝ :=
  ε * (N.val : ℝ) ^ m * (-1 : ℝ) ^ (m - j.val) * (m.choose j.val : ℝ)

def sharpRow (m : ℕ) (ε : ℝ) (N : Positive) : AffineRow (m + 1) (1 : Positive) where
  functions j n := (twist (sharpFrequency m ε N j) n.val : ℂ)
  multiplicative := by
    intro j a b _
    exact congrArg (fun z : Circle => (z : ℂ))
      ((twist (sharpFrequency m ε N j)).map_mul a.pos b.pos)
  atOne := by intro j; simp
  bounded := by intro j n; simp
  weight := fun _ => 1
  periodic := by intro n; rfl
  weightBounded := by simp

def sharpIntegral (m : ℕ) (ε : ℝ) : ℂ :=
  ∫ x in (0 : ℝ)..1, Complex.exp
    (Complex.I * (((-1 : ℝ) ^ (m - 1) * ε * ((m - 1).factorial : ℝ) / x ^ m : ℝ) : ℂ))

def sharpMomentsStatement : Prop :=
  ∀ (m : ℕ) (ε : ℝ) (N : Positive) (l : ℕ), l ≤ m →
    ∑ j : Fin (m + 1), sharpFrequency m ε N j * (j.val : ℝ) ^ l =
      if l = m then ε * (N.val : ℝ) ^ m * (m.factorial : ℝ) else 0

def sharpCorrelationLimitStatement : Prop :=
  ∀ (m : ℕ), 0 < m → ∀ ε : ℝ,
    Tendsto (fun N : Positive => affineCorrelation (sharpForms m) (sharpRow m ε N) N)
      atTop (𝓝 (sharpIntegral m ε))

def sharpIntegralNonzeroStatement : Prop :=
  ∀ (m : ℕ), 0 < m → ∃ ε₀ > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε < ε₀ →
    sharpIntegral m ε ≠ 0

def sharpNoLowerHeightStatement : Prop :=
  ∀ (m : ℕ), 0 < m → ∀ (ε : ℝ), 0 < ε → ∀ (j : Fin (m + 1))
    (N : ℕ → Positive) (χ : ℕ → ResidueSpec.ModelCharacter) (s : ℕ → ℝ),
    Tendsto (fun i => (N i).val) atTop atTop →
    Asymptotics.IsLittleO atTop s (fun i => ((N i).val : ℝ) ^ m) →
    ¬ ∃ C : ℝ, ∀ᶠ i in atTop,
      ((χ i).character.conductor : ℝ) ≤ C ∧
      affineDistance (N i).val ((sharpRow m ε (N i)).functions j) (χ i) (s i) ≤ C

end
end ComplexShiftLimits.SharpExamplesSpec
