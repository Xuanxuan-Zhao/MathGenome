import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Base
import Mathlib.Analysis.Calculus.Deriv.Basic

open scoped BigOperators

namespace LocalUniformity.HdiffSpec

/-- The integer sample may be any consecutive block contained in the real
interval on which the derivative hypotheses hold. -/
def firstDerivativeStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (q d : ℝ → ℝ) (a b δ : ℝ) (j m n : ℤ),
      a ≤ (m : ℝ) → (n : ℝ) ≤ b → 0 < δ → δ ≤ 1 / 4 →
      ContinuousOn q (Set.Icc a b) →
      (∀ x ∈ Set.Ioo a b, HasDerivAt q (d x) x) →
      (MonotoneOn d (Set.Ioo a b) ∨ AntitoneOn d (Set.Ioo a b)) →
      (∀ x ∈ Set.Ioo a b, (j : ℝ) + δ ≤ d x ∧ d x ≤ (j : ℝ) + 1 - δ) →
      ‖∑ k ∈ Finset.Icc m n, additivePhase (q k)‖ ≤ C / δ

/-- The constant depends only on the comparability constant for the second
derivative. The two alternatives allow either constant sign. -/
def secondDerivativeStatement : Prop :=
  ∀ A : ℝ, 1 ≤ A → ∃ C : ℝ, 0 < C ∧
    ∀ (q d dd : ℝ → ℝ) (a b lam : ℝ) (m n : ℤ),
      a ≤ (m : ℝ) → (n : ℝ) ≤ b → 1 ≤ b - a → 0 < lam →
      ContinuousOn q (Set.Icc a b) →
      (∀ x ∈ Set.Ioo a b, HasDerivAt q (d x) x) →
      (∀ x ∈ Set.Ioo a b, HasDerivAt d (dd x) x) →
      ((∀ x ∈ Set.Ioo a b, lam ≤ dd x ∧ dd x ≤ A * lam) ∨
        (∀ x ∈ Set.Ioo a b, lam ≤ -dd x ∧ -dd x ≤ A * lam)) →
      ‖∑ k ∈ Finset.Icc m n, additivePhase (q k)‖ ≤
        C * ((b - a) * Real.sqrt lam + (Real.sqrt lam)⁻¹)

def SupportedOn (J : ShortInterval) (f : IntegerSequence) : Prop :=
  ∀ k ∉ J.integers, f k = 0

noncomputable def difference (h : ℤ) (f : IntegerSequence) : IntegerSequence :=
  fun k => f (k + h) * conjugate (f k)

noncomputable def iteratedDifference (hs : List ℤ) (f : IntegerSequence) : IntegerSequence :=
  hs.foldl (fun g h => difference h g) f

def iteratedDifferencingStatement : Prop :=
  ∀ r : ℕ, ∃ C : ℝ, 0 < C ∧
    ∀ (J : ShortInterval) (K : ℕ) (f : IntegerSequence) (D : ℝ),
      1 ≤ K → (K : ℝ) ≤ J.length → OneBoundedOnIntegers f → SupportedOn J f →
      0 ≤ D →
      (∀ hs : List ℤ, hs.length = r → (∀ h ∈ hs, 1 ≤ h ∧ h < (K : ℤ)) →
        ‖J.average (iteratedDifference hs f)‖ ≤ D) →
      ‖J.average f‖ ≤ C * ((K : ℝ)⁻¹ + D) ^ ((2 : ℝ) ^ r)⁻¹

end LocalUniformity.HdiffSpec
