import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.DenseCube
import Mathlib.Algebra.MvPolynomial.Degrees

open scoped BigOperators InnerProductSpace

namespace ArithmeticShiftLaws.WideAnnulusSpec

open CoreSpec MaxDetScaleSpec BalancedColour.Specs BinExperimentSpec SwitchLawSpec
  NormalizeDataSpec

noncomputable section

abbrev Polynomial (d : ℕ) := MvPolynomial (Fin d) ℂ

def evaluate {d : ℕ} (p : Polynomial d) (x : Row d) : ℂ :=
  MvPolynomial.eval (fun i => (x i : ℂ)) p

/-- The ordinary prefix proportion of the closed exponential annulus. -/
def proportion {d : ℕ} (N : ℕ) (r : ℕ → ℕ) (Y : ℕ → Row d)
    (p : ℕ → Polynomial d) (direction : Row d) (l L : ℝ) : ℝ := by
  classical
  exact ((Finset.Icc 1 N).filter fun n =>
    l ≤ Real.exp ⟪direction, Y n⟫_ℝ * ‖evaluate (p (r n)) (Y n)‖ ∧
    Real.exp ⟪direction, Y n⟫_ℝ * ‖evaluate (p (r n)) (Y n)‖ ≤ L).card / (N : ℝ)

/-- Quantification over the fixed normalization, its positive scale and all test polynomials. -/
def OnNormalizedRows (D : ℕ) (ηmin : ℝ)
    (Q : ∀ d : ℕ, ℕ → ℝ → ℝ → (ℕ → ℕ) → (ℕ → Row d) →
      (ℕ → Polynomial d) → Row d → Prop) : Prop := by
  classical
  exact ∀ {N m : ℕ} {ε α β M V : ℝ} {w : ℝ → ℝ} {initial : Finset ℕ}
    {a : ℕ → Row m} (data : Normalization N D m ε α β ηmin M V w initial a),
    0 < N → 0 < D → 0 < ε → α < β → β < 1 / 4 → 0 < ηmin → IsBinWindow w →
    (((Finset.Icc 1 N).filter fun n => ¬ HasLargePrime ((N : ℝ) ^ β) n).card : ℝ)
      ≤ ε * N / 2 →
    0 < data.d →
    let P := primePool N α data.exceptions
    ∀ (scale : PositiveScale N D ε β ηmin w P data.coordinates.labels data.B data.H)
      (p : ℕ → Polynomial data.d), (∀ r, (p r).totalDegree ≤ D) →
    ∀ direction : Row data.d,
      Q data.d N ε scale.η (primePart data.exceptions)
        (fun n => matrixMul data.B (primeContribution P data.coordinates.labels n)) p direction

def quantitativeStatement : Prop :=
  ∀ D ηmin, OnNormalizedRows D ηmin fun _ N ε η r Y p direction =>
    ∀ l L : ℝ, 0 < l → l < L →
    ε ≤ proportion N r Y p direction l L →
    1 ≤ ((2 : ℝ) ^ (D + 1) - 1) * (L / l) * Real.exp (-η * ‖direction‖)

def fixedAnnulusStatement : Prop :=
  ∀ (D : ℕ) (ηmin l L : ℝ), 0 < ηmin → 0 < l → l < L →
    ∃ C : ℝ, 0 < C ∧ OnNormalizedRows D ηmin (fun _ N ε _ r Y p direction =>
      C < ‖direction‖ → proportion N r Y p direction l L < ε)

def growingAnnulusStatement : Prop :=
  ∀ (D : ℕ) (ηmin : ℝ), 0 < ηmin →
    ∃ C : ℝ, 0 < C ∧ OnNormalizedRows D ηmin (fun _ N ε η r Y p direction =>
      C < ‖direction‖ →
      ∀ γ : ℝ, 0 < γ → γ ≤ η / 4 →
        proportion N r Y p direction (Real.exp (-γ * ‖direction‖)) (Real.exp (γ * ‖direction‖)) < ε)

end

end ArithmeticShiftLaws.WideAnnulusSpec
