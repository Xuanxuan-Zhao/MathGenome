import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.SharpHeight
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.SharpExamples

open Filter
open scoped BigOperators Topology

namespace ComplexShiftLimits.SharpInverseSpec

open AffineDataSpec ResidueSpec SharpExamplesSpec ShiftSpec

noncomputable section

/-- In arity `m + 1`, the same rows give a positive correlation lower bound
and obstruct any little-o improvement of the height for every factor. -/
def sharpHeightOptimalStatement : Prop :=
  ∀ (m : ℕ), 0 < m →
    ∃ ε > (0 : ℝ), ∃ δ > (0 : ℝ),
      (∀ (N : Positive) (j : Fin (m + 1)),
        IsCompletelyMultiplicative ((sharpRow m ε N).functions j) ∧
        ∀ n, ‖(sharpRow m ε N).functions j n‖ = 1) ∧
      Tendsto (fun N : Positive => affineCorrelation (sharpForms m) (sharpRow m ε N) N)
        atTop (𝓝 (sharpIntegral m ε)) ∧
      (∀ᶠ N : Positive in atTop,
        δ ≤ ‖affineCorrelation (sharpForms m) (sharpRow m ε N) N‖) ∧
      ∀ (j : Fin (m + 1)) (N : ℕ → Positive) (χ : ℕ → ModelCharacter) (s : ℕ → ℝ),
        Tendsto (fun i => (N i).val) atTop atTop →
        Asymptotics.IsLittleO atTop s (fun i => ((N i).val : ℝ) ^ m) →
        ¬ ∃ C : ℝ, ∀ᶠ i in atTop,
          ((χ i).character.conductor : ℝ) ≤ C ∧
          affineDistance (N i).val ((sharpRow m ε (N i)).functions j) (χ i) (s i) ≤ C

def sharpInverseStatement : Prop :=
  SharpHeightSpec.sharpHeightStatement ∧ sharpHeightOptimalStatement

/-- Translate by the fixed integer shifts, using the affine endpoint convention. -/
def translationForms {k : ℕ} (hk : 0 < k) (h : Fin k → ℤ)
    (hd : Function.Injective h) : AffineForms k where
  positiveArity := hk
  slope := fun _ => 1
  intercept := h
  distinctRatios := by
    intro i j hij
    apply hd
    simp only [PNat.val_ofNat, Nat.cast_one, div_one] at hij
    exact_mod_cast hij

/-- First-factor inverse and uniform cancellation for translations of bounded
multiplicative rows. The tested distance is the square root of the prime sum
with the character extended by zero on nonunits. -/
def uniformElliottStatement : Prop :=
  ∀ {k : ℕ} (hk : 0 < k) (h : Fin k → ℤ) (hd : Function.Injective h) (δ : ℝ),
    0 < δ → ∃ A > (0 : ℝ),
      (∀ (N : Positive) (row : AffineRow k 1), (∀ n, row.weight n = 1) →
        δ ≤ ‖affineCorrelation (translationForms hk h hd) row N‖ →
        ∃ (χ : ModelCharacter) (t : ℝ),
          (χ.character.conductor : ℝ) ≤ A ∧
          |t| ≤ A * (N.val : ℝ) ^ (k - 1) ∧
          affineDistanceZero N.val (row.functions ⟨0, hk⟩) χ t ≤
            A + ∑ p ∈ (Finset.Icc 1 ⌊A⌋₊).filter Nat.Prime, 1 / (p : ℝ)) ∧
      ∀ (B : ℝ), A < B →
        Real.sqrt (A + ∑ p ∈ (Finset.Icc 1 ⌊A⌋₊).filter Nat.Prime, 1 / (p : ℝ)) < B →
        ∀ (N : Positive) (row : AffineRow k 1), (∀ n, row.weight n = 1) →
          (∀ (χ : ModelCharacter) (t : ℝ), (χ.character.conductor : ℝ) ≤ B →
            |t| ≤ B * (N.val : ℝ) ^ (k - 1) →
            B ≤ Real.sqrt (affineDistanceZero N.val (row.functions ⟨0, hk⟩) χ t)) →
          ‖affineCorrelation (translationForms hk h hd) row N‖ < δ

/-- The all-moduli formulation with a real endpoint, as in KMT's
Conjecture 2.12. The threshold works uniformly in both the endpoint and the row. -/
def uniformElliottRealStatement : Prop :=
  ∀ {k : ℕ} (hk : 0 < k) (h : Fin k → ℤ) (hd : Function.Injective h) (δ : ℝ),
    0 < δ → ∃ B₀ : ℝ, 2 ≤ B₀ ∧
      ∀ (B x : ℝ), B₀ ≤ B → B ≤ x →
        ∀ (row : AffineRow k 1), (∀ n, row.weight n = 1) →
          (∀ (q : Positive) (χ : DirichletCharacter ℂ q.val) (t : ℝ),
            (q.val : ℝ) ≤ B → |t| ≤ B * x ^ (k - 1) →
            B ≤ Real.sqrt (∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime,
              (1 - (row.functions ⟨0, hk⟩ ⟨max p 1, by omega⟩ *
                star (χ (p : ZMod q.val)) * (twist (-t) p : ℂ)).re) / (p : ℝ))) →
          ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, affineSummand (translationForms hk h hd) row n) /
            (x : ℂ)‖ < δ

end

end ComplexShiftLimits.SharpInverseSpec
