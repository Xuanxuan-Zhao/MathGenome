import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Phases.Phase
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CubesDefs
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open Filter
open scoped BigOperators Topology

namespace ShiftLimits.ObservedDyadicSpec

noncomputable section

/-- The mean of the normalized word norms on the prefix with endpoint (4BN). -/
def prefixMean (s m B N : ℕ) (v : Phase) : ℝ :=
  (∑ u ∈ Finset.Icc 1 (4 * B * N), OrdinaryV89.A s m v.toArithmeticSequence u) /
    (4 * B * N : ℕ)

/-- The lower constraints on the dilation parameter in the dyadic extraction. -/
def admissibleDilation (K₂ ρ : ℝ) (m B : ℕ) : Prop :=
  64 ≤ B ∧ 4 * m ≤ B ∧ 2 * K₂ * (m : ℝ) / ρ ≤ (B : ℝ)

/-- The local obstruction on an integer dyadic interval at the observed cutoff. -/
def extractionStatement : Prop :=
  ∀ (s : ℕ) (v : Phase) (N : ℕ → ℕ) (L : ℕ → ℕ → ℝ) (c₀ K₁ K₂ : ℝ),
    2 ≤ s → (∀ l, 0 < N l) → Tendsto N atTop atTop →
    0 < c₀ → 0 < K₁ → 0 < K₂ →
    (∀ m b : ℕ, 0 < m →
      Tendsto (fun l ↦ prefixMean s m (2 ^ b) (N l) v) atTop (𝓝 (L m (2 ^ b)))) →
    (∀ m b : ℕ, 0 < m → 64 ≤ 2 ^ b → 4 * m ≤ 2 ^ b →
      c₀ ≤ K₁ * (4 * L m (2 ^ b) + K₂ * (m : ℝ) / ((2 ^ b : ℕ) : ℝ)) ^
        (1 / (2 : ℝ) ^ s)) →
    let ρ := (c₀ / K₁) ^ (2 ^ s : ℕ)
    let c := ρ / 8
    ∃ (B l : ℕ → ℕ) (r₀ : ℕ) (C a b : ℝ),
      StrictMono l ∧ 0 < a ∧ 0 < b ∧ (1 : ℝ) / (2 : ℝ) ^ r₀ < c / 4 ∧
      (∀ m : ℕ, 0 < m →
        (∃ k : ℕ, B m = 2 ^ k) ∧
        admissibleDilation K₂ ρ m (B m) ∧
        (∀ k : ℕ, admissibleDilation K₂ ρ m (2 ^ k) → B m ≤ 2 ^ k) ∧
        (B m : ℝ) ≤ C * (m : ℝ) ∧ c ≤ L m (B m) ∧
        (m : ℝ) ≤ Real.log (N (l m) : ℝ) ∧
        c / 2 ≤ prefixMean s m (B m) (N (l m)) v) ∧
      ∀ᶠ m in atTop,
        2 ^ r₀ ∣ 4 * B m * N (l m) ∧
        ∃ r X : ℕ, 1 ≤ r ∧ r ≤ r₀ ∧ 0 < X ∧
          2 ^ r * X = 4 * B m * N (l m) ∧
          a * (m : ℝ) * (N (l m) : ℝ) ≤ (X : ℝ) ∧
          (X : ℝ) ≤ b * (m : ℝ) * (N (l m) : ℝ) ∧
          c / 4 ≤
            (∑ u ∈ Finset.Ioc X (2 * X), OrdinaryV89.A s m v.toArithmeticSequence u) /
              (X : ℝ)

end
end ShiftLimits.ObservedDyadicSpec
