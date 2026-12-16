import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Phases.Phase
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CubesDefs

open Filter
open scoped Topology BigOperators

namespace ShiftLimits.ObservedPrefixSpec

/-- The mean of the length-`m` Gowers norms over starts in the prefix of length
`4 * B * N`. The windows themselves are taken in the original sequence. -/
noncomputable def prefixNormMean (s m B N : ℕ) (v : Phase) : ℝ :=
  (∑ u ∈ Finset.Icc 1 (4 * B * N), OrdinaryV89.A s m v.toArithmeticSequence u) /
    ((4 * B * N : ℕ) : ℝ)

/-- The observed-cutoff prefix estimate in Section 40, equation (os:prefix). -/
def prefixEstimate : Prop :=
  ∀ (s : ℕ) (hs : 2 ≤ s) (v : Fin s → Phase) (h : Fin s → ℤ)
    (N : ℕ → ℕ) (γ : ℂ),
    Function.Injective h → h ⟨0, by omega⟩ = 0 →
    (∀ l, 0 < N l) → Tendsto N atTop atTop → γ ≠ 0 →
    Tendsto (fun l ↦ Phase.mixedShiftAverage (N l) v h) atTop (𝓝 γ) →
    ∃ (φ : ℕ → ℕ) (L : ℕ → ℕ → ℝ) (c K₁ K₂ : ℝ),
      StrictMono φ ∧ 0 < c ∧ 0 < K₁ ∧ 0 < K₂ ∧
      ∀ m B : ℕ, 0 < m → 64 ≤ B → (∃ j : ℕ, B = 2 ^ j) →
        Tendsto (fun l ↦ prefixNormMean s m B (N (φ l)) (v ⟨0, by omega⟩))
          atTop (𝓝 (L m B)) ∧
        (4 * m ≤ B →
          c ≤ K₁ * (4 * L m B + K₂ * (m : ℝ) / (B : ℝ)) ^ ((2 ^ s : ℝ)⁻¹))

end ShiftLimits.ObservedPrefixSpec
