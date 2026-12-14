import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.SpGaps

open Filter
open scoped Topology Classical

namespace LocalUniformity.SpSelectSpec

open SpGapsSpec

/-- Uniformly over the centres and all sublists of sufficient size, bound
the deleted fraction by the two terms of the translated small-gap estimate. -/
def smallGapFractionStatement : Prop :=
  ∀ (D : ℕ) (Δ Cg : ℝ), 1 ≤ D → 0 < Δ → Δ ≤ WidthSpec.delta → 1 ≤ Cg →
    ∃ C : ℝ, 0 < C ∧
      ∀ {ι : Type*} (l : Filter ι)
        (N T r : ι → ℝ) (n : ι → ℕ) (z : (i : ι) → Fin (n i) → ℝ)
        (E : (i : ι) → Finset (Record (n i))),
      Tendsto N l atTop →
      SpScaleSpec.GramRequirement l D Δ (fun i => Real.log (N i)) T →
      (∀ᶠ i in l, IsRetainedList Cg (N i) (T i) (r i) (z i) (E i)) →
      (Tendsto (fun i =>
        Real.log (N i) ^ ((SpScaleSpec.a0 D : ℝ) + 1 - 2 * SpScaleSpec.A1 D) +
          ((n i : ℝ) / N i) *
            Real.log (N i) ^ ((SpScaleSpec.a0 D : ℝ) + 2 * SpScaleSpec.A1 D -
              SpScaleSpec.K0 D)) l (𝓝 0) ∧
      ∀ᶠ i in l, ∀ F ⊆ E i, densityThreshold D (N i) (T i) (n i) ≤ (F.card : ℝ) →
        ∀ c : ℝ,
          ((F.filter fun e => |gap (N i) (z i) e - c| ≤ smallGapCutoff D (N i)).card : ℝ)
            ≤ C * (Real.log (N i) ^ ((SpScaleSpec.a0 D : ℝ) + 1 - 2 * SpScaleSpec.A1 D) +
                ((n i : ℝ) / N i) *
                  Real.log (N i) ^ ((SpScaleSpec.a0 D : ℝ) + 2 * SpScaleSpec.A1 D -
                    SpScaleSpec.K0 D)) * (F.card : ℝ))

/-- One signed scale captures a fixed multiple of 1/log S of the input
records, all strictly outside the deleted interval. -/
def selectScaleStatement : Prop :=
  ∀ (D : ℕ) (Δ Cg C₀ : ℝ), 1 ≤ D → 0 < Δ → Δ ≤ WidthSpec.delta →
    1 ≤ Cg → 0 ≤ C₀ →
    ∃ C b : ℝ, 0 < C ∧ 0 < b ∧
      ∀ {ι : Type*} (l : Filter ι)
        (N T r : ι → ℝ) (n : ι → ℕ) (z : (i : ι) → Fin (n i) → ℝ)
        (E : (i : ι) → Finset (Record (n i))),
      Tendsto N l atTop →
      SpScaleSpec.GramRequirement l D Δ (fun i => Real.log (N i)) T →
      (∀ᶠ i in l, IsRetainedList Cg (N i) (T i) (r i) (z i) (E i)) →
      ∀ᶠ i in l, ∀ F ⊆ E i, densityThreshold D (N i) (T i) (n i) ≤ (F.card : ℝ) →
        ∀ c : ℝ, |c| ≤ C₀ * r i →
          ∃ ε U : ℝ, ∃ G : Finset (Record (n i)),
            IsSelectionScale D C (N i) (r i) c ε U ∧ G ⊆ F ∧
            (∀ e ∈ G, smallGapCutoff D (N i) < |gap (N i) (z i) e - c| ∧
              normalizedGap (N i) (z i) c ε U e ∈ Set.Icc (1 : ℝ) 2) ∧
            b / Real.log (Real.log (N i)) * (F.card : ℝ) ≤ (G.card : ℝ)

/-- The density after up to D character losses and D+1 scale selections
exceeds the threshold required to reuse the gap estimate. -/
def descentBudgetStatement : Prop :=
  ∀ (D : ℕ) (B : ℝ), 1 ≤ D → 1 ≤ B →
    ∀ᶠ S : ℝ in atTop, ∀ j k : ℕ, j ≤ D + 1 → k ≤ D →
      S ^ (-(SpScaleSpec.a0 D : ℝ)) <
        S⁻¹ / ((B * Real.log S) ^ j * (B * (1 + Real.sqrt (Real.log S))) ^ k)

end LocalUniformity.SpSelectSpec
