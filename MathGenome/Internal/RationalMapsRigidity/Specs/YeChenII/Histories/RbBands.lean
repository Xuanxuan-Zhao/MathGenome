import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiBandDefs
import Mathlib.Data.Set.Card

namespace YeChenII.RbBandsSpec

open Set Filter DiskSpec CoverdefsSpec RatdefsSpec HistorySpec HiBandSpec LimitSpec

/-- Grid indices of complete bands without the required repetition. -/
def historyBandFailureIndices {d N : ℕ} {f : Rat d} {U : ℕ → Set S}
    (H : BackwardHistory f U N) (A e₀ κ κ₀ τ : ℝ) : Set ℕ :=
  {h | ∃ a l, IsCompleteHistoryBand H A e₀ h a l ∧
    ¬ HasHistoryBandRepetition H a l (historyBandScale e₀ h) κ κ₀ τ}

/-- Proposition 13.2 and the passage of its uniform exception bound to the
ultralimit on fixed grid indices. -/
def historyBands_type : Prop :=
  ∀ {d : ℕ} (f : Rat d) (𝒰 : Set (Set S)), 2 ≤ d → IsUniformlyThick 𝒰 →
    ∀ η ε : ℝ, 0 < η → 0 < ε →
    ∃ A κ κ₀ : ℝ, 2 < A ∧ κ ∈ Ioo 0 1 ∧ 0 < κ₀ ∧
      ∀ τ : ℝ, 0 < τ → ∃ B : ℕ,
        (∀ {N : ℕ} {U : ℕ → Set S} (H : BackwardHistory f U N),
          range U ⊆ 𝒰 →
          ∀ (m : HistoryCutoffs f) (s : HistoryUnits f), HasHistoryClearance H η ε m s →
          ∀ e₀ : ℝ, (historyBandFailureIndices H A e₀ κ κ₀ τ).encard ≤ (B : ℕ∞)) ∧
        (∀ (u : FreeUltrafilter) (N : ℕ → ℕ) (U : ℕ → ℕ → Set S)
          (H : ∀ n, BackwardHistory f (U n) (N n))
          (m : ℕ → HistoryCutoffs f) (s : ℕ → HistoryUnits f) (e₀ : ℕ → ℝ),
          (∀ᶠ n in freeFilter u, range (U n) ⊆ 𝒰 ∧ HasHistoryClearance (H n) η ε (m n) (s n)) →
          {h : ℕ | ∀ᶠ n in freeFilter u,
            h ∈ historyBandFailureIndices (H n) A (e₀ n) κ κ₀ τ}.encard ≤ (B : ℕ∞))

end YeChenII.RbBandsSpec
