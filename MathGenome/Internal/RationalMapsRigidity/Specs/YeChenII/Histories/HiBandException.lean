import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiBandRange

noncomputable section

open Filter Set

namespace YeChenII.HiBandExceptionSpec

open DiskSpec (S)
open CoverdefsSpec (IsUniformlyThick)
open RatdefsSpec (Rat)
open HistorySpec (BackwardHistory HistoryCutoffs HistoryUnits HasHistoryClearance)
open HiBandSpec (IsCompleteHistoryBand HistoryBandHasConstantStatus historyBandGreenHeight
  historyBandScale HasHistoryBandRepetition HistoryBandData IsSmallGreenBandSequence)

/-- At each positive Green threshold the number of discarded grid indices is uniformly
bounded, including bands starting at zero and bands with a change of status. -/
def historyBandExceptions_type : Prop :=
  ∀ {d : ℕ} (f : Rat d) (𝒰 : Set (Set S)), IsUniformlyThick 𝒰 →
    ∀ η ε A χ : ℝ, 0 < η → 0 < ε → 2 < A → 0 < χ →
    ∃ B : ℕ, ∀ {N : ℕ} {U : ℕ → Set S} (H : BackwardHistory f U N),
      range U ⊆ 𝒰 →
      ∀ (m : HistoryCutoffs f) (s : HistoryUnits f), HasHistoryClearance H η ε m s →
      ∀ e₀ : ℝ, {h : ℕ | ∃ a l, IsCompleteHistoryBand H A e₀ h a l ∧
        (a = 0 ∨ ¬ HistoryBandHasConstantStatus m a l ∨
          χ < historyBandGreenHeight H m a l)}.encard ≤ (B : ℕ∞)

/-- If failures at a fixed tolerance have no uniform bound, one can select failing
bands with constant status, positive initial time and both small-Green limits. -/
def historyBandFailureSequence_type : Prop :=
  ∀ {d : ℕ} (f : Rat d) (𝒰 : Set (Set S)), IsUniformlyThick 𝒰 →
    ∀ η ε A κ κ₀ τ : ℝ, 0 < η → 0 < ε → 2 < A → 0 < κ → 0 < κ₀ → 0 < τ →
    (¬ ∃ B : ℕ, ∀ {N : ℕ} {U : ℕ → Set S} (H : BackwardHistory f U N),
      range U ⊆ 𝒰 →
      ∀ (m : HistoryCutoffs f) (s : HistoryUnits f), HasHistoryClearance H η ε m s →
      ∀ e₀ : ℝ, {h : ℕ | ∃ a l, IsCompleteHistoryBand H A e₀ h a l ∧
        ¬ HasHistoryBandRepetition H a l (historyBandScale e₀ h) κ κ₀ τ}.encard ≤ (B : ℕ∞)) →
    ∃ bands : ℕ → HistoryBandData f,
      (∀ F : Filter ℕ, F ≤ atTop → IsSmallGreenBandSequence F η ε A bands) ∧
      ∀ n, let b := bands n
        range b.levels ⊆ 𝒰 ∧
        ¬ HasHistoryBandRepetition b.history b.a b.l
          (historyBandScale b.initialScale b.gridIndex) κ κ₀ τ

end YeChenII.HiBandExceptionSpec
