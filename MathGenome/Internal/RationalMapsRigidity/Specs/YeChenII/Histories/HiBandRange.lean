import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiBandDefs
import Mathlib.Data.Set.Card

noncomputable section

namespace YeChenII.HiBandRangeSpec

open DiskSpec (S)
open RatdefsSpec (Rat)
open CoverdefsSpec (IsUniformlyThick)
open HistorySpec (BackwardHistory HistoryCutoffs HistoryUnits HasHistoryClearance
  historyRadius historyWidth)
open HiBandSpec (IsCompleteHistoryBand historyBandScale historyBandWidth
  HistoryBandHasConstantStatus)

/-- The endpoints of a complete band are determined uniquely, with the width
estimates for the band range in the manuscript. -/
def historyBandRange_type : Prop :=
  ∀ {d N : ℕ} {f : Rat d} {U : ℕ → Set S} (H : BackwardHistory f U N)
    {β A e₀ : ℝ} {h : ℕ},
    β ∈ Set.Ioo 0 1 →
    (∀ i, 0 < historyWidth H i) →
    (∀ i : Fin N, β ≤ historyWidth H i.succ / historyWidth H i.castSucc ∧
      historyWidth H i.succ / historyWidth H i.castSucc ≤ 1) →
    2 < A → historyRadius H 0 / 2 ≤ e₀ → e₀ ≤ historyRadius H 0 →
    historyWidth H (Fin.last N) ≤ historyBandScale e₀ h / A →
    ∃ a l, IsCompleteHistoryBand H A e₀ h a l ∧
      (∀ a' l', IsCompleteHistoryBand H A e₀ h a' l' → a' = a ∧ l' = l) ∧
      a < l ∧
      historyBandScale e₀ h ≤ historyBandWidth H a ∧
      historyBandWidth H a ≤ historyBandScale e₀ h / β ∧
      β ^ 2 / A * historyBandWidth H a ≤ historyWidth H l ∧
      historyWidth H l ≤ historyBandWidth H a / A

/-- Grid indices separated by at least the indicated number of steps have
disjoint closed band intervals, in chronological order. -/
def historyBandsSeparated_type : Prop :=
  ∀ {d N : ℕ} {f : Rat d} {U : ℕ → Set S} (H : BackwardHistory f U N)
    {β A e₀ : ℝ} {k h h' : ℕ} {a l a' l' : Fin (N + 1)},
    β ∈ Set.Ioo 0 1 →
    (∀ i, 0 < historyWidth H i) →
    (∀ i : Fin N, β ≤ historyWidth H i.succ / historyWidth H i.castSucc ∧
      historyWidth H i.succ / historyWidth H i.castSucc ≤ 1) →
    1 / (2 : ℝ) ^ k < β ^ 2 / A → h + k ≤ h' →
    IsCompleteHistoryBand H A e₀ h a l → IsCompleteHistoryBand H A e₀ h' a' l' →
    l.val + 1 ≤ a'.val

/-- Across the whole grid, the number of bands containing time zero or a
change of any critical label's status is bounded in terms of the grid spacing
and the degree. This bound is independent of the history length and cutoffs. -/
def historyExceptionalBandsBound_type : Prop :=
  ∀ {d N : ℕ} {f : Rat d} {U : ℕ → Set S} (H : BackwardHistory f U N)
    (m : HistoryCutoffs f) {β A e₀ : ℝ} {k : ℕ},
    β ∈ Set.Ioo 0 1 →
    (∀ i, 0 < historyWidth H i) →
    (∀ i : Fin N, β ≤ historyWidth H i.succ / historyWidth H i.castSucc ∧
      historyWidth H i.succ / historyWidth H i.castSucc ≤ 1) →
    2 < A → 1 / (2 : ℝ) ^ k < β ^ 2 / A →
    {h : ℕ | ∃ a l, IsCompleteHistoryBand H A e₀ h a l ∧
      (a = 0 ∨ ¬ HistoryBandHasConstantStatus m a l)}.encard ≤
      (↑(k * (2 * d - 1)) : ℕ∞)

/-- The number of exceptional bands has a common bound at fixed map,
thickness family, clearance thresholds and band parameter. -/
def historyExceptionalBandsUniform_type : Prop :=
  ∀ {d : ℕ} (f : Rat d) (𝒰 : Set (Set S)), IsUniformlyThick 𝒰 →
    ∀ η ε A : ℝ, 0 < η → 0 < ε → 2 < A →
    ∃ B : ℕ, ∀ {N : ℕ} {U : ℕ → Set S} (H : BackwardHistory f U N),
      Set.range U ⊆ 𝒰 →
      ∀ (m : HistoryCutoffs f) (s : HistoryUnits f), HasHistoryClearance H η ε m s →
      ∀ e₀ : ℝ, {h : ℕ | ∃ a l, IsCompleteHistoryBand H A e₀ h a l ∧
        (a = 0 ∨ ¬ HistoryBandHasConstantStatus m a l)}.encard ≤ (B : ℕ∞)

end YeChenII.HiBandRangeSpec
