import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.History

namespace YeChenII.HiShiftCutSpec

open DiskSpec (S)
open CoverdefsSpec (coveringRadius)
open RatdefsSpec (Rat)
open HistorySpec

/-- The single bound at each finite cutoff controls every later level,
including level zero when the cutoff is zero. -/
def historyCutoffBounds_type : Prop :=
  ∀ {d : ℕ} {f : Rat d} {U : ℕ → Set S},
    IsHistorySystem f U → ∀ (m : HistoryCutoffs f) (s : HistoryUnits f),
      (∀ c : HistoryCriticalPoint f, ∀ k : ℕ,
        m c = (k : ℕ∞) → coveringRadius (U k) c.val ≤ (s c).val) →
      ∀ (c : HistoryCriticalPoint f) (i : ℕ), m c ≤ (i : ℕ∞) →
        coveringRadius (U i) c.val ≤ (s c).val

/-- Shifting to the levels `U (j + i)` preserves the late bounds with
the same units. A finite cutoff is truncated by the shift, and an
infinite cutoff remains infinite. -/
def shiftHistoryCutoffBounds_type : Prop :=
  ∀ {d : ℕ} {f : Rat d} {U : ℕ → Set S},
    IsHistorySystem f U → ∀ (m : HistoryCutoffs f) (s : HistoryUnits f),
      (∀ c : HistoryCriticalPoint f, ∀ k : ℕ,
        m c = (k : ℕ∞) → coveringRadius (U k) c.val ≤ (s c).val) →
      ∀ (j : ℕ) (c : HistoryCriticalPoint f),
        (∀ k : ℕ, m c = (k : ℕ∞) →
          shiftHistoryCutoffs j m c = ((k - j : ℕ) : ℕ∞) ∧
          j + (k - j) = max j k) ∧
        (m c = ⊤ → shiftHistoryCutoffs j m c = ⊤) ∧
        (∀ i : ℕ, shiftHistoryCutoffs j m c ≤ (i : ℕ∞) →
          coveringRadius (U (j + i)) c.val ≤ (s c).val)

end YeChenII.HiShiftCutSpec
