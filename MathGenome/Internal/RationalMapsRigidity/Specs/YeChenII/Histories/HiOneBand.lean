import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiBandDefs

namespace YeChenII.HiOneBandSpec

open Set Filter DiskSpec CoverdefsSpec RatdefsSpec HiBandSpec

/-- The small-Green one-band conclusion at a test radius uniform over all
sequences and all positive precisions. -/
def historyOneBandRepetition_type : Prop :=
  ∀ {d : ℕ} (f : Rat d) (𝒰 : Set (Set S)), 2 ≤ d → IsUniformlyThick 𝒰 →
    ∀ η ε : ℝ, 0 < η → 0 < ε →
    ∃ A κ κ₀ : ℝ, 2 < A ∧ κ ∈ Ioo 0 1 ∧ 0 < κ₀ ∧
      ∀ (F : Filter ℕ) (bands : ℕ → HistoryBandData f),
        (∀ n, range (bands n).levels ⊆ 𝒰) →
        IsSmallGreenBandSequence F η ε A bands →
        ∀ τ : ℝ, 0 < τ → ∀ᶠ n in F, let b := bands n
          HasHistoryBandRepetition b.history b.a b.l
            (historyBandScale b.initialScale b.gridIndex) κ κ₀ τ

end YeChenII.HiOneBandSpec
