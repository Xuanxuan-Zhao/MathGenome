import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiFirstLoss
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiShift
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.RbLocal

noncomputable section

namespace YeChenII.HiShiftWidthSpec

open Set DiskSpec RatdefsSpec CoverdefsSpec HistorySpec HiBandSpec HiShiftSpec
open HiLiftsSpec (HasDiskBounds)

/-- The shifts satisfying the width test in the first band. -/
def historyWideShifts {d N : ℕ} {f : Rat d} {U : ℕ → Set S}
    (h : BackwardHistory f U N) (a m : Fin (N + 1)) (T : ℝ) : Set (Fin (N + 1)) :=
  {q | 0 < q.val ∧ ∃ _hq : a.val + q.val ≤ m.val,
    2 * T * historyWidth h a <
      shiftedHistoryWidth h q.val (by omega) ⟨a.val, by omega⟩}

/-- Uniform forward and inverse estimates at every segment of the shifted history. -/
def HasShiftedHistoryDiskBounds {d N : ℕ} {f : Rat d} {U : ℕ → Set S}
    (h : BackwardHistory f U N) (κ c C M : ℝ) : Prop :=
  ∃ I : Fin (N + 1) → Fin (N + 1) → S → S,
    ∀ i j, j ≤ i →
      let F := ratIterate f (i.val - j.val)
      let ρ := historyRadius h i
      let b := ρ * sphereSphericalDeriv F (h.mark i)
      let D := sphericalDisk (h.mark i) (κ * ρ)
      0 < ρ ∧ 0 < b ∧ D ⊆ U i.val ∧
      SphereUnivalentOn D F ∧ MapsTo F D (U j.val) ∧
      HasDiskBounds F (h.mark i) (h.mark j) ρ b κ c C M ∧
      IsHistoryInverseBranch h i j (κ * b) (I i j) ∧
      HasDiskBounds (I i j) (h.mark j) (h.mark i) b ρ κ c C M

/-- The minimizing shift and the two first width crossings. The relative
smallness inequality holds eventually under the small-Green band hypotheses.
The terminal estimate is uniform even when the positive inverse scales tend to zero. -/
def historyMinimizingShiftWidths_type : Prop :=
  ∀ {d : ℕ} (f : Rat d) (𝒰 : Set (Set S)), IsUniformlyThick 𝒰 →
    ∀ η ε : ℝ, 0 < η → 0 < ε →
    ∃ κ c C M C₀ : ℝ,
      κ ∈ Ioo 0 1 ∧ 0 < c ∧ 0 < C ∧ 1 ≤ M ∧ 0 < C₀ ∧
      ∀ ξ > (0 : ℝ), ∃ β ∈ Ioo (0 : ℝ) 1, ∃ σ ∈ Ioo (0 : ℝ) 1,
      let bStar := β * σ / 8
      ∀ K₀ T C₃ : ℝ, 1 ≤ K₀ → 2 ≤ T → 1 ≤ C₃ →
      ∃ B δ : ℝ, 0 < B ∧ 0 < δ ∧
        ∀ A : ℝ, 2 < A → 1 / A < bStar → 2 * C₀ / bStar < A →
        ∀ {N : ℕ} {U : ℕ → Set S} (h : BackwardHistory f U N), range U ⊆ 𝒰 →
        ∀ (cutoffs : HistoryCutoffs f) (units : HistoryUnits f),
          HasHistoryClearance h η ε cutoffs units →
        ∀ (e₀ : ℝ) (k : ℕ) (a l : Fin (N + 1)),
          IsCompleteHistoryBand h A e₀ k a l → 1 ≤ a.val →
          HistoryBandHasConstantStatus cutoffs a l →
          let E := historyWidth h a
          E < δ * historyRadius h 0 →
          ∃ m : Fin (N + 1),
            IsLeast {i | a < i ∧ historyWidth h i ≤ σ * E / 8} m ∧
            m < l ∧ bStar * E ≤ historyWidth h m ∧
            let eligible := historyWideShifts h a m T
            let cost := fun q => historyDistance h q + C₃ * historyInverseScale h q * E
            (∃ q ∈ eligible, historyDistance h q ≤ K₀ * E) →
            ∃ q ∈ eligible, (∀ u ∈ eligible, cost q ≤ cost u) ∧
              historyDistance h q ≤ B * E ∧ historyInverseScale h q ≤ B ∧
              0 < historyInverseScale h q ∧
              ∃ hq : q.val ≤ N, ∃ aq lq : Fin (N - q.val + 1),
                aq.val = a.val ∧ lq.val = l.val - q.val ∧
                ∃ g : BackwardHistory f U (N - q.val),
                  g.mark = shiftedHistoryMark h q.val hq ∧
                  HasHistoryClearance g (η / 2) ε cutoffs units ∧
                  HasShiftedHistoryDiskBounds g κ c C M ∧
                  let ℓ := historyInverseScale h q
                  let W := historyWidth g
                  (∀ i, W i = ℓ * shiftedHistoryWidth h q.val hq i) ∧
                  (∀ i, 0 < W i) ∧ Antitone W ∧
                  (∀ i : Fin (N - q.val), β ≤ W i.succ / W i.castSucc) ∧
                  2 * T * ℓ * E < W aq ∧ W lq ≤ C₀ * ℓ * historyWidth h l ∧
                  ∃ s t : Fin (N - q.val + 1),
                    IsLeast {i | aq ≤ i ∧ W i ≤ T * ℓ * E} s ∧
                    IsLeast {i | s < i ∧ W i ≤ σ * W s / 8} t ∧
                    aq < s ∧ s < t ∧ t ≤ lq ∧
                    β * T * ℓ * E ≤ W s ∧ W s ≤ T * ℓ * E ∧
                    bStar * W s ≤ W t ∧ W t ≤ σ * W s / 8

end YeChenII.HiShiftWidthSpec
