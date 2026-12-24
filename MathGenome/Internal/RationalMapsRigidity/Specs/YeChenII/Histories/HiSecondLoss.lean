import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiShiftWidth

noncomputable section

namespace YeChenII.HiSecondLossSpec

open Set DiskSpec CoverdefsSpec RatdefsSpec HistorySpec HiBandSpec
open HiFirstLossSpec HiPullLossSpec HiShiftSpec HiShiftWidthSpec
open DegreeDefsSpec GreenSpec BranchdefsSpec

/-- Second pullback on the shifted band. The input widths are the two
crossings and the original band range. The inverse distortion permits any
common radius factor with `σ ≤ κ` and `M * σ ≤ min ξ κ`.
The thickness family and the comparison constant precede the choice of
the threshold `T` for the energy radius ratios. -/
def historyBandSecondLoss_type : Prop :=
  ∀ {d : ℕ} (f : Rat d) (𝒰 : Set (Set S)), 2 ≤ d → IsUniformlyThick 𝒰 →
    ∃ (𝒲 : Set (Set S)) (L₀ : ℝ), 𝒰 ⊆ 𝒲 ∧ IsUniformlyThick 𝒲 ∧ 0 < L₀ ∧
    ∀ η ξ κ M β σ cStar : ℝ, 0 < η → 0 < ξ → κ ∈ Ioo 0 1 → 1 ≤ M →
      β ∈ Ioo 0 1 → σ ∈ Ioo 0 1 → σ ≤ κ → M * σ ≤ min ξ κ →
      cStar ∈ Ioc 0 1 →
    ∃ c₅ c₀ : ℝ, 0 < c₅ ∧ 0 < c₀ ∧
    ∀ T B : ℝ, 2 ≤ T → 0 < B →
    ∃ δ > (0 : ℝ),
    ∀ {N : ℕ} {U : ℕ → Set S} (h : BackwardHistory f U N), range U ⊆ 𝒰 →
    ∀ (cutoffs : HistoryCutoffs f) (units : HistoryUnits f) (ε : ℝ),
      HasHistoryClearance h η ε cutoffs units →
    ∀ (a l q : Fin (N + 1)), 1 ≤ a.val → 0 < q.val →
      HistoryBandHasConstantStatus cutoffs a l →
    let E := historyWidth h a
    let ℓ := historyInverseScale h q
    let bStar := β * σ / 8
    let γ := historyBandGreenHeight h cutoffs a l
    0 < E → E < δ * historyRadius h 0 →
    0 < historyWidth h q → 0 < ℓ → ℓ ≤ B → historyDistance h q ≤ B * E →
    (∀ j, a ≤ j → j ≤ l → cStar * E ≤ historyWidth h j ∧ historyWidth h j ≤ E) →
    ∀ (g : BackwardHistory f U (N - q.val)),
      g.mark = shiftedHistoryMark h q.val (Nat.le_of_lt_succ q.isLt) →
      HasHistoryClearance g (η / 2) ε cutoffs units →
      (∃ c C : ℝ, HasShiftedHistoryDiskBounds g κ c C M) →
    let W := historyWidth g
    Antitone W →
    ∀ (s t : Fin (N - q.val + 1)), a.val < s.val → s < t → t.val + q.val ≤ l.val →
      β * T * ℓ * E ≤ W s → W s ≤ T * ℓ * E →
      bStar * W s ≤ W t → W t ≤ σ * W s / 8 →
    ∃ r ∈ Ioo (σ / 2 * W s) (σ * W s),
      r < Real.pi / 2 ∧
      sphericalDisk (g.mark 0) r ⊆ U 0 ∧
      (∀ j ≤ N - q.val, Disjoint (frontier (sphericalDisk (g.mark 0) r))
        (ratIterate f j '' criticalSet univ (ratIterate f j))) ∧
      let D := fun i : Fin (N - q.val + 1) => historyBallPullback f (g.mark 0) r i.val (g.mark i)
      let Y := fun i : Fin (N - q.val + 1) => connectedComponentIn (D i ∩ U (i.val + q.val)) (g.mark i)
      let w := firstLossDiskWidth g r
      D 0 = sphericalDisk (g.mark 0) r ∧
      (∀ i, g.mark i ∈ D i ∧ IsAnalyticBorderedDomain (D i) ∧ D i ⊆ U i.val) ∧
      (∀ i : Fin (N - q.val), IsProperAnalyticBoundaryMap (D i.succ) (D i.castSucc) f.val ∧
        Disjoint (frontier (D i.succ)) (criticalSet univ f.val)) ∧
      D s ⊆ sphericalDisk (g.mark s) (ξ * historyRadius g s) ∧
      w s = coveringRadius (D 0) (g.mark 0) ∧ σ * W s / 2 ≤ w s ∧
      w t ≤ W t ∧ W t ≤ σ * W s / 8 ∧
      (∀ i : Fin (N - q.val + 1), 1 ≤ i.val → ∀ c : HistoryCriticalPoint f,
        (i.val : ℕ∞) < cutoffs c → c.val ∉ D i) ∧
      (∀ i j : Fin (N - q.val + 1), i.val + q.val ≤ j.val → D j ⊆ U (i.val + q.val)) ∧
      (∀ i, s < i → i ≤ t →
        let j : Fin (N + 1) := ⟨i.val + q.val, by have := i.isLt; have := q.isLt; omega⟩
        let r' := coveringRadius (D i) (g.mark i)
        let R := coveringRadius (Y i) (g.mark i)
        D i ∈ 𝒲 ∧ Y i ∈ 𝒲 ∧ D i ⊆ U a.val ∧ g.mark i ∈ D i ∩ U j.val ∧
        0 < r' ∧ 0 < historyRadius h j ∧
        c₅ * T ≤ r' / historyRadius h j ∧ r' / historyRadius h j ≤ T / cStar ∧
        (L₀ * min 1 (cStar / T)) * r' ≤ R ∧ R ≤ r' / (c₅ * T)) ∧
      ∃ c : HistoryCriticalPoint f, cutoffs c ≤ (a.val : ℕ∞) ∧ c.val ∈ U a.val ∧ 0 < γ ∧
        (∀ i, s < i → i ≤ t →
          sphereGreen (U a.val) c.val (g.mark i) ≤ γ ∧
          0 ≤ sphereGreen (D i) (g.mark i) c.val ∧ sphereGreen (D i) (g.mark i) c.val ≤ γ) ∧
        c₀ ≤ ∑ i ∈ Finset.Ioc s t, sphereGreen (D i) (g.mark i) c.val ^ 2

end YeChenII.HiSecondLossSpec
