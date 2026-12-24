import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiSecondLoss
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.RbEnergy

noncomputable section

namespace YeChenII.HiSecondContactsSpec

open Set DiskSpec CoverdefsSpec RatdefsSpec HistorySpec HiBandSpec
open HiFirstLossSpec HiPullLossSpec HiShiftSpec HiShiftWidthSpec
open DegreeDefsSpec GreenSpec BranchdefsSpec HiEnergySpec

/-- Integer indexing of the shifted interval `(s,t]` for the marked energy lemma. -/
def secondContactData {d N n : ℕ} {f : Rat d} {U : ℕ → Set S}
    (g : BackwardHistory f U n) (a q : Fin (N + 1)) (s t : Fin (n + 1))
    (r : ℝ) : MarkedEnergyData where
  first := (s.val : ℤ) + 1
  last := t.val
  U := U a.val
  D i := historyBallPullback f (g.mark 0) r i.toNat
    (g.mark ⟨min i.toNat n, by omega⟩)
  V i := U (i.toNat + q.val)
  z i := g.mark ⟨min i.toNat n, by omega⟩

/-- The second energy application and the estimates after pushing a contact
to the two levels (s) and (0). The constants of the radius and derivative
comparisons are fixed before the large width threshold. -/
def historyBandSecondContacts_type : Prop :=
  ∀ {d : ℕ} (f : Rat d) (𝒰 : Set (Set S)), 2 ≤ d → IsUniformlyThick 𝒰 →
    ∃ ξ₀ > (0 : ℝ), ∀ η ε ξ κ M β σ cStar : ℝ, 0 < η → 0 < ε →
      ξ ∈ Ioc 0 ξ₀ → κ ∈ Ioo 0 1 → 2 * ξ < κ → 1 ≤ M →
      β ∈ Ioo 0 1 → σ ∈ Ioo 0 1 → σ ≤ κ → M * σ ≤ min ξ κ →
      cStar ∈ Ioc 0 1 →
    ∃ K C₄ α T₀ : ℝ, 0 < K ∧ 0 < C₄ ∧ 0 < α ∧ 2 ≤ T₀ ∧
    ∀ T : ℝ, T₀ ≤ T → ∃ c₂ > (0 : ℝ), ∀ B > (0 : ℝ),
    ∃ δ > (0 : ℝ),
    ∀ {N : ℕ} {U : ℕ → Set S} (h : BackwardHistory f U N), range U ⊆ 𝒰 →
    ∀ (cutoffs : HistoryCutoffs f) (units : HistoryUnits f),
      HasHistoryClearance h η ε cutoffs units →
    ∀ (a l q : Fin (N + 1)), 1 ≤ a.val → 0 < q.val →
      HistoryBandHasConstantStatus cutoffs a l →
    let E := historyWidth h a
    let ℓ := historyInverseScale h q
    let bStar := β * σ / 8
    let γ := historyBandGreenHeight h cutoffs a l
    γ ≤ 1 → 0 < E → E < δ * historyRadius h 0 →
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
      r < Real.pi / 2 ∧ sphericalDisk (g.mark 0) r ⊆ U 0 ∧
      (∀ j ≤ N - q.val, Disjoint (frontier (sphericalDisk (g.mark 0) r))
        (ratIterate f j '' criticalSet univ (ratIterate f j))) ∧
      let data := secondContactData g a q s t r
      0 < γ ∧ c₂ / γ - 1 ≤ (data.P α q.val : ℝ) ∧
      ∀ i ∈ data.indices, ∀ j ∈ data.indices,
        0 < j - i → j - i < (q.val : ℤ) → data.HasContact α i j →
        let u := q.val - (j - i).toNat
        let p : Fin (N + 1) := ⟨s.val + u, by
          have := s.isLt
          have := q.isLt
          dsimp [u]
          omega⟩
        let v : Fin (N + 1) := ⟨u, by dsimp [u]; have := q.isLt; omega⟩
        let ρ := historyRadius g s
        let R := coveringRadius (U s.val) (h.mark p)
        let J := sphereSphericalDeriv (ratIterate f s.val) (h.mark p)
        0 < u ∧ u < q.val ∧
        h.mark p ∈ U s.val ∧
        sphericalDist (g.mark s) (h.mark p) ≤ 2 * ξ * ρ ∧
        R ≤ K * ρ ∧ ρ ≤ K * R ∧
        sphericalDist (h.mark v) (h.mark q) ≤ C₄ * T * ℓ * E ∧
        J ≤ M * (W s / ρ) ∧ W s / ρ ≤ M * J ∧
        historyInverseScale h v * historyWidth h p / historyRadius h p = J

end YeChenII.HiSecondContactsSpec
