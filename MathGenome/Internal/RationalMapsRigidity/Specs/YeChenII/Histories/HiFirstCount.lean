import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiFirstLoss
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiShift
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.RbEnergy

open Set
noncomputable section

namespace YeChenII.HiFirstCountSpec

open DiskSpec CoverdefsSpec RatdefsSpec HistorySpec HiBandSpec HiPullLossSpec
open HiEnergySpec DegreeDefsSpec GreenSpec HiShiftSpec

/-- The first pullbacks on the entire interval `(a,m]`, indexed by their
original times. Values outside the interval are immaterial. -/
def firstCountData {d N : ℕ} {f : Rat d} {U : ℕ → Set S}
    (h : BackwardHistory f U N) (a m : Fin (N + 1)) (r δ : ℝ) : MarkedEnergyData :=
  let x := fun i : ℤ => h.mark (Fin.ofNat (N + 1) i.toNat)
  let D := fun i : ℤ => historyBallPullback f (h.mark 0) r i.toNat (x i)
  { first := (a.val : ℤ) + 1
    last := m.val
    U := U a.val
    D := D
    V := fun i => sphericalDisk (x i) (δ * coveringRadius (D i) (x i))
    z := x }

/-- Contact counting for the first ball in §13. The premises on `r`, `m`
and the pole are the data of the first-loss construction. The same constants
apply across histories, and in particular the distance cutoff is fixed before
the threshold `T` is chosen. -/
def historyBandFirstCount_type : Prop :=
  ∀ {d : ℕ} (f : Rat d) (𝒰 : Set (Set S)), IsUniformlyThick 𝒰 →
    ∀ η ε : ℝ, 0 < η → 0 < ε →
    ∃ ξ₀ > (0 : ℝ), ∀ ξ ∈ Ioc (0 : ℝ) ξ₀,
      ∀ c₀ > (0 : ℝ), ∃ δ > (0 : ℝ), ∃ α > (0 : ℝ),
      ∃ K ≥ (1 : ℝ), ∃ K₀ ≥ (1 : ℝ), ∃ c₁ > (0 : ℝ),
      ∀ {N : ℕ} {U : ℕ → Set S} (h : BackwardHistory f U N), range U ⊆ 𝒰 →
      ∀ cutoffs units, HasHistoryClearance h η ε cutoffs units →
      ∀ (a m l : Fin (N + 1)), a < m → m ≤ l →
      ∀ (r bₛ : ℝ), 0 < r → r < Real.pi / 2 → 0 < bₛ →
        sphericalDisk (h.mark 0) r ⊆ U 0 →
        (∀ i ≤ N, Disjoint (frontier (sphericalDisk (h.mark 0) r))
          (ratIterate f i '' criticalSet univ (ratIterate f i))) →
      let D := firstCountData h a m r δ
      let E := historyWidth h a
      let γ := historyBandGreenHeight h cutoffs a l
      let q : ℤ := (m.val : ℤ) - a.val
      D.D a.val ⊆ sphericalDisk (h.mark a) (ξ * historyRadius h a) →
      bₛ * E ≤ historyWidth h m →
      0 < γ → γ ≤ 1 →
      ∀ c : HistoryCriticalPoint f, cutoffs c ≤ (a.val : ℕ∞) → c.val ∈ U a.val →
      c₀ ≤ ∑ i ∈ Finset.Ioc a m,
        sphereGreen (D.D i.val) (h.mark i) c.val ^ 2 →
      ∀ T ≥ (2 : ℝ),
      (∀ Q : ℕ, 1 ≤ Q → (haQ : a.val + Q ≤ m.val) →
        historyDistance h ⟨Q, by have := m.isLt; omega⟩ ≤ K₀ * E →
        shiftedHistoryWidth h Q (by have := m.isLt; omega)
          ⟨a.val, by have := m.isLt; omega⟩ ≤ 2 * T * E) →
      c₁ / γ - 1 ≤ (D.P α q : ℝ) ∧
      ∀ Q ∈ D.contactGaps α q,
        ∃ (j : Fin (N + 1)) (hgap : (j.val : ℤ) = (a.val : ℤ) + Q),
          sphericalDist (h.mark a) (h.mark j) ≤ 2 * ξ * historyRadius h a ∧
          coveringRadius (U a.val) (h.mark j) ≤ K * historyRadius h a ∧
          historyRadius h a ≤ K * coveringRadius (U a.val) (h.mark j) ∧
          historyDistance h ⟨Q.toNat, by have := j.isLt; omega⟩ ≤ K₀ * E ∧
          bₛ / (2 * T) ≤ historyRadius h j / coveringRadius (U a.val) (h.mark j)

end YeChenII.HiFirstCountSpec
