import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiBandDefs
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiPullLoss

open Set
noncomputable section

namespace YeChenII.HiFirstLossSpec

open DiskSpec CoverdefsSpec RatdefsSpec HistorySpec HiBandSpec HiPullLossSpec
open DegreeDefsSpec GreenSpec

/-- The width at a mark measured in the component of the pullback of the terminal disk. -/
def firstLossDiskWidth {d N : ℕ} {f : Rat d} {U : ℕ → Set S}
    (h : BackwardHistory f U N) (r : ℝ) (i : Fin (N + 1)) : ℝ :=
  coveringRadius (historyBallPullback f (h.mark 0) r i.val (h.mark i)) (h.mark i) *
    sphereSphericalDeriv (ratIterate f i.val) (h.mark i)

/-- First loss in a complete clear band. The radius factor can be chosen uniformly
small enough to exclude early labels on every band, using the terminal width bound.
In particular the conclusion applies along the small-Green sequences. -/
def historyBandFirstLoss_type : Prop :=
  ∀ {d : ℕ} (f : Rat d) (𝒰 : Set (Set S)), IsUniformlyThick 𝒰 →
    ∀ η ε ξ : ℝ, 0 < η → 0 < ε → 0 < ξ →
    ∃ β σ c₀ : ℝ, β ∈ Ioo 0 1 ∧ σ ∈ Ioo 0 1 ∧ 0 < c₀ ∧
      ∀ A : ℝ, 2 < A → 1 / A < β * σ / 8 →
      ∀ {N : ℕ} {U : ℕ → Set S} (h : BackwardHistory f U N), range U ⊆ 𝒰 →
      ∀ (cutoffs : HistoryCutoffs f) (units : HistoryUnits f),
        HasHistoryClearance h η ε cutoffs units →
      ∀ (e₀ : ℝ) (k : ℕ) (a l : Fin (N + 1)),
        IsCompleteHistoryBand h A e₀ k a l →
        1 ≤ a.val → HistoryBandHasConstantStatus cutoffs a l →
        let E := historyWidth h a
        let γ := historyBandGreenHeight h cutoffs a l
        ∃ (m : Fin (N + 1)) (r : ℝ) (I : S → S),
          IsLeast {i | a < i ∧ historyWidth h i ≤ σ * E / 8} m ∧
          m < l ∧ (β * σ / 8) * E ≤ historyWidth h m ∧
          r ∈ Ioo (σ / 2 * E) (σ * E) ∧ r < Real.pi / 2 ∧
          (∀ i ≤ N, Disjoint (frontier (sphericalDisk (h.mark 0) r))
            (ratIterate f i '' criticalSet univ (ratIterate f i))) ∧
          IsHistoryInverseBranch h a 0 (σ * E) I ∧
          MapsTo I (sphericalDisk (h.mark 0) (σ * E))
            (sphericalDisk (h.mark a) (ξ * historyRadius h a)) ∧
          let D := fun i : Fin (N + 1) => historyBallPullback f (h.mark 0) r i.val (h.mark i)
          D a = I '' sphericalDisk (h.mark 0) r ∧
          firstLossDiskWidth h r a = coveringRadius (D 0) (h.mark 0) ∧
          σ * E / 2 ≤ firstLossDiskWidth h r a ∧
          firstLossDiskWidth h r m ≤ historyWidth h m ∧ historyWidth h m ≤ σ * E / 8 ∧
          (∀ i, a ≤ i → i ≤ l → ∀ c : HistoryCriticalPoint f,
            (i.val : ℕ∞) < cutoffs c → c.val ∉ D i) ∧
          ∃ c : HistoryCriticalPoint f, cutoffs c ≤ (a.val : ℕ∞) ∧ c.val ∈ U a.val ∧
            (∀ i, a < i → i ≤ m → 0 ≤ sphereGreen (D i) (h.mark i) c.val ∧
              sphereGreen (D i) (h.mark i) c.val ≤ γ) ∧
            c₀ ≤ ∑ i ∈ Finset.Ioc a m, sphereGreen (D i) (h.mark i) c.val ^ 2 ∧ 0 < γ

end YeChenII.HiFirstLossSpec
