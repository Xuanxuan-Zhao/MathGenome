import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.History

noncomputable section

namespace YeChenII.HiGrowthEarlySpec

open Set DiskSpec CoverdefsSpec RatdefsSpec HistorySpec

abbrev IsExceptionalHistoryLabel_type := ∀ {d N : ℕ} {f : Rat d} {U : ℕ → Set S},
    BackwardHistory f U N → ℝ → Fin N → HistoryCriticalPoint f → Prop

/-- The label witnesses exceptionality at the step from `i.succ` to `i.castSucc`. -/
def IsExceptionalHistoryLabel {d N : ℕ} {f : Rat d} {U : ℕ → Set S}
    (h : BackwardHistory f U N) (D₁ : ℝ) (i : Fin N) (c : HistoryCriticalPoint f) : Prop :=
  c.val ∈ U i.succ.val ∧
    hyperbolicDistance (U i.succ.val) (h.mark i.succ) c.val ≤ ENNReal.ofReal D₁

abbrev IsEarlyExceptionalHistoryStep_type := ∀ {d N : ℕ} {f : Rat d} {U : ℕ → Set S},
    BackwardHistory f U N → ℝ → HistoryCutoffs f → Fin N → Prop

def IsEarlyExceptionalHistoryStep {d N : ℕ} {f : Rat d} {U : ℕ → Set S}
    (h : BackwardHistory f U N) (D₁ : ℝ) (m : HistoryCutoffs f) (i : Fin N) : Prop :=
  ∃ c : HistoryCriticalPoint f,
    IsExceptionalHistoryLabel h D₁ i c ∧ (i.succ.val : ℕ∞) < m c

def historyExceptionalLoss_type : Prop :=
  ∀ D₁ : ℝ, 0 ≤ D₁ →
    ∃ ε₁ ∈ Ioo (0 : ℝ) 1,
      ∀ {d : ℕ} (f : Rat d) (𝒰 : Set (Set S)), IsUniformlyThick 𝒰 →
        ∀ η ε : ℝ, 0 < η → 0 < ε →
          ∀ {N : ℕ} {U : ℕ → Set S} (h : BackwardHistory f U N),
            range U ⊆ 𝒰 → ∀ m s, HasHistoryClearance h η ε m s →
              ∀ (i : Fin N) (c : HistoryCriticalPoint f),
                IsExceptionalHistoryLabel h D₁ i c →
                  historyWidth h i.succ / historyWidth h i.castSucc ≤ 1 - ε₁

def historyEarlyExceptionalWidth_type : Prop :=
  ∀ {d : ℕ} (f : Rat d) (𝒰 : Set (Set S)), IsUniformlyThick 𝒰 →
    ∀ η ε D₁ : ℝ, 0 < η → 0 < ε → 0 ≤ D₁ →
      ∃ c₁ : ℝ, 0 < c₁ ∧
        ∀ {N : ℕ} {U : ℕ → Set S} (h : BackwardHistory f U N),
          range U ⊆ 𝒰 → ∀ m s, HasHistoryClearance h η ε m s →
            ∀ i : Fin N, IsEarlyExceptionalHistoryStep h D₁ m i →
              c₁ * historyRadius h 0 ≤ historyWidth h i.succ

def historyEarlyExceptionalCount_type : Prop :=
  ∀ {d : ℕ} (f : Rat d) (𝒰 : Set (Set S)), IsUniformlyThick 𝒰 →
    ∀ η ε D₁ : ℝ, 0 < η → 0 < ε → 0 ≤ D₁ →
      ∃ K : ℕ, ∀ {N : ℕ} {U : ℕ → Set S} (h : BackwardHistory f U N),
        range U ⊆ 𝒰 → ∀ m s, HasHistoryClearance h η ε m s →
          Nat.card {i : Fin N // IsEarlyExceptionalHistoryStep h D₁ m i} ≤ K

end YeChenII.HiGrowthEarlySpec
