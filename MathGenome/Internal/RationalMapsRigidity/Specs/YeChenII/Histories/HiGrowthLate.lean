import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiGrowthEarly

noncomputable section

namespace YeChenII.HiGrowthLateSpec

open Set DiskSpec CoverdefsSpec RatdefsSpec HistorySpec HiGrowthEarlySpec

abbrev IsLateExceptionalHistoryStep_type := ∀ {d N : ℕ} {f : Rat d} {U : ℕ → Set S},
    BackwardHistory f U N → ℝ → HistoryCutoffs f → Fin N → Prop

/-- A positive time is late exceptional if some exceptional label has reached its cutoff. -/
def IsLateExceptionalHistoryStep {d N : ℕ} {f : Rat d} {U : ℕ → Set S}
    (h : BackwardHistory f U N) (D₁ : ℝ) (m : HistoryCutoffs f) (i : Fin N) : Prop :=
  ∃ c : HistoryCriticalPoint f,
    IsExceptionalHistoryLabel h D₁ i c ∧ m c ≤ (i.succ.val : ℕ∞)

/-- At a late exceptional label the radius is comparable to the label's unit,
and the mark lies within a bounded multiple of that unit from the label. -/
def historyLateExceptionalScale_type : Prop :=
  ∀ {d : ℕ} (f : Rat d) (𝒰 : Set (Set S)), IsUniformlyThick 𝒰 →
    ∀ η ε D₁ : ℝ, 0 < η → 0 < ε → 0 ≤ D₁ →
      ∃ a b C : ℝ, 0 < a ∧ 0 < b ∧ 0 < C ∧
        ∀ {N : ℕ} {U : ℕ → Set S} (h : BackwardHistory f U N),
          range U ⊆ 𝒰 → ∀ m s, HasHistoryClearance h η ε m s →
            ∀ (i : Fin N) (c : HistoryCriticalPoint f), IsExceptionalHistoryLabel h D₁ i c →
              m c ≤ (i.succ.val : ℕ∞) →
                a * (s c).val ≤ historyRadius h i.succ ∧
                historyRadius h i.succ ≤ b * (s c).val ∧
                sphericalDist c.val (h.mark i.succ) ≤ C * (s c).val

/-- The number of late exceptional times is uniformly bounded over histories,
cutoffs and units with the same map, geometry and clearance constants. -/
def historyLateExceptionalCount_type : Prop :=
  ∀ {d : ℕ} (f : Rat d) (𝒰 : Set (Set S)), IsUniformlyThick 𝒰 →
    ∀ η ε D₁ : ℝ, 0 < η → 0 < ε → 0 ≤ D₁ →
      ∃ K : ℕ, ∀ {N : ℕ} {U : ℕ → Set S} (h : BackwardHistory f U N),
        range U ⊆ 𝒰 → ∀ m s, HasHistoryClearance h η ε m s →
          Nat.card {i : Fin N // IsLateExceptionalHistoryStep h D₁ m i} ≤ K

end YeChenII.HiGrowthLateSpec
