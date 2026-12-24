import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.History

noncomputable section

namespace YeChenII.HiRatiosSpec

open Set DiskSpec CoverdefsSpec RatdefsSpec HistorySpec DegreeDefsSpec

/-- Uniform critical clearance in the natural radius at each positive time. -/
def historyCriticalClearance_type : Prop :=
  ∀ {d : ℕ} (f : Rat d) (𝒰 : Set (Set S)), IsUniformlyThick 𝒰 →
    ∀ (η ε : ℝ), 0 < η → 0 < ε →
    ∃ a : ℝ, 0 < a ∧
      ∀ {N : ℕ} {U : ℕ → Set S} (h : BackwardHistory f U N),
        Set.range U ⊆ 𝒰 →
        ∀ (m : HistoryCutoffs f) (s : HistoryUnits f), HasHistoryClearance h η ε m s →
          ∀ (i : Fin (N + 1)), 1 ≤ i.val →
            a * historyRadius h i ≤ sphericalDistToSet (h.mark i) (criticalSet univ f.val)

/-- Upper control of the derivative throughout any fixed multiple of a scale
at which the center stays uniformly separated from the critical points. -/
def ratDerivativeBoundAtScale_type : Prop :=
  ∀ {d : ℕ} (f : Rat d), 2 ≤ d → ∀ a L : ℝ, 0 < a → 0 ≤ L →
    ∃ C : ℝ, 0 < C ∧ ∀ (x y : S) (r : ℝ), 0 < r →
      a * r ≤ sphericalDistToSet x (criticalSet univ f.val) →
      sphericalDist x y ≤ L * r →
      sphereSphericalDeriv f.val y ≤ C * sphereSphericalDeriv f.val x

/-- The single-arrow estimate also applies without a history, under critical
clearance at the source and the exact preimage relation between the levels. -/
def historyStepRadiusRatio_type : Prop :=
  ∀ {d : ℕ} (f : Rat d), 2 ≤ d → ∀ (𝒰 : Set (Set S)), IsUniformlyThick 𝒰 →
    ∀ a : ℝ, 0 < a → ∃ β : ℝ, β ∈ Ioo 0 1 ∧
      ∀ {U V : Set S}, U ∈ 𝒰 → V ∈ 𝒰 → U = f.val ⁻¹' V →
        ∀ x ∈ U, a * coveringRadius U x ≤ sphericalDistToSet x (criticalSet univ f.val) →
          let q := coveringRadius U x * sphereSphericalDeriv f.val x /
            coveringRadius V (f.val x)
          β ≤ q ∧ q ≤ 1

def historyWidthRatios_type : Prop :=
  ∀ {d : ℕ} (f : Rat d) (𝒰 : Set (Set S)), IsUniformlyThick 𝒰 →
    ∀ (η ε : ℝ), 0 < η → 0 < ε →
    ∃ β : ℝ, β ∈ Ioo 0 1 ∧
      ∀ {N : ℕ} {U : ℕ → Set S} (h : BackwardHistory f U N),
        Set.range U ⊆ 𝒰 →
        ∀ (m : HistoryCutoffs f) (s : HistoryUnits f), HasHistoryClearance h η ε m s →
          (∀ i, 0 < historyWidth h i) ∧
          ∀ i : Fin N, β ≤ historyWidth h i.succ / historyWidth h i.castSucc ∧
            historyWidth h i.succ / historyWidth h i.castSucc ≤ 1

end YeChenII.HiRatiosSpec
