import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiLifts

noncomputable section

namespace YeChenII.RbLocalSpec

open Set Function DiskSpec CoverdefsSpec RatdefsSpec HistorySpec DegreeDefsSpec
open HiLiftsSpec (HasDiskBounds)

/-- Uniform local estimates for cleared histories (§13.1).
The inverse family is indexed by source and target time, so the actual
inverse from time zero is the member with target index zero. -/
def historyLocalEstimates_type : Prop :=
  ∀ {d : ℕ} (f : Rat d) (𝒰 : Set (Set S)), IsUniformlyThick 𝒰 →
    ∀ η ε : ℝ, 0 < η → 0 < ε →
    ∃ β κ a c C M L : ℝ, β ∈ Ioo 0 1 ∧ κ ∈ Ioo 0 1 ∧
      0 < a ∧ 0 < c ∧ 0 < C ∧ 1 ≤ M ∧ 0 < L ∧
      ∀ {N : ℕ} {U : ℕ → Set S} (h : BackwardHistory f U N),
        range U ⊆ 𝒰 →
        ∀ m s, HasHistoryClearance h η ε m s →
          (∀ i, 0 < historyWidth h i) ∧
          (∀ i : Fin (N + 1), 1 ≤ i.val →
            a * historyRadius h i ≤ sphericalDistToSet (h.mark i) (criticalSet univ f.val)) ∧
          (∀ i : Fin N, β ≤ historyWidth h i.succ / historyWidth h i.castSucc ∧
            historyWidth h i.succ / historyWidth h i.castSucc ≤ 1) ∧
          ∃ I : Fin (N + 1) → Fin (N + 1) → S → S,
            (∀ i j, j ≤ i →
              let T := ratIterate f (i.val - j.val)
              let ρ := historyRadius h i
              let b := ρ * sphereSphericalDeriv T (h.mark i)
              let D := sphericalDisk (h.mark i) (κ * ρ)
              0 < ρ ∧ 0 < b ∧ D ⊆ U i.val ∧
              SphereUnivalentOn D T ∧ MapsTo T D (U j.val) ∧
              HasDiskBounds T (h.mark i) (h.mark j) ρ b κ c C M ∧
              IsHistoryInverseBranch h i j (κ * b) (I i j) ∧
              HasDiskBounds (I i j) (h.mark j) (h.mark i) b ρ κ c C M) ∧
            (∀ (i : Fin (N + 1)) (j : ℕ) (_hj : j ≤ i.val),
              EqOn (ratIterate f j ∘ I i 0)
                (I ⟨i.val - j, (Nat.sub_le _ _).trans_lt i.isLt⟩ 0)
                (sphericalDisk (h.mark 0) (κ * historyWidth h i))) ∧
            (∀ i, sphereSphericalDeriv (I i 0) (h.mark 0) = historyInverseScale h i) ∧
            (∀ i, historyRadius h i ≤ L * (historyDistance h i + historyWidth h i))

end YeChenII.RbLocalSpec
