import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiLevelSequence

noncomputable section

namespace YeChenII.HiGrowthBlockSpec

open DiskSpec CoverdefsSpec DegreeDefsSpec HiLevelSequenceSpec LimitSpec RatdefsSpec

/-- Every positive step of the block is farther than the threshold from each
critical point in its source level. -/
def IsNonexceptionalBlock {d : ℕ} {f : Rat d} (h : LevelHistory f)
    (k j : Fin (h.length + 1)) (threshold : ℝ) : Prop :=
  ∀ i : Fin (h.length + 1), k < i → i ≤ j →
    ∀ c ∈ criticalSet (h.level i.val) f.val,
      ENNReal.ofReal threshold < hyperbolicDistance (h.level i.val) (h.mark i) c

def hiGrowthBlock_type : Prop :=
  ∀ {d : ℕ} {f : Rat d} {u : FreeUltrafilter} (data : LevelHistorySequence f u)
    (D D₁ : ℝ), 0 ≤ D → D + 3 < D₁ →
    ∃ κ A C : ℝ, 0 < κ ∧ 0 < A ∧ 1 ≤ C ∧
      ∀ (n : ℕ) (k j : Fin ((data.history n).length + 1)), k ≤ j →
        let h := data.history n
        let F := ratIterate f (j.val - k.val)
        IsNonexceptionalBlock h k j D₁ →
        (∀ p : S, hyperbolicDistance (h.level j.val) (h.mark j) p ≤ ENNReal.ofReal (D + 1) →
          let B := sphericalDisk p (κ * h.radius j)
          B ⊆ h.level j.val ∧ SphereUnivalentOn B F ∧
            Set.MapsTo F B (h.level k.val) ∧
            ∀ z ∈ B, sphericalDist (F z) (h.mark k) ≤ A * h.radius k) ∧
        ∀ p : S, hyperbolicDistance (h.level j.val) (h.mark j) p ≤ ENNReal.ofReal D →
          0 < sphereSphericalDeriv F (h.mark j) ∧
            0 < sphereSphericalDeriv F p ∧
            sphereSphericalDeriv F p ≤ C * sphereSphericalDeriv F (h.mark j) ∧
            sphereSphericalDeriv F (h.mark j) ≤ C * sphereSphericalDeriv F p

end YeChenII.HiGrowthBlockSpec
