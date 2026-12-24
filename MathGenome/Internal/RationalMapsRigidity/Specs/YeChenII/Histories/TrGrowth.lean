import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiLevelSequence

noncomputable section

namespace YeChenII.TrGrowthSpec

open DiskSpec CoverdefsSpec HistorySpec HiLevelSequenceSpec LimitSpec RatdefsSpec

/-- Growth at the final width of a cleared history. The constants are uniform
in the history index, the cutoffs, the units and the point being tested. -/
def trGrowth_type : Prop :=
  ∀ {d : ℕ} (f : Rat d), 2 ≤ d →
    ∀ {u : FreeUltrafilter} (data : LevelHistorySequence f u) (η ε D : ℝ),
      0 < η → 0 < ε → 0 ≤ D →
      ∃ C : ℝ, 0 < C ∧
        ∀ (n : ℕ) (m : HistoryCutoffs f) (s : HistoryUnits f),
          let h := data.history n
          (∀ (i : Fin (h.length + 1)), 1 ≤ i.val → ∀ c : HistoryCriticalPoint f,
            ((i.val : ℕ∞) < m c →
              η * h.radius 0 ≤ sphericalDist (ratIterate f i.val c.val) (h.mark 0)) ∧
            (m c ≤ (i.val : ℕ∞) →
              ε * (s c).val ≤ sphericalDist (h.mark i) c.val ∧
                coveringRadius (h.level i.val) c.val ≤ (s c).val)) →
          ∀ z : S,
            hyperbolicDistance (h.level h.length) h.source z ≤ ENNReal.ofReal D →
            sphereSphericalDeriv (ratIterate f h.length) z ≤
              C * sphereSphericalDeriv (ratIterate f h.length) h.source ∧
            sphericalDist (ratIterate f h.length z) (h.mark 0) ≤
              C * h.width (Fin.last h.length)

end YeChenII.TrGrowthSpec
