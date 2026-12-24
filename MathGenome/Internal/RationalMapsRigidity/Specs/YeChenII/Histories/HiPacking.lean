import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.History

noncomputable section

namespace YeChenII.HiPackingSpec

open Set DiskSpec CoverdefsSpec RatdefsSpec HistorySpec

/-- A fixed number of cells suffices at every scale. In each cell the widths
at increasing backward times have a uniform lower ratio. -/
def historyPacking_type : Prop :=
  ∀ {d : ℕ} (f : Rat d) (𝒰 : Set (Set S)), IsUniformlyThick 𝒰 →
    ∀ η ε C a b : ℝ, 0 < η → 0 < ε → 0 < C → 0 < a → 0 < b →
    ∃ (K : ℕ) (θ q : ℝ), 0 < θ ∧ 0 < q ∧
      ∀ {N : ℕ} {U : ℕ → Set S} (h : BackwardHistory f U N),
        range U ⊆ 𝒰 →
        ∀ m u, HasHistoryClearance h η ε m u →
          (∀ i j, i ≤ j →
            sphereSphericalDeriv (ratIterate f (j.val - i.val)) (h.mark j) =
              (historyWidth h j / historyWidth h i) *
                (historyRadius h i / historyRadius h j)) ∧
          ∀ (y : S) (s : ℝ), 0 < s →
            ∀ I : Finset (Fin (N + 1)),
              (∀ i ∈ I, sphericalDist y (h.mark i) ≤ C * s ∧
                a * s ≤ historyRadius h i ∧ historyRadius h i ≤ b * s) →
              ∃ cell : ↥I → Fin K, ∀ i j, cell i = cell j →
                sphericalDist (h.mark i.val) (h.mark j.val) ≤ θ * s ∧
                (i.val < j.val → q ≤ historyWidth h j.val / historyWidth h i.val)

end YeChenII.HiPackingSpec
