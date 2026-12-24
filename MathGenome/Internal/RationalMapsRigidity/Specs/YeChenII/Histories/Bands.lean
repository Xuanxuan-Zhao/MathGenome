import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiBandDefs

noncomputable section

namespace YeChenII.BandsSpec

open Set Filter DiskSpec RatdefsSpec CoverdefsSpec HistorySpec HiBandSpec

/-- In the small-Green regime, complete bands have arbitrarily many marked
times at a common location and comparable radius. The band parameter and the
bounds on the radii are uniform over the cleared histories. -/
def historyBandMultiplicity_type : Prop :=
  ∀ {d : ℕ} (f : Rat d) (𝒰 : Set (Set S)), 2 ≤ d → IsUniformlyThick 𝒰 →
    ∀ η ε : ℝ, 0 < η → 0 < ε →
    ∃ ξ₀ > (0 : ℝ), ∀ ξ ∈ Ioc (0 : ℝ) ξ₀,
      ∃ A K R : ℝ, 2 < A ∧ 1 ≤ K ∧ 0 < R ∧
        ∀ (F : Filter ℕ) (bands : ℕ → HistoryBandData f),
          (∀ n, range (bands n).levels ⊆ 𝒰) →
          IsSmallGreenBandSequence F η ε A bands →
          ∀ M : ℕ, ∀ᶠ n in F, let b := bands n
            ∃ (y : S) (r : ℝ) (J : Finset (Fin (b.N + 1))),
              0 < r ∧ r ≤ R ∧ M ≤ J.card ∧
              ∀ j ∈ J, b.a < j ∧ j ≤ b.l ∧
                sphericalDist (b.history.mark j) y ≤ 2 * ξ * r ∧
                r / K ≤ historyRadius b.history j ∧ historyRadius b.history j ≤ K * r

end YeChenII.BandsSpec
