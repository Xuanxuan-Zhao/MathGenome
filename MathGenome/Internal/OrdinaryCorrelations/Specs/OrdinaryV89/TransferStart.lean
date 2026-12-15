import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.TransferData
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Sched

open Filter LocalUniformity
open scoped Topology

namespace OrdinaryV89.TransferStartSpec

/-- The two terminal bands and the stages `1, …, m` are indexed by
`0, 1, 2, …, m + 1`. The mass estimates hold uniformly over the interior stages. -/
abbrev bandAsymptoticsStatement : Prop := SchedSpec.bandAsymptoticsStatement

/-- The uniform divisor-count error, for both moments and every subproduct,
on fixed multiplicative ranges at scale `X (log X)^{O(1)}`. -/
abbrev scheduledMomentsStatement : Prop := SchedSpec.scheduledMomentsStatement

/-- The initial atom-hull test retains at least half its bias after insertion of
all the bands. The terminal exponents use the adopted prime width and are
fixed before the moving scales and remainder. -/
def initialWeightedTestStatement.{u,v} : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {k dim : ℕ} {M : FilteredNilmanifold N k}
    (basis : AdaptedIntegralBasis M dim) (F : M.Quotient → ℂ),
    AtomSpec.IsFixedObservable basis F →
    ∀ (η₀ bg C C₁ : ℝ), 0 < η₀ → 2 ≤ bg → 2 ≤ C → 2 ≤ C₁ →
    ∃ (T : TerminalParameters) (η₁ : ℝ),
      TransferDataSpec.IsAdmissible T ∧ T.bGraph = bg ∧ T.C = C ∧ T.C₁ = C₁ ∧
      bg + 2 ≤ T.b₁ ∧ SchedSpec.fixedExponents T.b₁ T.B₁ T.b₂ T.B T.aStar ∧
      0 < η₁ ∧
      ∀ (X H : ℕ → ℝ) (r : ℕ → ArithmeticSequence),
        TransferDataSpec.TransferAdmissible X H →
        (∀ᶠ j in atTop, OneBounded (r j) ∧
          η₀ * X j * H j ≤ AtomSpec.localUniformity F (r j) (X j) (H j)) →
        ∃ (m : ℕ → ℕ) (t : ℕ → ℕ → ℝ) (a₀ : ℕ → DownSpec.Representative),
          SchedSpec.scheduledAlong X H m t ∧
          Tendsto (fun j => StartSpec.stageLength (t j 0) / H j) atTop (𝓝 0) ∧
          ∀ᶠ j in atTop,
            let θ := StartSpec.stageLength (t j 0) / X j
            let P := SchedSpec.band T.b₁ T.B₁ T.b₂ T.B T.aStar (X j) (m j) (t j)
            DownSpec.isUnitTest (AtomSpec.conjugateObservable F) θ (X j) 1 1 1 3 (a₀ j) ∧
            η₁ ≤ ‖DownSpec.pairing θ (fun _ => 1) (fun _ => zeroExtend (r j)) (a₀ j)‖ ∧
            η₁ / 2 ≤ ‖DownSpec.pairing θ
              (fun n => SchedSpec.productWeight P (Finset.range (m j + 2)) n.toNat)
              (fun _ => zeroExtend (r j)) (a₀ j)‖

end OrdinaryV89.TransferStartSpec
