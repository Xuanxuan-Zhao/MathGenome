import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.History
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Limitdefs

open Set Filter
open scoped Topology

namespace YeChenII.RbSeparatedSpec

open DiskSpec RatdefsSpec DynSpec DegreeDefsSpec HistorySpec LeveldefsSpec LimitSpec
open D12Complex (SphereCoordinate sphereCoordinate)

/-- Corollary 13.5. The two maps in the scale charts converge uniformly on a
common disk (hence locally uniformly there). The inverse is the actual branch
specified by the mark at time (D). The index filter covers ordinary limits
and limits along a free ultrafilter. -/
def historySeparatedRepetition_type : Prop :=
  ∀ {d : ℕ} (f : Rat d) (H : Set S), IsLevelComplement f H →
    ∀ (F : Filter ℕ), F ≤ atTop →
    ∀ (N : ℕ → ℕ) (h : ∀ n, BackwardHistory f (levelDomain f H) (N n))
      (s : ℕ → ℝ),
      (∀ n i, (h n).mark i ∈ juliaSet f) →
      (∃ δ > 0, ∀ n (i : Fin (N n + 1)), 0 < i.val →
        δ ≤ sphericalDistToSet ((h n).mark i) (criticalSet univ f.val)) →
      (∃ δ > 0, ∀ n, δ ≤ sphericalDistToSet ((h n).mark 0) H) →
      Tendsto s F (𝓝 0) →
      ScaleIsBigO F (fun n => historyWidth (h n) (Fin.last (N n))) s →
      ∃ b R : ℝ, 0 < b ∧ 0 < R ∧
        ∃ (D : ∀ n, Fin (N n + 1)) (I : ℕ → S → S),
          (∀ᶠ n in F, 0 < (D n).val ∧ (D n).val < N n ∧
            b * s n ≤ historyWidth (h n) (D n) ∧
            IsHistoryInverseBranch (h n) (D n) 0 (R * s n) (I n)) ∧
          ∀ ε > 0, ∀ᶠ n in F, ∀ (c : SphereCoordinate) (u : UnitPhase),
            (h n).mark 0 ∈ (sphereCoordinate c).source →
            let B := Metric.ball (0 : ℂ) R
            let C := A c u ((h n).mark 0) (s n)
            let P := ratIterate f (D n).val
            MapsTo (I n ∘ C) B (C '' univ) ∧ MapsTo (P ∘ C) B (C '' univ) ∧
            ∀ Z ∈ B,
              ‖chartInverse univ C (I n (C Z)) - Z‖ +
                ‖chartInverse univ C (P (C Z)) - Z‖ < ε

end YeChenII.RbSeparatedSpec
