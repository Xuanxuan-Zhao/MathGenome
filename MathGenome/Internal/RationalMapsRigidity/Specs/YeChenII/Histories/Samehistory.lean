import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.IndTwo
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiLevelSequence

open Filter

namespace YeChenII.SamehistorySpec

open DiskSpec (S A UnitPhase)
open D12Complex (SphereCoordinate sphereCoordinate)
open RatdefsSpec (Rat ratIterate)
open DynSpec (juliaSet)
open CoverdefsSpec (IsUniformlyThick coveringRadius)
open HiTwoDefsSpec
open HistorySpec (historyLevel IsHistorySystem)
open LimitSpec (FreeUltrafilter freeFilter)

/-- A landing in the separated disk determines the system at all times of
the history. The source radius is comparable to the maximum at its level,
and units given by the maximum work in either system. -/
def samehistory_type : Prop :=
  ∀ {d : ℕ} (f : Rat d) (xStar : S) (H : Fin 2 → Set S) (σ : ℝ),
    IsTwoLevelSystem f xStar H → IsTwoLevelSeparation f H σ →
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧
      ∀ (z : S) (j : ℕ) (i : Fin 2), IsLevelSeparated f H (2 * σ) i j z →
      ∀ (k : SphereCoordinate) (u : UnitPhase), z ∈ (sphereCoordinate k).source →
      ∀ (M : ℕ) (x : S),
        ratIterate f M x ∈ A k u z (maxLevelRadius f H j z) '' Metric.closedBall 0 (4 * a) →
        let U := historyLevel f (H i) j
        (∀ l ≤ M, ratIterate f (M - l) x ∈ U l) ∧
        (∀ l ≤ M, x ∈ juliaSet f → ratIterate f (M - l) x ∈ juliaSet f) ∧
        C * maxLevelRadius f H (j + M) x ≤ coveringRadius (U M) x ∧
        (∀ (l : ℕ) (c : S), coveringRadius (U l) c ≤ maxLevelRadius f H (j + l) c)

/-- The two systems share thickness and a uniform Julia radius tail. The
shifted histories are nested pullbacks and their Julia radii shrink uniformly
when the base goes to infinity, including when the selected system varies. -/
def samehistory_uniform_type : Prop :=
  ∀ {d : ℕ} (f : Rat d) (xStar : S) (H : Fin 2 → Set S), IsTwoLevelSystem f xStar H →
    IsUniformlyThick (Set.range fun p : Fin 2 × ℕ => twoLevelDomain f H p.1 p.2) ∧
    (∀ (i : Fin 2) (j : ℕ), IsHistorySystem f (historyLevel f (H i) j)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ (i : Fin 2) (j : ℕ), N ≤ j →
      ∀ z ∈ juliaSet f, |twoLevelRadius f H i j z| < ε) ∧
    (∀ (u : FreeUltrafilter) (j : ℕ → ℕ), Tendsto j (freeFilter u) atTop →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in freeFilter u, ∀ (i : Fin 2) (l : ℕ),
        ∀ z ∈ juliaSet f, |coveringRadius (historyLevel f (H i) (j n) l) z| < ε)

end YeChenII.SamehistorySpec
