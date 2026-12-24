import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.History
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Branching.AnalyticBoundary
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Branching.LossOne
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Ram
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Geometry.EnPullthick

open Set
noncomputable section

namespace YeChenII.HiPullLossSpec

open DiskSpec (S sphericalDisk sphereSphericalDeriv)
open RatdefsSpec (Rat ratIterate)
open HistorySpec (IsHistorySystem)
open CoverdefsSpec (IsUniformlyThick coveringRadius)
open BranchdefsSpec (IsAnalyticBorderedDomain IsProperAnalyticBoundaryMap)
open DegreeDefsSpec (criticalSet)
open GreenSpec (sphereGreen)

/-- The marked component of the full pullback of the terminal ball. -/
def historyBallPullback {d : ℕ} (f : Rat d) (p : S) (r : ℝ) (i : ℕ) (x : S) : Set S :=
  connectedComponentIn (ratIterate f i ⁻¹' sphericalDisk p r) x

abbrev historyBallPullback_type :=
  {d : ℕ} → Rat d → S → ℝ → ℕ → S → Set S

/-- Regular boundary radii exist in every open interval of admissible radii.
The chosen radius keeps the terminal mark inside the ball. -/
def historyBallRegularRadius_type : Prop :=
  ∀ {d N : ℕ} (f : Rat d) (U : ℕ → Set S) (p x : S) (a b : ℝ),
    a < b →
    (∀ r ∈ Ioo a b, 0 < r ∧ r < Real.pi / 2 ∧
      sphericalDisk p r ⊆ U 0 ∧ x ∈ sphericalDisk p r) →
    ∃ r ∈ Ioo a b, 0 < r ∧ r < Real.pi / 2 ∧
      sphericalDisk p r ⊆ U 0 ∧ x ∈ sphericalDisk p r ∧
      ∀ i ≤ N, Disjoint (frontier (sphericalDisk p r))
        (ratIterate f i '' criticalSet univ (ratIterate f i))

/-- The marked pullbacks have analytic boundary, and consecutive arrows are
proper holomorphic maps with the actual rational map unramified on the boundary. -/
def historyBallAnalyticArrows_type : Prop :=
  ∀ {d N : ℕ} (f : Rat d) (p : S) (r : ℝ) (y : Fin (N + 1) → S),
    0 < r → r < Real.pi / 2 → y 0 ∈ sphericalDisk p r →
    (∀ i : Fin N, f.val (y i.succ) = y i.castSucc) →
    (∀ i ≤ N, Disjoint (frontier (sphericalDisk p r))
      (ratIterate f i '' criticalSet univ (ratIterate f i))) →
    let D := fun i : Fin (N + 1) => historyBallPullback f p r i.val (y i)
    D 0 = sphericalDisk p r ∧
    (∀ i, y i ∈ D i ∧ IsAnalyticBorderedDomain (D i)) ∧
    ∀ i : Fin N,
      IsProperAnalyticBoundaryMap (D i.succ) (D i.castSucc) f.val ∧
        Disjoint (frontier (D i.succ)) (criticalSet univ f.val)

/-- Uniform in radius, center, pullback time and mark for the given map and
level system. Intersections with levels are taken componentwise. -/
def historyBallPullbacksThick_type : Prop :=
  ∀ {d : ℕ} (f : Rat d) (U : ℕ → Set S), 2 ≤ d → IsHistorySystem f U →
    let 𝒟 := {D | ∃ (p : S) (r : ℝ) (i : ℕ) (x : S),
      0 < r ∧ r < Real.pi / 2 ∧ sphericalDisk p r ⊆ U 0 ∧
      ratIterate f i x ∈ sphericalDisk p r ∧ D = historyBallPullback f p r i x}
    IsUniformlyThick (𝒟 ∪ {Y | ∃ D ∈ 𝒟, ∃ j : ℕ, ∃ z ∈ D ∩ U j,
      Y = connectedComponentIn (D ∩ U j) z})

/-- Width loss for compatible marked domains with proper analytic arrows.
In particular this applies to the marked pullbacks with regular boundary. -/
def historyPullbackWidthLoss_type : Prop :=
  ∀ {d N : ℕ} (f : Rat d) (D : Fin (N + 1) → Set S) (y : Fin (N + 1) → S),
    2 ≤ d → (∀ j, y j ∈ D j) →
    (∀ j : Fin N, f.val (y j.succ) = y j.castSucc) →
    (∀ j : Fin N, IsProperAnalyticBoundaryMap (D j.succ) (D j.castSucc) f.val) →
    ∀ i : Fin N,
      (∀ j : Fin N, j ≤ i → y j.succ ∉ criticalSet univ f.val) →
      let w := fun j : Fin (N + 1) =>
        coveringRadius (D j) (y j) * sphereSphericalDeriv (ratIterate f j.val) (y j)
      0 < w i.castSucc ∧ 0 < w i.succ ∧
        0 ≤ Real.log (w i.castSucc / w i.succ) ∧
        Real.log (w i.castSucc / w i.succ) ≤
          ((d : ℝ) - 1)^2 *
            ∑ᶠ c : criticalSet (D i.succ) f.val, sphereGreen (D i.succ) (y i.succ) c ^ 2

end YeChenII.HiPullLossSpec
