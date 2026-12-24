import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Branching.IsolationDefs
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Geometry.CoverFill
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Uniform

open Set Filter Function
open scoped Topology

namespace YeChenII.PeriodCoverSpec

open DiskSpec (S A UnitPhase unitDisk disk sphericalDiam)
open D12Complex (SphereCoordinate sphereCoordinate)
open RatdefsSpec (Rat ratIterate)
open IsolationSpec (FixedMinimizedReturn JointMinimizedReturn PrefixDiametersShrink physicalPrefix)
open LimitSpec (FreeUltrafilter freeFilter ordinaryFilter jointFilter)
open CoverdefsSpec (IsPointedDiskCover)
open LoopSeparationSpec (OmitsThree)

noncomputable section

/-- The fixed terminal parameter disk and the two sets supplying omitted points.
The terminal disk is bounded and homeomorphic to the open unit disk, as is the
analytic Jordan disk of the construction. -/
def ObstacleData (l : Filter ℕ) (f : S → S) (h : ℕ → ℕ) (P : ℕ → ℂ → S)
    (y : ℕ → S) (Δ D B : Set ℂ) (Q : Set S) : Prop :=
  IsOpen D ∧ Nonempty (D ≃ₜ ↥unitDisk) ∧
  (∃ R > (0 : ℝ), D ⊆ Metric.closedBall 0 R) ∧
  B.Nonempty ∧ B ⊆ Δ ∧
  Q.Finite ∧ OmitsThree Qᶜ ∧ MapsTo f Q Q ∧ (∀ q ∈ Q, ∃ k : ℕ, 0 < k ∧ (f^[k]) q = q) ∧
  ∀ᶠ n in l, (f^[h n]) (y n) ∈ P n '' D ∧ Disjoint (P n '' D) Q ∧
    ∀ j < h n, ∀ i ≤ h n,
      Disjoint ((f^[i]) '' (physicalPrefix f (P n) j '' B)) (P n '' D)

/-- The normalized universal cover of the component through the initial point. -/
def PointedPeriodCover (f : S → S) (h : ℕ) (V : Set S) (y : S) (p : ℂ → S) : Prop :=
  IsPointedDiskCover ((f^[h]) ⁻¹' V) y p

/-- Shrinkage is uniform in the number of intermediate iterates, at each fixed
radius. The filled compact image stays in the pullback component. -/
def CoverConclusion (l : Filter ℕ) (f : S → S) (h : ℕ → ℕ) (V : ℕ → Set S)
    (y : ℕ → S) (p : ℕ → ℂ → S) : Prop :=
  (∀ r : ℝ, r < 1 → ∀ ε > (0 : ℝ), ∀ᶠ n in l, ∀ i ≤ h n,
    sphericalDiam ((f^[i]) '' (p n '' Metric.closedBall 0 r)) < ε) ∧
  (∀ r : ℝ, 0 ≤ r → r < 1 → ∀ᶠ n in l,
    FillSpec.fill (p n '' Metric.closedBall 0 r) ⊆
      connectedComponentIn ((f^[h n]) ⁻¹' V n) (y n)) ∧
  ∀ r : ℝ, r < 1 → ∀ᶠ n in l, InjOn (p n) (disk 0 r)

/-- Fixed-map form, applicable both to an ordinary limit and to an inner limit.
Only the consequences of minimization and normalization used at this stage
are needed. -/
def periodCoverInner_type : Prop :=
  ∀ {d : ℕ} (f : Rat d) (l : Filter ℕ), 2 ≤ d → l ≤ atTop →
    ∀ (h : ℕ → ℕ) (c : ℕ → SphereCoordinate) (u : ℕ → UnitPhase)
      (y : ℕ → S) (s : ℕ → ℝ) (δ : ℝ) (D B : Set ℂ) (Q : Set S),
      let P := fun n => A (c n) (u n) (y n) (s n)
      let V := fun n => P n '' D
      0 < δ →
      (∀ᶠ n in l, y n ∈ (sphereCoordinate (c n)).source ∧ 0 < s n) →
      Tendsto s l (𝓝 0) →
      PrefixDiametersShrink l (fun _ => f.val) h P (disk 0 δ) →
      ObstacleData l f.val h P y (disk 0 δ) D B Q →
      (∀ᶠ n in l, ∃ p, PointedPeriodCover f.val (h n) (V n) (y n) p) ∧
      ∀ p : ℕ → ℂ → S,
        (∀ᶠ n in l, PointedPeriodCover f.val (h n) (V n) (y n) (p n)) →
        CoverConclusion l f.val h V y p

def periodCoverFixed_type : Prop :=
  ∀ {d : ℕ} (f : Rat d) (h : ℕ → ℕ) (c : ℕ → SphereCoordinate)
    (u : ℕ → UnitPhase) (y : ℕ → S) (s : ℕ → ℝ) (R δ : ℝ)
    (D B : Set ℂ) (Q : Set S),
    let P := fun n => A (c n) (u n) (y n) (s n)
    let V := fun n => P n '' D
    FixedMinimizedReturn f h c u y s R δ →
    ObstacleData ordinaryFilter f.val h P y (disk 0 δ) D B Q →
    (∀ᶠ n in ordinaryFilter, ∃ p, PointedPeriodCover f.val (h n) (V n) (y n) p) ∧
    ∀ p : ℕ → ℂ → S,
      (∀ᶠ n in ordinaryFilter, PointedPeriodCover f.val (h n) (V n) (y n) (p n)) →
      CoverConclusion ordinaryFilter f.val h V y p

def periodCoverJoint_type : Prop :=
  ∀ (d : ℕ → ℕ) (f : ∀ a, Rat (d a)) (outer inner : FreeUltrafilter)
    (h : ℕ × ℕ → ℕ) (c : ℕ × ℕ → SphereCoordinate) (u : ℕ × ℕ → UnitPhase)
    (y : ℕ × ℕ → S) (s : ℕ × ℕ → ℝ) (R δ : ℝ)
    (D B : ℕ → Set ℂ) (Q : ℕ → Set S),
    let L := freeFilter outer
    let N := freeFilter inner
    let P := fun a : ℕ × ℕ => A (c a) (u a) (y a) (s a)
    let V := fun a : ℕ × ℕ => P a '' D a.1
    JointMinimizedReturn d f outer inner h c u y s R δ →
    (∀ᶠ a in L, ObstacleData N (f a).val (fun n => h (a, n)) (fun n => P (a, n))
      (fun n => y (a, n)) (disk 0 δ) (D a) (B a) (Q a)) →
    (∀ᶠ a in jointFilter L N, ∃ p, PointedPeriodCover (f a.1).val (h a) (V a) (y a) p) ∧
    ∀ p : ℕ × ℕ → ℂ → S,
      (∀ᶠ a in jointFilter L N, PointedPeriodCover (f a.1).val (h a) (V a) (y a) (p a)) →
      (∀ᶠ a in L, CoverConclusion N (f a).val (fun n => h (a, n)) (fun n => V (a, n))
        (fun n => y (a, n)) (fun n => p (a, n))) ∧
      ∀ r : ℝ, r < 1 → ∀ᶠ a in jointFilter L N, InjOn (p a) (disk 0 r)

end
end YeChenII.PeriodCoverSpec
