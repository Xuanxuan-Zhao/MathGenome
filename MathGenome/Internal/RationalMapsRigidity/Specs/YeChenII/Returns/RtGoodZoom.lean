import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtOppData

open Filter
open scoped Topology

noncomputable section

namespace YeChenII.RtGoodZoomSpec

open DiskSpec (disk UnitPhase)
open RatdefsSpec (Rat)
open CoefficientSpec (SphereCoefficient CoefficientTendstoLocallyL1 planeSphereBeltramiPull)
open RtOppDataSpec
open RtRectangleDefSpec (trimmedRectangle)
open LimitSpec (chartInverse)

/-- Zooms at good centers with scales negligible compared with a disk margin in
the enlarged choice rectangle where the coordinate budget holds. The local limit
in the changed chart is the original unit phase. -/
def goodCenterZoom_type : Prop :=
  ∀ {d : ℕ} {hd : 2 ≤ d} {f : Rat d} {μ : SphereCoefficient Set.univ}
    {l : Filter ℕ} {ν : UnitPhase} {I : ℕ → OppositeInitialData} {A : ℕ → OppositeChoice}
    {z : ℕ → ℂ} {s m : ℕ → ℝ},
    OppositeInitialSequence hd f μ l ν I →
    (∀ᶠ n in l, IsOppositeChoice f (I n) (A n)) →
    (∀ᶠ n in l, 0 < s n ∧ 0 < m n ∧ disk (z n) (m n) ⊆
        oppositeRectangle (A n) (-(8 * (A n).b + 5 * Real.sqrt (A n).a)) ∧
      (A n).change (z n) ∈ trimmedRectangle 5 5 0 \ (I n).exceptional) →
    Tendsto s l (𝓝 0) → Tendsto (fun n => s n / m n) l (𝓝 0) →
    CoefficientTendstoLocallyL1 l
      (fun n => (fun w : ℂ => z n + (s n : ℂ) * w) ⁻¹' oppositeChartDomain (I n) (A n))
      (fun n => planeSphereBeltramiPull
        (fun w => oppositeChart (I n) (A n) (z n + (s n : ℂ) * w)) μ)
      Set.univ (fun _ => (ν : ℂ))

/-- The inverse image of the central marked point is a good zoom center
with a fixed disk margin. -/
def centralGoodCenter_type : Prop :=
  ∀ {d : ℕ} {hd : 2 ≤ d} {f : Rat d} {μ : SphereCoefficient Set.univ}
    {l : Filter ℕ} {ν : UnitPhase} {I : ℕ → OppositeInitialData} {A : ℕ → OppositeChoice},
    OppositeInitialSequence hd f μ l ν I →
    (∀ᶠ n in l, IsOppositeChoice f (I n) (A n)) →
    ∀ᶠ n in l,
      let z := chartInverse (A n).changeDomain (A n).change (I n).cStar
      (A n).change z = (I n).cStar ∧ disk z (1 / 4) ⊆ oppositeRectangle (A n) 0 ∧
      (A n).change z ∈ trimmedRectangle 5 5 0 \ (I n).exceptional

/-- Both marked heights admit nearby good centers, with the indicated image disk
and a margin of at least seven square roots of the small step. -/
def goodCentersAtHeights_type : Prop :=
  ∀ {d : ℕ} {hd : 2 ≤ d} {f : Rat d} {μ : SphereCoefficient Set.univ}
    {l : Filter ℕ} {ν : UnitPhase} {I : ℕ → OppositeInitialData} {A : ℕ → OppositeChoice},
    OppositeInitialSequence hd f μ l ν I →
    (∀ᶠ n in l, IsOppositeChoice f (I n) (A n)) →
    ∀ᶠ n in l, ∀ upper : Bool,
      let r := Real.sqrt (A n).a
      let c := if upper then (I n).cPlus else (I n).cMinus
      let t := if upper then (A n).zPlus + (12 * r : ℝ) * Complex.I
        else (A n).zMinus - (12 * r : ℝ) * Complex.I
      disk ((A n).change t) (r / 4) ⊆ (A n).change '' disk t (r / 2) ∧
      disk ((A n).change t) (r / 4) ⊆ disk c (14 * r) ∧
      ∃ u ∈ disk t (r / 2),
        (A n).change u ∈ trimmedRectangle 5 5 0 \ (I n).exceptional ∧
        disk u (7 * r) ⊆ oppositeRectangle (A n) 0

/-- A good center with the height construction's margin can be zoomed at the small step scale. -/
def goodCenterStepZoom_type : Prop :=
  ∀ {d : ℕ} {hd : 2 ≤ d} {f : Rat d} {μ : SphereCoefficient Set.univ}
    {l : Filter ℕ} {ν : UnitPhase} {I : ℕ → OppositeInitialData} {A : ℕ → OppositeChoice}
    {z : ℕ → ℂ},
    OppositeInitialSequence hd f μ l ν I →
    (∀ᶠ n in l, IsOppositeChoice f (I n) (A n)) →
    (∀ᶠ n in l, disk (z n) (7 * Real.sqrt (A n).a) ⊆ oppositeRectangle (A n) 0 ∧
      (A n).change (z n) ∈ trimmedRectangle 5 5 0 \ (I n).exceptional) →
    CoefficientTendstoLocallyL1 l
      (fun n => (fun w : ℂ => z n + ((A n).a : ℂ) * w) ⁻¹' oppositeChartDomain (I n) (A n))
      (fun n => planeSphereBeltramiPull
        (fun w => oppositeChart (I n) (A n) (z n + ((A n).a : ℂ) * w)) μ)
      Set.univ (fun _ => (ν : ℂ))

end YeChenII.RtGoodZoomSpec
