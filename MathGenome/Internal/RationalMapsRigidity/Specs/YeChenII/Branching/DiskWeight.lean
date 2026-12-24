import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Branching.Branchdefs
import Mathlib.Analysis.Complex.Harmonic.MeanValue

noncomputable section

namespace YeChenII.DiskWeightSpec

open Set InnerProductSpace
open scoped ENNReal
open DiskSpec CoverdefsSpec BranchdefsSpec DegreeDefsSpec

/-- The logarithmic weight of a disk self-map at a point of the disk. -/
def diskLogWeight (L : ℂ → ℂ) (z : ℂ) : ℝ :=
  Real.log ((1 - ‖L z‖ ^ 2) / (1 - ‖z‖ ^ 2))

/-- The anchored disk lift has a harmonic majorant that agrees with the
regular-point sum, and its logarithmic weight has uniformly bounded means. -/
def diskWeight_type : Prop :=
  ∀ {V : Set S} {p : S → S} {x : S} {π : ℂ → S} {M : ℝ},
    IsProperAnalyticBoundaryMap V (sphereFinite '' unitDisk) p →
    p x = sphereFinite 0 →
    (weightedRamification V p x : EReal) ≤ (M : EReal) →
    IsPointedDiskCover V x π →
    let L : ℂ → ℂ := finiteChart ∘ p ∘ π
    ∃ h : ℂ → ℝ, HarmonicOnNhd h unitDisk ∧
      (∀ z ∈ unitDisk, π z ∉ criticalSet V p →
        h z = Real.log ‖deriv L z‖ + (weightedRamification V p (π z)).toReal) ∧
      (∀ z ∈ unitDisk, 0 ≤ diskLogWeight L z ∧ diskLogWeight L z ≤ h z) ∧
      h 0 ≤ M ∧
      ∀ r : ℝ, 0 < r → r < 1 → Real.circleAverage (diskLogWeight L) 0 r ≤ M

end YeChenII.DiskWeightSpec
