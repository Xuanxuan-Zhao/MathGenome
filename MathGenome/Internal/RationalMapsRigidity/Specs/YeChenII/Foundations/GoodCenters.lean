import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Fields

open MeasureTheory

noncomputable section

namespace YeChenII.GoodCentersSpec

open DiskSpec (S disk planeArea)
open CoefficientSpec (SphereCoefficient planeSphereBeltramiPull)
open DynSpec (juliaSet IsPeriodic)
open RatdefsSpec (Rat)

abbrev IsGoodCenter_type := {d : ℕ} → Rat d → SphereCoefficient Set.univ →
  Set ℂ → (ℂ → S) → (ℂ → ℂ) → ℝ → ℂ → Prop

/-- The center lies in the chart domain, maps to a nonperiodic Julia point,
and satisfies the pullback error bound at every positive radius. -/
def IsGoodCenter : IsGoodCenter_type := fun f μ D P ω ε z =>
  z ∈ D ∧ P z ∈ juliaSet f ∧ ¬ IsPeriodic f (P z) ∧
    ∀ r : ℝ, 0 < r →
      (∫ w in disk z r ∩ D, ‖planeSphereBeltramiPull P μ w - ω w‖ ∂planeArea) ≤
        ε * Real.pi * r ^ 2

abbrev HasSmallExceptionalDensity_type := Set ℂ → ℝ → ℂ → Prop

/-- Every centered disk meets the specified exceptional set in at most the
given fraction of the full disk's area. -/
def HasSmallExceptionalDensity : HasSmallExceptionalDensity_type := fun B δ z =>
  ∀ r : ℝ, 0 < r → planeArea.real (B ∩ disk z r) ≤ δ * Real.pi * r ^ 2

end YeChenII.GoodCentersSpec
