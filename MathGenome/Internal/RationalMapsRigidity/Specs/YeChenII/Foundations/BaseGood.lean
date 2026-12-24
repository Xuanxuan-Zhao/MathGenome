import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.GoodCenters
import Mathlib.MeasureTheory.Integral.Bochner.Basic

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

namespace YeChenII.BaseGoodSpec

open DiskSpec (S PlaneSphereUnivalentOn planeArea)
open RatdefsSpec (Rat)
open CoefficientSpec (SphereCoefficient planeSphereBeltramiPull)
open FieldsSpec (NormalizedJuliaField)
open GoodCentersSpec (IsGoodCenter HasSmallExceptionalDensity)

/-- Uniform control at all positive radii on the complement of vanishing-area
exceptional sets. The second exceptional set is allowed to depend on the
density threshold, while the set whose density is measured stays fixed. -/
def centers_good_type : Prop :=
  ∀ {d : ℕ} (hd : 2 ≤ d) (f : Rat d) (μ : SphereCoefficient univ)
    (D : Set ℂ) (P : ℕ → ℂ → S) (ω : ℂ → ℂ),
    IsOpen D → Bornology.IsBounded D →
    (∀ n, PlaneSphereUnivalentOn D (P n)) →
    ContinuousOn ω D → (∀ z ∈ D, ‖ω z‖ = 1) →
    NormalizedJuliaField hd f μ →
    (∀ n, IntegrableOn (fun z => ‖planeSphereBeltramiPull (P n) μ z - ω z‖) D planeArea) →
    Tendsto (fun n => ∫ z in D, ‖planeSphereBeltramiPull (P n) μ z - ω z‖ ∂planeArea)
      atTop (𝓝 0) →
    ∃ (ε : ℕ → ℝ) (B : ℕ → Set ℂ),
      (∀ n, 0 < ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
      (∀ n, MeasurableSet (B n) ∧ B n ⊆ D) ∧
      Tendsto (fun n => planeArea (B n)) atTop (𝓝 0) ∧
      (∀ n, ∀ z ∈ D \ B n, IsGoodCenter f μ D (P n) ω (ε n) z) ∧
      ∀ δ : ℝ, 0 < δ →
        ∃ C : ℕ → Set ℂ, (∀ n, MeasurableSet (C n)) ∧
          Tendsto (fun n => planeArea (C n)) atTop (𝓝 0) ∧
          ∀ n, ∀ z ∉ C n, HasSmallExceptionalDensity (B n) δ z

end YeChenII.BaseGoodSpec
