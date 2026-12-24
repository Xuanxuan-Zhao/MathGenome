import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClJump
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.Tangent
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Topology.MetricSpace.Bounded

noncomputable section

open Set Filter MeasureTheory D12Complex.Mobius
open scoped Topology ENNReal

namespace YeChenII.ClMomentsSpec

open DiskSpec RatdefsSpec DegreeDefsSpec ClSectionSpec ClAnnulusdefsSpec ClJumpSpec

/-- The Cauchy differential in the chosen Möbius coordinate. The analytic germ
in the reciprocal coordinate gives its holomorphic extension at infinity. -/
def annulusCauchyMoments_type : Prop :=
  ∀ {d m : ℕ} {f : Rat d} {U : Set S} {r R s : ℝ} {φ : ℂ → S} {ψ : S → ℂ}
      {multiplier : ℂ}, 2 ≤ d →
    IsRotationAnnulusChart f U m r R φ ψ multiplier →
    IsAnnulusContourRadius f m φ r R s →
    (∀ Y : holomorphicSections f.val, annulusRotationFunctional f m φ r R s Y = 0) →
    ∃ M : Coefficients, Regular M ∧
      (∀ p ∈ criticalSet univ f.val, mobiusMap M p ≠ sphereInfty) ∧
      (∀ j (p : S), p ∈ annulusCycleDomain (m := m) f φ r R j →
        mobiusMap M p ≠ sphereInfty) ∧
      let F := jumpChart (m := m) f φ M
      let Q := jumpCoefficient f φ r R M
      let C := ⋃ j, F j '' Metric.sphere (0 : ℂ) s
      let q := cauchyContourSum F Q s
      HasCauchyJump F Q r R s ∧
      (q =O[Bornology.cobounded ℂ] fun z => (z ^ 4)⁻¹) ∧
      (∀ p ∈ criticalSet univ f.val, q (finiteChart (mobiusMap M p)) = 0) ∧
      ∃ h : ℂ → ℂ, AnalyticAt ℂ h 0 ∧
        (h =ᶠ[𝓝[≠] (0 : ℂ)] fun t => q t⁻¹ / t ^ 4) ∧
        (∫⁻ z in Cᶜ, ENNReal.ofReal ‖q z‖ ∂planeArea) < ∞

end YeChenII.ClMomentsSpec
