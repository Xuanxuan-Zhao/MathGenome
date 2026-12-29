import MathGenome.Internal.ODEDynamics.Specs.D13Unified.Ch09.SingularExamples
import MathGenome.Internal.ODEDynamics.Specs.D13Unified.Ch09.Resonance

noncomputable section
namespace Specs.FourVolumes.EQ02.BesselLog
open Specs.D13Unified.Ch09.Indicial Specs.D13Unified.Ch09.Resonance
open Specs.D13Unified.Ch09.SingularExamples

/-- Exact analytic remainders specify both Taylor expansions. The second
solution is written as the upper solution times its Laurent-log primitive. -/
def statement : Prop :=
  ∀ (R : ℝ) (hR : 0 < R) (L : LogBranch R),
  let E := besselEquation R hR 1
  ∃ a u : ℂ → ℂ,
    FirstSolution E L 1 a ∧ DifferentiableOn ℂ u (Metric.ball 0 R) ∧
    (∀ z ∈ Metric.ball (0 : ℂ) R, a z = 1 - z^2/8 + z^4 * u z) ∧
    ∃ (ρ : ℝ) (hρ : 0 < ρ) (hlt : ρ < R) (v P : ℂ → ℂ),
      let D := besselEquation ρ hρ 1
      let B := restrictBranch E L ρ hρ hlt.le
      let y := fun z => powerValue B 1 z * a z
      let V := fun z => -1 / (2*z^2) + P z + (1/4 : ℂ) * B.log z
      DifferentiableOn ℂ v (Metric.ball 0 ρ) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) ρ, a z ≠ 0 ∧ 1 / a z ^ 2 = 1 + z^2/4 + z^4 * v z) ∧
      DifferentiableOn ℂ P (Metric.ball 0 ρ) ∧
      (∀ z ∈ slitDiscValue ρ B.angle, HasDerivAt V (1 / (z^3 * a z^2)) z) ∧
      solutionValue D B (fun z => y z * V z) ∧
      independentValue B y (fun z => y z * V z) ∧
      ∀ (s : ℝ) (hs : 0 < s) (hsρ : s ≤ ρ) (b : ℂ → ℂ),
        let C := restrictBranch D B s hs hsρ
        let w := fun z => powerValue C (-1) z * b z
        DifferentiableOn ℂ b (Metric.ball 0 s) →
        solutionValue (besselEquation s hs 1) C w →
        b 0 = 0 ∧ ¬ independentValue C y w
end Specs.FourVolumes.EQ02.BesselLog
