import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MFirstRestrictions
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MCutoffEnergy
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MHorizontal
import Mathlib.Analysis.SpecialFunctions.Artanh

open Function Set Metric
open scoped ENNReal BigOperators

namespace Specs.YeChenExp.M133

/-- First-entry pullback and its summed loss. The two lower bounds on
the chart radius give uniform positivity and uniform divergence as the gap grows. -/
def first_entry_horizontal_chart_type : Prop :=
  ∀ (c : Exp.Parameter) (x : ℂ) (n : ℕ) (κ : ℝ),
    ¬ Exp.Hyperbolic c → x ≠ 0 → 0 < n →
    let a := MGaps.priorLogMax c n x
    let T := MGaps.orbitLogModulus c n x
    a < κ → κ < T →
    let d := κ - a
    let r := Real.exp (-κ)
    ∃ (A : MHorizontal.HorizontalChart c x) (s : ℕ → ℝ),
      A.k = n - 1 ∧ A.h = -κ - Real.log ‖(c : ℂ)‖ ∧ A.B = T - κ ∧
      s n = 1 ∧ (∀ j < n, 0 < s j ∧ s j ≤ s (j + 1)) ∧
      A.S = (if s 0 = 1 then ⊤ else ENNReal.ofReal (2 * Real.artanh (s 0))) ∧
      (∀ j < n,
        Base.UnivalentOn (MHorizontal.horizontalChartDomain A.S) ((Exp.f c)^[j] ∘ A.P) ∧
        MapsTo ((Exp.f c)^[j] ∘ A.P) (MHorizontal.horizontalChartDomain A.S)
          (closedBall (0 : ℂ) r)ᶜ) ∧
      (∀ j < n, ∀ k < n, j ≠ k →
        Disjoint (((Exp.f c)^[j] ∘ A.P) '' MHorizontal.horizontalChartDomain A.S)
          (((Exp.f c)^[k] ∘ A.P) '' MHorizontal.horizontalChartDomain A.S)) ∧
      (let q := fun j => s j / s (j + 1)
       let loss := ∑ j ∈ Finset.range n, (1 - q j) / q j;
       -Real.log (s 0) ≤ loss ∧
       ∀ d₀ : ℝ, 0 < d₀ → d₀ ≤ d →
         let C := 4 * Real.pi / MCutoffEnergy.cutoffStripWidth d₀
         loss ≤ C / d ∧
         ENNReal.ofReal (Real.exp (- (C / d₀))) ≤ A.S ∧
         ENNReal.ofReal (Real.log (d / C)) ≤ A.S)

end Specs.YeChenExp.M133
