import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.BesselLog

noncomputable section
namespace Specs.FourVolumes.EQ02.C04_11
open Specs.D13Unified.Ch09.Indicial Specs.D13Unified.Ch09.Resonance
open Specs.D13Unified.Ch09.Frobenius Specs.D13Unified.Ch09.SingularExamples

def regularSingular : Prop :=
  (∀ (E : Equation) (L : LogBranch E.radius) (r : ℂ),
    indicialValue E r = 0 → Nonresonant E r →
    ∃ a, FirstSolution E L r a) ∧
  (∀ (E : Equation) (L : LogBranch E.radius) (r s : ℂ),
    indicialValue E r = 0 → indicialValue E s = 0 →
    (∀ n : ℤ, r - s ≠ (n : ℂ)) →
    ∃ a b, FirstSolution E L r a ∧ FirstSolution E L s b ∧
      independentValue L (fun z => powerValue L r z * a z)
        (fun z => powerValue L s z * b z)) ∧
  (∀ (E : Equation) (L : LogBranch E.radius) (r s : ℂ) (m : ℕ),
    AreIndicialRoots E r s → r - s = (m : ℂ) →
    ∃ a, FirstSolution E L r a ∧
      ∃ (ρ : ℝ) (hρ : 0 < ρ) (hlt : ρ < E.radius) (b : ℂ → ℂ) (c : ℂ),
        let B := restrictBranch E L ρ hρ hlt.le
        let y := fun z => powerValue B r z * a z
        let w := fun z => powerValue B s z * b z + c * y z * B.log z
        DifferentiableOn ℂ b (Metric.ball 0 ρ) ∧
        (m = 0 → c ≠ 0) ∧ (m ≠ 0 → b 0 = 1) ∧
        solutionValue (restrictEquation E ρ hρ hlt.le) B w ∧
        independentValue B y w) ∧
  (∀ (R : ℝ) (hR : 0 < R) (L : LogBranch R) (ν : ℂ), ν ≠ 0 →
    let E := eulerEquation R hR 1 (-(ν^2))
    solutionValue E L (powerValue L ν) ∧ solutionValue E L (powerValue L (-ν)) ∧
    independentValue L (powerValue L ν) (powerValue L (-ν))) ∧
  (∀ (R : ℝ) (hR : 0 < R) (L : LogBranch R),
    let E := eulerEquation R hR 1 0
    solutionValue E L (fun _ => 1) ∧ solutionValue E L L.log ∧
    independentValue L (fun _ => 1) L.log) ∧
  Specs.FourVolumes.EQ02.BesselLog.statement

end Specs.FourVolumes.EQ02.C04_11
