import MathGenome.SingleVariableAnalysis.FunctionSeries

open SingleVariableAnalysis

namespace Specs.FourVolumes.AN01
universe v

def weierstrass_majorant_test : Prop :=
  ∀ {E : Type v} (u : ℕ → E → ℝ) (M : ℕ → ℝ),
    (∀ n, 0 ≤ M n) → (∀ n x, |u n x| ≤ M n) → RealSeriesConverges M →
    RealFunctionSeriesUniformConverges u ∧
    RealFunctionSeriesUniformConverges (fun n x => |u n x|)

end Specs.FourVolumes.AN01
