import MathGenome.SingleVariableAnalysis.FunctionSeries

open SingleVariableAnalysis

namespace FourVolumes.AN01
universe v

theorem weierstrass_majorant_test :
  ∀ {E : Type v} (u : ℕ → E → ℝ) (M : ℕ → ℝ),
    (∀ n, 0 ≤ M n) → (∀ n x, |u n x| ≤ M n) → RealSeriesConverges M →
    RealFunctionSeriesUniformConverges u ∧
    RealFunctionSeriesUniformConverges (fun n x => |u n x|) := by
  intro E u M hM0 hb hM
  obtain ⟨hu, habs, _⟩ := real_m_test u M hM0 hb hM
  exact ⟨hu, habs⟩

end FourVolumes.AN01
