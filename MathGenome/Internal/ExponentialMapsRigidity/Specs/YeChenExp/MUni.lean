import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MRegime

open Function
open scoped ENNReal

namespace Specs.YeChenExp.MUni

/-- Uniform displacement, univalence and derivative estimates at the closest
singular return scale, as in (9.2) and (9.3). The pointwise derivative bounds
express the bound on the maximum over times (0 \le j < N). -/
def return_univalence_type : Prop :=
  ∀ (c : ℂ) (μ : ℂ → ℂ), MRegime.MRegime c μ →
    ∃ κ C : ℝ, 0 < κ ∧ 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      let s := (Exp.b c N).toReal
      let U := Base.disk 0 (κ * s)
      (∀ j : ℕ, j < N → ∀ z ∈ U, ‖(Exp.f c)^[j] z - Exp.a c j‖ ≤ Real.log 2) ∧
      Base.UnivalentOn U ((Exp.f c)^[N]) ∧
      ENNReal.ofReal (κ * s) ≤ MRegime.univalenceRadius ((Exp.f c)^[N]) ∧
      MRegime.univalenceRadius ((Exp.f c)^[N]) ≤ ENNReal.ofReal (C * s) ∧
      ∀ j : ℕ, j < N → s * ‖Exp.D c j‖ ≤ C

end Specs.YeChenExp.MUni
