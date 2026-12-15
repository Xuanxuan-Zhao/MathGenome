import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticCoefficients
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

namespace OrdinaryV89.SexticTrivialSpec

/-- The uniform principal majorant in (rr-triv), including the exceptional pairs. -/
def normLePrincipalStatement : Prop :=
  ∀ {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) (v : ℝ) (m : ℕ), 1 ≤ m →
    ‖sexticCoefficient ψ v m‖ ≤ (sexticCoefficient (1 : DirichletCharacter ℂ 1) 0 m).re

/-- The implied constant in (rr-triv) is independent of the coefficient index. -/
def principalBoundStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m →
    (sexticCoefficient (1 : DirichletCharacter ℂ 1) 0 m).re ≤ C / (m : ℝ)

/-- The partial-summation weight has weighted absolute derivative integral at most (3/m). -/
def integralBoundStatement : Prop :=
  ∀ m : ℕ, 1 ≤ m →
    let G : ℝ → ℝ := fun x => Real.log x ^ (m - 1) / ((m.factorial : ℝ) * x ^ 2)
    MeasureTheory.IntegrableOn (fun x => x * |deriv G x|) (Set.Ioi 1) ∧
      (∫ x in Set.Ioi (1 : ℝ), x * |deriv G x|) ≤ 3 / (m : ℝ)

end OrdinaryV89.SexticTrivialSpec
