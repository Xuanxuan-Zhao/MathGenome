import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticCoefficients
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

namespace OrdinaryV89

/-- The term in the natural-number series for the prime-power coefficient. -/
noncomputable def sexticVonMangoldtTerm {q : ℕ} [NeZero q]
    (ψ : DirichletCharacter ℂ q) (v : ℝ) (m n : ℕ) : ℂ :=
  characterSequence ψ n * LocalUniformity.archimedeanTwist v n *
    (ArithmeticFunction.vonMangoldt n : ℂ) * (Real.log (n : ℝ) : ℂ) ^ (m - 1) /
    ((m.factorial : ℂ) * (n : ℂ) ^ 2)

namespace SexticAbsoluteSpec

def termType := ∀ {q : ℕ} [NeZero q], DirichletCharacter ℂ q → ℝ → ℕ → ℕ → ℂ

def summablePrimePowersStatement : Prop :=
  ∀ {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) (v : ℝ) (m : ℕ), 1 ≤ m →
    Summable (fun pa : Nat.Primes × ℕ+ => ‖sexticCoefficientTerm ψ v m pa.1 pa.2‖)

def vonMangoldtSeriesStatement : Prop :=
  ∀ {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) (v : ℝ) (m : ℕ), 1 ≤ m →
    Summable (fun n : ℕ => ‖sexticVonMangoldtTerm ψ v m n‖) ∧
    sexticCoefficient ψ v m = ∑' n : {n : ℕ // 2 ≤ n}, sexticVonMangoldtTerm ψ v m n

/-- Joint absolute summability permits either order of summation. -/
def jointSummableStatement : Prop :=
  ∀ {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) (v : ℝ) (z : ℂ), ‖z‖ < 1 →
    Summable (fun i : (Nat.Primes × ℕ+) × ℕ+ =>
      ‖sexticCoefficientTerm ψ v i.2 i.1.1 i.1.2 / ((i.2 : ℕ).factorial : ℂ) *
        z ^ (i.2 : ℕ)‖)

def powerSeriesStatement : Prop :=
  ∀ {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) (v : ℝ) (z : ℂ), ‖z‖ < 1 →
    Summable (fun m : ℕ+ => ‖sexticCoefficient ψ v m * z ^ (m : ℕ)‖)

def principalMajorantStatement : Prop :=
  ∀ z : ℂ, ‖z‖ < 1 →
    Summable (fun m : ℕ+ =>
      ‖sexticCoefficient (1 : DirichletCharacter ℂ 1) 0 m * (‖z‖ : ℂ) ^ (m : ℕ)‖)

end SexticAbsoluteSpec
end OrdinaryV89
