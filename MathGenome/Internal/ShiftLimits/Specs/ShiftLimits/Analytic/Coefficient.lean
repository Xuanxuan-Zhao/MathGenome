import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticCoefficients

namespace ShiftLimits.Analytic.Coefficient.Spec

/-- Lemma B.1 with the coefficient from (rr-B). The two exceptional characters are indexed
by their primitive levels. -/
def primePowerCoefficients : Prop :=
  ∃ m₀ : ℕ, 1 ≤ m₀ ∧
    ∀ (m : ℕ), m₀ ≤ m →
      ∀ {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) (v : ℝ),
        ψ.IsPrimitive →
        ¬ (((⟨q, ψ⟩ : Σ d : ℕ, DirichletCharacter ℂ d) = ⟨1, 1⟩ ∨
            (⟨q, ψ⟩ : Σ d : ℕ, DirichletCharacter ℂ d) = ⟨3, OrdinaryV89.epsilonThree⟩) ∧
            |v| ≤ 2) →
        Real.log (2 * (ψ.conductor : ℝ) * (3 + |v|)) ≤ Real.exp ((1 / 10 ^ 7 : ℝ) * m) →
        ‖(∑' pa : Nat.Primes × ℕ+,
            let p : ℕ := pa.1
            let a : ℕ := pa.2
            ψ (p : ZMod q) ^ a *
              Complex.exp (((a : ℝ) * v : ℝ) * Complex.I * (Real.log (p : ℝ) : ℂ)) *
              (Real.log ((p ^ a : ℕ) : ℝ) : ℂ) ^ m /
              ((a : ℂ) * (p : ℂ) ^ (2 * a))) / (m.factorial : ℂ)‖ ≤
          Real.exp (-(5 / 10 ^ 7 : ℝ) * m)

def epsilonThreeValues : Prop :=
  ∀ n : ℕ, OrdinaryV89.epsilonThree (n : ZMod 3) =
    if n % 3 = 0 then 0 else if n % 3 = 1 then 1 else -1

def epsilonThreePrimitive : Prop :=
  OrdinaryV89.epsilonThree.IsPrimitive

end ShiftLimits.Analytic.Coefficient.Spec
