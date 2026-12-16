import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.KernelDefs
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticCoefficients

open scoped ContDiff

namespace ShiftLimits.Analytic.PrimeKernel.Spec

open Classical in
/-- Theorem 35.2, uniformly in scale, modulus, and real frequency. -/
def localizedPrimeSums : Prop :=
  ∀ (Φ : ℝ → ℂ), ContDiff ℝ ∞ Φ → HasCompactSupport Φ →
    tsupport Φ ⊆ Set.Ioo (1 / 2 : ℝ) 3 →
    ∀ J : ℝ, 1 ≤ J →
      ∃ C : ℝ, 0 < C ∧
        ∀ P : ℝ, 2 ≤ P →
          ∀ {q d : ℕ} [NeZero q] [NeZero d]
            (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ d),
            ψ.IsPrimitive → ∀ hd : d ∣ q, DirichletCharacter.changeLevel hd ψ = χ →
            ∀ w : ℝ,
              ‖OrdinaryV89.primeKernel Φ χ P w‖ / P ≤
                C * ((if (⟨d, ψ⟩ : Σ n : ℕ, DirichletCharacter ℂ n) ∈
                          OrdinaryV89.sexticExceptionalCharacters then (1 : ℝ) else 0) /
                      (1 + |w|) ^ J +
                    P ^ (-(8 * OrdinaryV89.rho0)) * Real.log (2 * (q : ℝ) * (3 + |w|)))

end ShiftLimits.Analytic.PrimeKernel.Spec
