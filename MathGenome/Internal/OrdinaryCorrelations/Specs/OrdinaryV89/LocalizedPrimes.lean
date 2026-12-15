import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.KernelDefs
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticCoefficients

namespace OrdinaryV89.LocalizedPrimesSpec
open Classical in

/-- Theorem 27.2. The constant depends only on the smoothing function and the
decay exponent. The exceptional indicator refers to the primitive inducer. -/
def localizedPrimeBoundStatement : Prop :=
  ∀ Φ : ℝ → ℂ, KernelCutoff Φ → ∀ J : ℝ, 1 ≤ J →
    ∃ C : ℝ, 0 < C ∧
      ∀ (P : ℝ), 2 ≤ P → ∀ {q d : ℕ} [NeZero q] [NeZero d]
        (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ d),
        ψ.IsPrimitive → ∀ hd : d ∣ q, DirichletCharacter.changeLevel hd ψ = χ →
        ∀ w : ℝ, ‖primeKernel Φ χ P w‖ / P ≤
          C * ((if (⟨d, ψ⟩ : Σ n : ℕ, DirichletCharacter ℂ n) ∈
                    sexticExceptionalCharacters then (1 : ℝ) else 0) /
                  (1 + |w|) ^ J +
                P ^ (-(8 * rho0)) * Real.log (2 * (q : ℝ) * (3 + |w|)))

end OrdinaryV89.LocalizedPrimesSpec
