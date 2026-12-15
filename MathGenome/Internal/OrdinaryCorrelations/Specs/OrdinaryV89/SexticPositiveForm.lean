import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticCoefficients
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.KernelDefs

namespace OrdinaryV89.SexticPositiveForm

noncomputable section

/-- The positive prime-power weight in Appendix B, indexed by positive exponents. -/
def primePowerWeight (m : ℕ) (pa : Nat.Primes × ℕ+) : ℝ :=
  Real.log (((pa.1 : ℕ) ^ (pa.2 : ℕ) : ℕ) : ℝ) ^ m /
    (((pa.2 : ℕ) : ℝ) * (m.factorial : ℝ) * ((pa.1 : ℕ) : ℝ) ^ (2 * (pa.2 : ℕ)))

/-- The direct positive form of the sparse list of character twists. -/
def positiveForm {q J : ℕ} [NeZero q] (χ : Fin J → DirichletCharacter ℂ q)
    (t : Fin J → ℝ) (m : ℕ) (d : Fin J → ℂ) : ℝ :=
  ∑' pa : Nat.Primes × ℕ+, primePowerWeight m pa *
    ‖∑ j, d j * characterSequence (χ j) ((pa.1 : ℕ) ^ (pa.2 : ℕ)) *
      LocalUniformity.archimedeanTwist ((pa.2 : ℕ) * t j) (pa.1 : ℕ)‖ ^ 2

namespace Spec

/-- The bound in (rr-gram), uniform over sufficiently large scales and all
sparse lists at a common positive modulus. -/
def positiveFormBound : Prop :=
  ∃ C P₀ : ℝ, 0 < C ∧ 2 ≤ P₀ ∧
    ∀ (P : ℝ), P₀ ≤ P →
      ∀ {q J : ℕ} [NeZero q] (V : ℝ)
        (χ : Fin J → DirichletCharacter ℂ q) (t : Fin J → ℝ),
        TwistList V χ t → SparseTwistList P q J V →
        ∀ d : Fin J → ℂ, let m := ⌊Real.log P⌋₊
          positiveForm χ t m d ≤ C / (m : ℝ) * ∑ j, ‖d j‖ ^ 2

end Spec
end
end OrdinaryV89.SexticPositiveForm
