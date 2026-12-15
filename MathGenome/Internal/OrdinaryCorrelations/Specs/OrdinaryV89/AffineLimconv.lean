import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineConvolutions
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CubesDefs

open scoped BigOperators

namespace OrdinaryV89.AffineLimconvSpec

open AffineConvolutionsSpec (unitPhase reverseCoefficient)

/-- The transfer estimate for the reverse convolution in Section 21,
with a constant depending only on the cube order. -/
def affineLimconvStatement : Prop :=
  ∀ (s : ℕ), 2 ≤ s → ∃ C : ℝ, 0 < C ∧
    ∀ (b : ArithmeticSequence), OneBounded b → Multiplicative b →
    Summable (fun d : ℕ => ‖reverseCoefficient b d‖ / (d : ℝ)) →
    ∀ (D m : ℕ), 0 < D → 0 < m → ∀ (R : ℝ), 2 ≤ R →
    let M := D.factorial * m
    let g := reverseCoefficient b
    Q s M (unitPhase b) R ^ (2 ^ s : ℕ) ≤
      C * ((∑ d ∈ Finset.Icc 1 D, ‖g d‖ / (d : ℝ)) *
        (Q s m b R) ^ ((2 ^ s : ℝ)⁻¹) +
        ∑' d : ℕ, if D < d then ‖g d‖ / (d : ℝ) else 0)

end OrdinaryV89.AffineLimconvSpec
