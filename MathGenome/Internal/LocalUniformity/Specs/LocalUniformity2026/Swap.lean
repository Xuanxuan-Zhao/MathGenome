import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Polar
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvMixedData

namespace LocalUniformity.SwapSpec

open InvMultidegreeDataSpec InvPolarizeSpec InvMixedDataSpec InvSizeSpec PolarSpec

/-- Symmetry for the supplied pair of polarized tests, using the mixed mean
of their input test. The choice of either vector precedes this implication. -/
def swapStatement : Prop :=
  ∀ t k c C Ccancel Cmean : ℕ, 1 ≤ t → ∃ D length : ℕ,
    ∀ (A : ℝ) (N : ℕ), 2 ≤ A → LongEnough A length N →
    ∀ {G : NilpotentLieGroup.{0,0}} {d : ℕ} {M : FilteredNilmanifold G k}
      {L : Filtration G (inputDegree t)} {φ : ScalarTest L M}
      {η : L.layer (inputTop t) →ₗ[ℝ] ℝ}
      (B : AdaptedIntegralBasis M d) (P : PolarizedTests φ η A C),
      φ.IsControlled B A c → InverseCancellation P Ccancel →
      HasLargeMixedMean t (castScalarTest (inputDegree_eq_tupleDegreeSet t) φ) A Cmean N →
      SwapOnBox P N D

end LocalUniformity.SwapSpec
