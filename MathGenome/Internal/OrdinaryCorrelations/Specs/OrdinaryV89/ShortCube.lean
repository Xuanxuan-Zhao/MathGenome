import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.BiasMoment
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineCubeTransfer

open LocalUniformity (AdaptedIntegralBasis FilteredNilmanifold NilpotentLieGroup)
open LocalUniformity.AtomSpec (IsFixedObservable localUniformity)
open LocalUniformity.CubeSpec (cornerProduct intervalCubes)

namespace OrdinaryV89.ShortCubeSpec

/-- The uniform cube average on offsets in `{1, …, H}`, with a normalized ordinary
average on `(X, 2X]` at each cube. The extension agrees with `g` at every argument
in these products for `X ≥ 1`. -/
noncomputable def fullCubeMean (j H : ℕ) (g : ArithmeticSequence) (X : ℝ) : ℂ :=
  LocalUniformity.finiteAverage
    (intervalCubes j (AffineCubeTransferSpec.translatedBlock 1 H)) fun c =>
      (∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊,
        cornerProduct (fun _ a => zeroExtend g ((n : ℤ) + a)) c.1 c.2) / (X : ℂ)

/-- The lower bound in (fullcube). The estimate holds for all integer lengths
up to `X`, hence in particular for the very short lengths up to `log X`.
The order is fixed before the uniform lower bound and cutoff are chosen. -/
def fullCubeLowerBoundStatement.{u, v} : Prop :=
  ∀ {N : NilpotentLieGroup.{u, v}} {k d : ℕ} {M : FilteredNilmanifold N k}
    (B : AdaptedIntegralBasis M d) (F : M.Quotient → ℂ),
    IsFixedObservable B F → 1 ≤ k →
    ∀ (η : ℝ), 0 < η → ∀ (j : ℕ), k + 1 ≤ j →
      ∃ (δ X₀ : ℝ), 0 < δ ∧ 1 ≤ X₀ ∧
        ∀ (g : ArithmeticSequence) (X : ℝ) (H : ℕ),
          OneBounded g → X₀ ≤ X → 2 ≤ H → (H : ℝ) ≤ X →
          η * X * (H : ℝ) ≤ localUniformity F g X H →
          δ ≤ (fullCubeMean j H g X).re

end OrdinaryV89.ShortCubeSpec
