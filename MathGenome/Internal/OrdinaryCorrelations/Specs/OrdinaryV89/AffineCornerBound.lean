import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineCubeTransfer

open scoped BigOperators

namespace OrdinaryV89.AffineCornerBoundSpec

open LocalUniformity (CubeVertex ShortInterval conjugate)
open LocalUniformity.CubeSpec (position intervalCubes)
open AffineCubeTransferSpec (translatedBlock)

/-- Unnormalized sum over the integer base and all signed steps. The support hypotheses
in the estimates below ensure that only finitely many summands are nonzero. -/
noncomputable def integerCornerSum {s : ℕ} (conj : CubeVertex s → Bool)
    (f : CubeVertex s → IntegerSequence) : ℂ :=
  ∑ᶠ c : CubeTuple s, ∏ ω : CubeVertex s,
    if conj ω then conjugate (f ω (position c.1 c.2 ω)) else f ω (position c.1 c.2 ω)

def integerCornerSumType :=
  ∀ {s : ℕ}, (CubeVertex s → Bool) → (CubeVertex s → IntegerSequence) → ℂ

def integerCornerSumEqStatement : Prop :=
  ∀ {s : ℕ} (I : ShortInterval) (conj : CubeVertex s → Bool)
    (f : CubeVertex s → IntegerSequence),
    (∀ ω n, n ∉ I.integers → f ω n = 0) →
    integerCornerSum conj f = ∑ c ∈ intervalCubes s I, ∏ ω : CubeVertex s,
      if conj ω then conjugate (f ω (position c.1 c.2 ω)) else f ω (position c.1 c.2 ω)

/-- An explicit estimate for any cyclic order large enough for the enclosing interval. -/
def cyclicCornerBoundStatement : Prop :=
  ∀ {s m M : ℕ} [NeZero M] (I : ShortInterval) (conj : CubeVertex s → Bool)
    (f : CubeVertex s → IntegerSequence) (b : IntegerSequence),
    2 ≤ s → 0 < m → (blockInterval m).integers ⊆ I.integers →
    2 * I.integers.card < M → conj ∅ = false →
    (∀ n, f ∅ n = if n ∈ (blockInterval m).integers then b n else 0) →
    (∀ ω ≠ ∅, ∀ n ∉ I.integers, f ω n = 0) →
    (∀ ω ≠ ∅, ∀ n, ‖f ω n‖ ≤ 1) →
    ‖integerCornerSum conj f‖ ≤
      (M : ℝ) ^ (s + 1) * blockGowers s m b

/-- The two closed integer ranges used in the divisibility and block decompositions
are respectively `[-s-1,m+1]` and `[-sm,(s+1)m]`. The same constant works for both.
The conjugation flags include the unmodified product and any selection of odd vertices. -/
def integerCornerBoundStatement : Prop :=
  ∀ s : ℕ, 2 ≤ s → ∃ C : ℝ, 0 < C ∧
    ∀ (m : ℕ) (I : ShortInterval) (conj : CubeVertex s → Bool)
      (f : CubeVertex s → IntegerSequence) (b : IntegerSequence),
      0 < m →
      (I = translatedBlock (-(s : ℤ) - 1) (m + s + 3) ∨
        I = translatedBlock (-(s : ℤ) * (m : ℤ)) ((2 * s + 1) * m + 1)) →
      conj ∅ = false →
      (∀ n, f ∅ n = if n ∈ (blockInterval m).integers then b n else 0) →
      (∀ ω ≠ ∅, ∀ n ∉ I.integers, f ω n = 0) →
      (∀ ω ≠ ∅, ∀ n, ‖f ω n‖ ≤ 1) →
      ‖integerCornerSum conj f‖ ≤ C * (m : ℝ) ^ (s + 1) * blockGowers s m b

end OrdinaryV89.AffineCornerBoundSpec
