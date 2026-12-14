import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Specdef
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.GridD
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ResultV
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Substitute
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.RationalOps
import Mathlib.Algebra.Lie.Prod

namespace LocalUniformity.SpPairGraphSpec

universe u v

open SpecdefSpec GridDSpec

/-- A window containing the first progression sample has controlled length and
offset relative to the span of the progression. -/
def progressionSpanComparisonStatement : Prop :=
  ∀ (I : ShortInterval) (r : ℤ) (s n : ℕ),
    0 < s → 0 < n → ∀ K : ℝ, 0 ≤ K →
    I.length ≤ K * (n : ℝ) → r + (s : ℤ) ∈ I.integers →
    0 < I.length ∧ I.length ≤ (1 + K) * ((s : ℝ) * n) ∧
      |I.v - (r : ℝ)| ≤ (1 + K) * ((s : ℝ) * n)

/-- The integer annihilator obtained from rational spanning and bracket columns. -/
noncomputable def horizontalHeightBound (d U : ℕ) : ℝ :=
  (RationalOpsSpec.projectionBound (2 * d + d * d) U
    (RationalOpsSpec.inverseBound d U) : ℝ) ^ (d + 1)

/-- A common threshold for the height and normalized coefficients of the
unit-grid obstruction. In fixed dimension and degree the bounds are polynomial. -/
noncomputable def obstructionBound (k d U : ℕ) (S A K : ℝ) : ℝ :=
  let W := horizontalHeightBound d U
  max 1 (max (A * W) (A * ((d : ℝ) * (SubstituteSpec.smoothBound k S K * W))))

/-- With both divided windows unobstructed, the middle subgroup of a square
factorization is the graph of an automorphism. The four projected outer
factors retain their separate smoothness and coefficient-denominator bounds. -/
def comparisonFromProductFactorizationStatement : Prop :=
  ∀ {N P : NilpotentLieGroup.{u,v}} {k d e : ℕ}
    {M : FilteredNilmanifold N k} {X : FilteredNilmanifold P k}
    (B : AdaptedIntegralBasis M d) (E : AdaptedIntegralBasis X e)
    (f : P.G ≃* N.G × N.G) (L : P.Algebra ≃ₗ⁅ℝ⁆ (N.Algebra × N.Algebra)),
    (∀ z, f (P.exp z) = (N.exp (L z).1, N.exp (L z).2)) →
    (∀ i x, x ∈ X.layer i → (f x).1 ∈ M.layer i ∧ (f x).2 ∈ M.layer i) →
    ∀ (idx₁ idx₂ : Fin d → Fin e),
    (∀ x i, B.basis.repr (L x).1 i = E.basis.repr x (idx₁ i)) →
    (∀ x i, B.basis.repr (L x).2 i = E.basis.repr x (idx₂ i)) →
    ∀ (Z : N.Algebra), Z ≠ 0 →
    (∀ Y : N.Algebra, (∀ W : N.Algebra, ⁅Y, W⁆ = 0) → ∃ t : ℝ, Y = t • Z) →
    ∀ (D₀ k₀ : ℕ), (∀ i, M.layer i = characteristicLayer N D₀ k₀ d i) →
    ∀ (g : ℝ → P.G), X.IsAdapted g →
    ∀ (I J₁ J₂ J : ShortInterval) (U : ℕ) (S A K R : ℝ),
    1 ≤ U → B.structureConstantsHeightAtMost U → S ≤ U → 0 ≤ S → 1 ≤ K →
    (∀ W ∈ ({J₁, J₂, J} : Set ShortInterval),
      0 < W.length ∧ W.length ≤ K * I.length ∧ |W.v - I.v| ≤ K * I.length) →
    obstructionBound k d U S A K ≤ R →
    (¬ UnitGridObstruction M B.basis (fun t => (f (g t)).1) J₁ R) →
    (¬ UnitGridObstruction M B.basis (fun t => (f (g t)).2) J₂ R) →
    ResultVSpec.Factorization E (ℝ ∙ L.symm (Z, 0)) g I S A →
    ∃ (φ : N.G ≃* N.G) (l : N.Algebra ≃ₗ⁅ℝ⁆ N.Algebra)
      (ε₁ ε₂ γ₁ γ₂ : ℝ → N.G),
      (∀ z, φ (N.exp z) = N.exp (l z)) ∧
      (∀ i j, RationalEntryHeightAtMost (B.basis.repr (l (B.basis i)) j)
        (RationalOpsSpec.sumBound (2 * d) (U * RationalOpsSpec.inverseBound (2 * d) U))) ∧
      (∀ i x, φ x ∈ M.layer i ↔ x ∈ M.layer i) ∧
      B.smoothOn ε₁ J (SubstituteSpec.smoothBound k S K) ∧
      B.smoothOn ε₂ J (SubstituteSpec.smoothBound k S K) ∧
      B.denominatorAtMost γ₁ A ∧ B.denominatorAtMost γ₂ A ∧
      ∀ t, (f (g t)).1 = (ε₁ t * (φ (ε₂ t))⁻¹) * φ (f (g t)).2 * ((φ (γ₂ t))⁻¹ * γ₁ t)

end LocalUniformity.SpPairGraphSpec
