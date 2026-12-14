import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.GridD

open scoped BigOperators

namespace LocalUniformity.SpGridtestsSpec

open GridDSpec NewtonGridSpec

universe u v

abbrev coprimeObstructionsStatement := GridDSpec.coprimeObstructionsStatement.{u,v}
abbrev uniqueBadPrimeStatement := GridDSpec.uniqueBadPrimeStatement.{u,v}
abbrev badPairsMeetStatement := GridDSpec.badPairsMeetStatement.{u,v}
abbrev characterCountStatement := GridDSpec.characterCountStatement.{u,v}
abbrev dilatedObstructionStatement := GridDSpec.dilatedObstructionStatement.{u,v}

/-- Pull back a unit obstruction whose character is integral on the larger lattice. -/
def dilatedObstructionOverLatticeStatement : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {k d : ℕ}
    {X : FilteredNilmanifold N k} {b : Module.Basis (Fin d) ℝ N.Algebra}
    {g : ℝ → N.G} {I : ShortInterval} {A : ℝ} (Λ : Subgroup N.G)
    (p : ℕ) (χ : N.Algebra →ₗ[ℝ] ℝ),
    X.lattice ≤ Λ → 0 < p → X.IsAdapted g →
    let gₚ := FilteredNilmanifold.dilate (p : ℝ) g
    let J := I.divide (p : ℝ)
    0 < J.length → 1 ≤ A → X.IsAdapted gₚ →
    χ ≠ 0 → IsHorizontal χ → IntegralOn χ Λ → CharacterHeightAtMost b χ A →
    (∃ E P : ℝ → ℝ, HasDegreeAtMost k E ∧ HasDegreeAtMost k P ∧
      NormalizedCoefficientBound k J.v J.length A E ∧
      GridValued integerLattice 1 P ∧
      ∀ t, characterValue χ (gₚ t) = E t + P t) →
    ObstructionFor X b g I A p χ ∧ IntegralOn χ Λ

/-- The harmonic mass of divided obstructions on any finite set of primes
with a common lower and upper bound. -/
def badDividedPrimeMassStatement : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {k d : ℕ}
    {X : FilteredNilmanifold N k} {b : Module.Basis (Fin d) ℝ N.Algebra}
    {g : ℝ → N.G} {I : ShortInterval} {A : ℝ} (T U : ℝ) (bad : Finset ℕ),
    1 ≤ A → 0 < T → X.IsAdapted g →
    gridConstant k * A * U ^ 2 ≤ I.length →
    ¬ UnitGridObstruction X b g I A →
    (∀ p ∈ bad, p.Prime ∧ T ≤ (p : ℝ) ∧ (p : ℝ) ≤ U ∧
      UnitGridObstruction X b (FilteredNilmanifold.dilate (p : ℝ) g) (I.divide (p : ℝ)) A) →
    (∑ p ∈ bad, (p : ℝ)⁻¹) ≤ (2 * A) ^ (4 * d) / T

end LocalUniformity.SpGridtestsSpec
