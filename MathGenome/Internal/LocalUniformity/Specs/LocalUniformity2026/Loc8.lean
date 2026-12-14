import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.SpWeight
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.SpTests

open Filter MeasureTheory Set
open scoped BigOperators

namespace LocalUniformity.Loc8Spec

noncomputable section

universe u v

/-- The two moving window families in (terminal). -/
def movingWindow (proportional : Bool) (Y h y : ℝ) : ShortInterval :=
  ⟨y, if proportional then y * h / Y else h⟩

/-- The weighted absolute correlation on the original closed atom hull. -/
def hullCorrelation {N : NilpotentLieGroup.{u,v}} {k : ℕ}
    {M : FilteredNilmanifold N k} (F : M.Quotient → ℂ)
    (W : ℕ → ℝ) (ρ : ArithmeticSequence) (I : ShortInterval) : ℝ :=
  ⨆ A : AtomSpec.closedAtomHull F I,
    ‖(∑ n : I.integers,
      (SpecdefSpec.intervalWeight W n : ℂ) * (zeroExtend ρ n * conjugate (A.1 n))) /
      (I.length : ℂ)‖

def biasedListsStatement.{w} : Prop :=
  ∀ {ι : Type w} (l : Filter ι) (D k r : ℕ), 1 ≤ D → 1 ≤ k → r ≤ D →
    ∀ (N : NilpotentLieGroup.{u,v}) (M : FilteredNilmanifold N k)
      (basis : AdaptedIntegralBasis M r) (F : M.Quotient → ℂ),
      AtomSpec.IsFixedObservable basis F →
    ∀ (X Y h P : ι → ℝ) (ν : ι → ℕ → ℝ)
      (a b B : ℝ) (s : ℕ) (second : Option (ℝ × ℝ)),
      SpecdefSpec.IsTerminalWeightData l a b B s second X P ν →
      SpecdefSpec.IsTerminalScale l B X Y h →
    ∀ (ρ : ι → ArithmeticSequence), (∀ᶠ i in l, OneBounded (ρ i)) →
    ∀ (proportional : Bool) (lo hi C : ℝ), 0 < lo → lo ≤ hi → 0 < C →
      let W := fun i => SpecdefSpec.terminalWeight (X i) (P i) (ν i) s b B second
      (∀ᶠ i in l, (SpScaleSpec.spectralEnvelope C (X i))⁻¹ ≤
        ∫ y in Icc (lo * Y i) (hi * Y i),
          hullCorrelation F (W i) (ρ i) (movingWindow proportional (Y i) (h i) y) / y) →
      SpecdefSpec.HasBiasedLists.{w,u,v} l D k X Y h W ρ

end

end LocalUniformity.Loc8Spec
