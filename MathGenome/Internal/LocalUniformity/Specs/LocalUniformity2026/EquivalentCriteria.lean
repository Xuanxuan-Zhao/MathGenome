import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.OriginalTwist
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.LocalInverse
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.TaylorConverse

open Filter MeasureTheory
open scoped Topology

namespace LocalUniformity.EquivalentCriteriaSpec

/-- Scale assumptions common to the four criteria. -/
def Admissible (f : ℕ → ArithmeticSequence) (X H : ℕ → ℝ) : Prop :=
  (∀ m, OneBounded (f m)) ∧ (∀ m, CoprimeMultiplicative (f m)) ∧
  Tendsto X atTop atTop ∧ Tendsto H atTop atTop ∧
  (∀ᶠ m in atTop, ShortAdmissible (X m) (H m))

def GowersVanishing (j : ℕ) (f : ℕ → ArithmeticSequence) (X H : ℕ → ℝ) : Prop :=
  Tendsto (fun m => (∫ x in Set.Icc (X m) (2 * X m),
    CubeSpec.intervalGowers j ⟨x, H m⟩ (zeroExtend (f m)) ∂volume) / X m)
    atTop (𝓝 0)

def NilsequenceVanishing.{u,v} (j : ℕ) (f : ℕ → ArithmeticSequence)
    (X H : ℕ → ℝ) : Prop :=
  ∀ (k : ℕ), k ≤ j - 1 →
    ∀ (N : NilpotentLieGroup.{u,v}) (M : FilteredNilmanifold N k)
      (d : ℕ) (B : AdaptedIntegralBasis M d) (F : M.Quotient → ℂ),
      AtomSpec.IsFixedObservable B F →
      Tendsto (fun m => AtomSpec.localUniformity F (f m) (X m) (H m) /
        (X m * H m)) atTop (𝓝 0)

def PolynomialVanishing (j : ℕ) (f : ℕ → ArithmeticSequence) (X H : ℕ → ℝ) : Prop :=
  Tendsto (fun m => CircleSpec.polynomialCorrelation j (f m) (X m) (H m)) atTop (𝓝 0)

noncomputable def twistMagnitude {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (τ : ℝ) (f : ArithmeticSequence) (X : ℝ) : ℝ :=
  ‖LongProductSpec.dyadicMean (fun n => f n * conjugate (characterSequence χ n) *
    archimedeanTwist (-τ) n) X‖

/-- Uniform vanishing in the bounded modulus and frequency range. This
epsilon formulation of the maximum includes all the allowed characters at once. -/
def TwistVanishing (primitiveOnly : Bool) (j : ℕ) (f : ℕ → ArithmeticSequence)
    (X H : ℕ → ℝ) : Prop :=
  ∀ (Q C : ℝ), 1 ≤ Q → 1 ≤ C → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ m in atTop, ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ Q →
      ∀ (χ : DirichletCharacter ℂ q), (primitiveOnly = true → χ.IsPrimitive) →
        ∀ τ : ℝ, |τ| ≤ C * (X m / H m) ^ j → twistMagnitude χ τ (f m) (X m) < ε

/-- Corollary 13.2, with fixed tests at the real coordinate-model universes. -/
def equivalentCriteriaStatement : Prop :=
  ∀ (j : ℕ), 2 ≤ j → ∀ (f : ℕ → ArithmeticSequence) (X H : ℕ → ℝ),
    Admissible f X H →
      (GowersVanishing j f X H ↔ NilsequenceVanishing.{0,0} j f X H) ∧
      (GowersVanishing j f X H ↔ PolynomialVanishing j f X H) ∧
      (GowersVanishing j f X H ↔ TwistVanishing false j f X H) ∧
      ((∀ m, CompletelyMultiplicative (f m)) →
        (GowersVanishing j f X H ↔ TwistVanishing true j f X H))

/-- The twist criterion controls every fixed test, also on larger-universe
realizations of the nilmanifold. -/
def fixedTestsStatement.{u,v} : Prop :=
  ∀ (j : ℕ), 2 ≤ j → ∀ (f : ℕ → ArithmeticSequence) (X H : ℕ → ℝ),
    Admissible f X H →
    ∀ primitiveOnly : Bool, (primitiveOnly = true → ∀ m, CompletelyMultiplicative (f m)) →
      TwistVanishing primitiveOnly j f X H → NilsequenceVanishing.{u,v} j f X H

end LocalUniformity.EquivalentCriteriaSpec
