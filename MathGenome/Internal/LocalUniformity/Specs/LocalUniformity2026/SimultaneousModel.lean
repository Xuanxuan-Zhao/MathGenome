import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Model
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Dil
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Atoms
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.CubeForms

open Filter MeasureTheory

namespace LocalUniformity.SimultaneousModelSpec

/-- The model pair is chosen from the data at `X`. Both length thresholds
are uniform over one-bounded multiplicative inputs and over the chosen pair. -/
def localCorrelationsStatement.{u,v} : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {k d : ℕ} {M : FilteredNilmanifold N k}
    (B : AdaptedIntegralBasis M d) (F : M.Quotient → ℂ),
    AtomSpec.IsFixedObservable B F →
    ∀ ε : ℝ, 0 < ε → ∃ X₀ H₀ : ℝ,
      ∀ (X H : ℝ) (f : ArithmeticSequence) (a : ModelPair),
        X₀ ≤ X → H₀ ≤ H → ShortAdmissible X H →
        OneBounded f → CoprimeMultiplicative f → ModelSpec.IsChoice f X a →
        |AtomSpec.localUniformity F (ModelSpec.remainder f X a) X H / (X * H)| < ε

/-- The mean of the interval-normalized Gowers norm of the model remainder. -/
noncomputable def meanLocalGowers (j : ℕ) (b : ArithmeticSequence) (X H : ℝ) : ℝ :=
  (∫ x in Set.Icc X (2 * X), CubeSpec.intervalGowers j ⟨x, H⟩ (zeroExtend b) ∂volume) / X

/-- The coefficient, local Gowers, long twisted sum, and rough distance
conclusions of Theorem 11.1 use the same model data as its local correlations
conclusion. A fixed choice rule takes only `f` and `X`, as in `ModelSpec.choiceRuleStatement`. -/
def simultaneousApproximationStatement : Prop :=
  (∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop,
    ∀ (f : ArithmeticSequence) (a : ModelPair),
      OneBounded f → CoprimeMultiplicative f → ModelSpec.IsChoice f X a →
      ‖ModelSpec.coefficient f X a‖ ≤ 1 + ε) ∧
  (∀ j : ℕ, 2 ≤ j → ∀ ε : ℝ, 0 < ε → ∃ X₀ H₀ : ℝ,
    ∀ (X H : ℝ) (f : ArithmeticSequence) (a : ModelPair),
      X₀ ≤ X → H₀ ≤ H → ShortAdmissible X H →
      OneBounded f → CoprimeMultiplicative f → ModelSpec.IsChoice f X a →
      |meanLocalGowers j (ModelSpec.remainder f X a) X H| < ε) ∧
  (∃ κ : ℝ, 0 < κ ∧ ∀ A C D : ℝ, 1 ≤ A → 1 ≤ C → 1 ≤ D →
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℝ in atTop,
      ∀ (f : ArithmeticSequence) (a : ModelPair),
        OneBounded f → CoprimeMultiplicative f → ModelSpec.IsChoice f X a →
        DilSpec.LongTwistBound A C D κ K X (ModelSpec.remainder f X a)) ∧
  (∀ δ : ℝ, 0 < δ → ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℝ in atTop,
    ∀ (f : ArithmeticSequence) (a : ModelPair),
      OneBounded f → CoprimeMultiplicative f → ModelSpec.IsChoice f X a →
      δ ≤ ‖ModelSpec.coefficient f X a‖ →
      roughDistanceSq X (modelCutoff X) f a.xi.character a.tau ≤ K)

end LocalUniformity.SimultaneousModelSpec
