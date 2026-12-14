import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Scalar
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.PrimePowers

open Filter
open scoped Topology

namespace LocalUniformity.PowerSpec

/-- The centered completely multiplicative remainder is scaled by three
before applying the transfer criterion. -/
noncomputable def centered (f : ArithmeticSequence) (X : ℝ) (a : ModelPair) :
    ArithmeticSequence :=
  fun n => ScalarSpec.completeRemainder f X a n / 3

def centeredDilationStatement : Prop :=
  ∀ᶠ X : ℝ in atTop, ∀ (f : ArithmeticSequence) (a : ModelPair),
    OneBounded f → CoprimeMultiplicative f → ¬ ModelSpec.ZeroOnPositive f →
    ModelSpec.IsMaximizer f X a →
    OneBounded (centered f X a) ∧
      DilSpec.ExactPrimeDilations (modelCutoff X) (centered f X a) f

/-- At every fixed positive divisor scale, the model is still chosen at X. -/
def centeredTransferStatement.{u,v} : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {k dim : ℕ} {M : FilteredNilmanifold N k}
    (B : AdaptedIntegralBasis M dim) (F : M.Quotient → ℂ),
    AtomSpec.IsFixedObservable B F →
    ∀ (X H : ℕ → ℝ) (f : ℕ → ArithmeticSequence) (a : ℕ → ModelPair),
      DilSpec.TransferAdmissible X H →
      (∀ᶠ j in atTop, OneBounded (f j) ∧ CoprimeMultiplicative (f j) ∧
        ¬ ModelSpec.ZeroOnPositive (f j) ∧ ModelSpec.IsMaximizer (f j) (X j) (a j)) →
      ∀ d : ℕ, 0 < d →
        Tendsto (fun j =>
          AtomSpec.localUniformity F (centered (f j) (X j) (a j))
            (X j / d) (H j / d) / ((X j / d) * (H j / d))) atTop (𝓝 0)

def remainderTransferStatement.{u,v} : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {k dim : ℕ} {M : FilteredNilmanifold N k}
    (B : AdaptedIntegralBasis M dim) (F : M.Quotient → ℂ),
    AtomSpec.IsFixedObservable B F →
    ∀ ε : ℝ, 0 < ε → ∃ X₀ H₀ : ℝ,
      ∀ (X H : ℝ) (f : ArithmeticSequence) (a : ModelPair),
        X₀ ≤ X → H₀ ≤ H → ShortAdmissible X H →
        OneBounded f → CoprimeMultiplicative f → ModelSpec.IsChoice f X a →
        AtomSpec.localUniformity F (ModelSpec.remainder f X a) X H / (X * H) < ε

def remainderLongSumsStatement : Prop :=
  ∃ κ : ℝ, 0 < κ ∧ ∀ A C D : ℝ, 1 ≤ A → 1 ≤ C → 1 ≤ D →
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℝ in atTop,
      ∀ (f : ArithmeticSequence) (a : ModelPair),
        OneBounded f → CoprimeMultiplicative f → ModelSpec.IsChoice f X a →
        DilSpec.LongTwistBound A C D κ K X (ModelSpec.remainder f X a)

end LocalUniformity.PowerSpec
