import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvCommonModel

namespace LocalUniformity.RealizeSpec

open InvRankDataSpec InvCommonModelSpec InvSizeSpec

universe u v

/-- The post-reduction correlation with its shifts and fixed test exposed. -/
def PostReductionOn {t : ℕ} (A : ℝ) (C N : ℕ) (f : IntegerSequence)
    (H : Finset ℕ) (φ : ShiftTest.{u,v} t) : Prop :=
  OneBoundedOnSegment N f ∧ H ⊆ initialSegment N ∧ Dense A C H.card N ∧
  φ.IsControlled A C ∧
  ∀ h ∈ H, ∃ B : Nilsequence.{u,v} (t - 1), B.IsControlled A C ∧
    LargeMean A C (finiteAverage (initialSegment N) fun n =>
      derivative N f h n * φ.eval h n * B.eval n)

def rankStepStatement.{a,b} : Prop :=
  ∀ t C : ℕ, 1 ≤ t → ∃ D length : ℕ,
    ∀ (A : ℝ) (N l : ℕ) (f : IntegerSequence) (H : Finset ℕ) (φ : ShiftTest.{a,b} t),
      2 ≤ A → LongEnough A length N → 1 ≤ l → l ≤ t →
      RankCorrelationOn A C N l f H φ →
      ∃ (K : Finset ℕ) (ψ : ShiftTest.{a,b} t),
        K ⊆ H ∧ ψ.ambientDegree ≤ max φ.ambientDegree (t + 1) ∧
        RankCorrelationOn A D N (l - 1) f K ψ

def postReductionStatement.{a,b} : Prop :=
  ∀ t C : ℕ, 1 ≤ t → ∃ D length : ℕ,
    ∀ (A : ℝ) (N : ℕ) (f : IntegerSequence) (H : Finset ℕ) (φ : ShiftTest.{a,b} t),
      2 ≤ A → LongEnough A length N → RankCorrelationOn A C N t f H φ →
      ∃ (K : Finset ℕ) (ψ : ShiftTest.{a,b} t),
        K ⊆ H ∧ ψ.ambientDegree ≤ max φ.ambientDegree (t + 1) ∧
        PostReductionOn A D N f K ψ

/-- The structural bounds used in the inverse induction follow from the
constant initial test, before any lengths or quantitative budgets vary. -/
def postReductionFromConstantStatement : Prop :=
  ∀ t C : ℕ, 1 ≤ t → ∃ D length : ℕ,
    ∀ (A : ℝ) (N : ℕ) (f : IntegerSequence) (H : Finset ℕ) (φ : ShiftTest.{0,0} t),
      2 ≤ A → LongEnough A length N → RankCorrelationOn A C N t f H φ →
      (∀ h n : ℤ, φ.eval h n = 1) →
      ∃ (K : Finset ℕ) (ψ : ShiftTest.{0,0} t),
        K ⊆ H ∧ ψ.ambientDegree ≤ t + 1 ∧ ψ.group.lowerCentral (t + 2) = ⊥ ∧
        PostReductionOn A D N f K ψ

end LocalUniformity.RealizeSpec
