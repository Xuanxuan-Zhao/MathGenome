import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.EData
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Atoms

open Filter LocalUniformity
open scoped Topology

namespace ArithmeticShiftLaws.E1DyadicSpec

/-- Appendix E.1(i). A single fixed nilsequence test gives positive normalized
bias on the same extraction as the bounded-conductor completed twists. -/
def subsequenceStatement : Prop :=
  ∀ (s : ℕ), 2 ≤ s →
    ∀ (f : ℕ → CoreSpec.CompletePhase) (X H : ℕ → ℝ),
      Tendsto X atTop atTop → Tendsto H atTop atTop →
      (∀ᶠ j in atTop, H j ≤ X j) →
      ¬ Tendsto (fun j => EDataSpec.meanLocalGowers s
        (f j).toArithmeticSequence (X j) (H j)) atTop (𝓝 0) →
      ∃ (k : ℕ) (_ : k ≤ s - 1) (N : NilpotentLieGroup.{0, 0})
        (M : FilteredNilmanifold N k) (d : ℕ) (B : AdaptedIntegralBasis M d)
        (F : M.Quotient → ℂ),
        AtomSpec.IsFixedObservable B F ∧
        ∃ (η : ℝ), 0 < η ∧
        ∃ (ι : ℕ → ℕ), StrictMono ι ∧
        ∃ (Q : ℕ) (C D : ℝ), 0 < Q ∧ 0 < C ∧ 0 < D ∧
        ∃ (χ : ℕ → ModelCharacter) (τ : ℕ → ℝ),
          ∀ j, ShortAdmissible (X (ι j)) (H (ι j)) ∧
            η * (X (ι j) * H (ι j)) ≤
              AtomSpec.localUniformity F (f (ι j)).toArithmeticSequence (X (ι j)) (H (ι j)) ∧
            (χ j).character.conductor ≤ Q ∧
            |τ j| ≤ C * (X (ι j) / H (ι j)) ^ s ∧
            CharacterPhaseSpec.primeDistanceAt (X (ι j)) (fun n => f (ι j) n)
              (fun n => (CharacterPhaseSpec.characterStar (χ j).character *
                CharacterPhaseSpec.twist (τ j)) n) ≤ D

end ArithmeticShiftLaws.E1DyadicSpec
