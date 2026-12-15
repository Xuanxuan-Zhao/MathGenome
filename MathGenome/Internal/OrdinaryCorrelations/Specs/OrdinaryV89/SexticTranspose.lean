import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticSieveDefs

namespace OrdinaryV89.SexticTranspose.Spec

open LocalUniformity.Eisenstein
open SexticSieveDefs.Spec

/-- The squared operator norm is the least nonnegative coefficient in the
mean-square inequality for the same rows and columns. -/
def extremalStatement : Prop :=
  ∀ (S : Set (Ideal Integer)) (A B C : ℝ), 0 ≤ C →
    (sieveNormValue S A B ≤ C ↔
      ∀ z : columnsValue S B → ℂ,
        (∑ᶠ m : columnsValue S A, ‖∑ᶠ b : columnsValue S B, matrixValue S A B m b * z b‖ ^ 2)
        ≤ C * ∑ᶠ b : columnsValue S B, ‖z b‖ ^ 2)

/-- Increasing either cutoff can only increase the squared operator norm. -/
def monotonicityStatement : Prop :=
  ∀ (S : Set (Ideal Integer)) (A A' B B' : ℝ), A ≤ A' → B ≤ B' →
    sieveNormValue S A B ≤ sieveNormValue S A' B'

/-- Reciprocity gives a cutoff-uniform comparison with the reversed sieve. -/
def transposeStatement : Prop :=
  ∀ (S : Set (Ideal Integer)), ValidExclusions ∅ S →
    ∃ C : ℝ, 0 < C ∧ ∀ A B : ℝ, 1 ≤ A → 1 ≤ B →
      sieveNormValue S A B ≤ C * sieveNormValue S B A

end OrdinaryV89.SexticTranspose.Spec
