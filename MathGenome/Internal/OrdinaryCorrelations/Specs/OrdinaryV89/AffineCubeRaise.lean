import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineCubeTransfer

namespace OrdinaryV89.AffineCubeRaiseSpec

open LocalUniformity.CubeSpec
open AffineCubeTransferSpec (translatedBlock)

universe u

/-- Positive-order Gowers norms increase with the order on a finite group. -/
def groupGowersMonotoneStatement : Prop :=
  ∀ {G : Type u} [Fintype G] [AddCommGroup G] (f : G → ℂ) {r j : ℕ},
    0 < r → r ≤ j → groupGowers r f ≤ groupGowers j f

/-- For a fixed top order, the transfer factors are bounded uniformly in the
length, the translation, and all positive orders up to that top order. -/
def transferFactorBoundsStatement : Prop :=
  ∀ j : ℕ, 0 < j → ∃ c : ℝ, 0 < c ∧
    ∀ (a : ℤ) {H r : ℕ}, 0 < H → 0 < r → r ≤ j →
      let I := translatedBlock a H
      let M := 10 * (j + 1) * H
      let t := ((intervalCubes r I).card / (M : ℝ) ^ (r + 1)) ^ ((2 ^ r : ℝ)⁻¹)
      c ≤ t ∧ t ≤ 1

/-- Raising the order on any translated block costs a constant depending
only on the higher order. -/
def intervalGowersRaiseStatement : Prop :=
  ∀ j : ℕ, 0 < j → ∃ C : ℝ, 0 < C ∧
    ∀ (a : ℤ) {H r : ℕ} (f : IntegerSequence), 0 < H → 0 < r → r ≤ j →
      intervalGowers r (translatedBlock a H) f ≤
        C * intervalGowers j (translatedBlock a H) f

end OrdinaryV89.AffineCubeRaiseSpec
