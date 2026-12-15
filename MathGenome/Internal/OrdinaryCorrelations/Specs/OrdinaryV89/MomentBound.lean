import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.MomentSingleton
import Mathlib.Order.LiminfLimsup

open scoped BigOperators
open Filter

namespace OrdinaryV89.MomentBoundSpec

/-- The ordinary (2r)-th moment of a fixed one-bounded word on one residue
class of block shifts, normalized by the full block length. -/
def momentBoundStatement : Prop :=
  ∀ {b : ArithmeticSequence}, E b →
    ∀ {k m r : ℕ} (F : MixedAffineFamily b k), 0 < r → r ≤ m →
      ∀ (d : ℕ), 0 < d → (∀ i j, |(F.forms i).ratio - (F.forms j).ratio| < (d : ℚ)) →
      ∀ (A : Finset (BlockIndex m)),
        (∀ s ∈ A, ∀ t ∈ A, (s.val : ℤ) ≡ (t.val : ℤ) [ZMOD (d : ℤ)]) →
      ∀ (w : BlockIndex m → ℂ), (∀ t, ‖w t‖ ≤ 1) →
        limsup (fun N : ℕ => (∑ n ∈ prefixIndices (N : ℝ),
          ‖(∑ t ∈ A, affineProduct F.forms F.factors ((n : ℤ) + (t.val : ℤ)) *
            w t) / (m : ℂ)‖ ^ (2 * r)) / (N : ℝ)) atTop ≤
          (2 * Real.exp 1 * (r : ℝ) / (m : ℝ)) ^ r

end OrdinaryV89.MomentBoundSpec
