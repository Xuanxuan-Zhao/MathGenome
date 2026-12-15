import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.FormsDefs
import Mathlib.Data.Int.ModEq

open scoped BigOperators Topology
open Filter

namespace OrdinaryV89.MomentSingletonSpec

/-- A positive modulus can be chosen using only the original forms. -/
def modulusExistsStatement : Prop :=
  ∀ {k : ℕ} (L : Fin k → AffineForm),
    ∃ d : ℕ, 0 < d ∧ ∀ i j, |(L i).ratio - (L j).ratio| < (d : ℚ)

/-- Shifting forms within one residue class preserves separation of their
ratios, except when both the shift and the original form agree. -/
def shiftedRatioInjectiveStatement : Prop :=
  ∀ {k : ℕ} (L : Fin k → AffineForm),
    Function.Injective (fun i => (L i).ratio) →
    ∀ (d : ℕ), (∀ i j, |(L i).ratio - (L j).ratio| < (d : ℚ)) →
    ∀ (s t : ℤ) (i j : Fin k), s ≡ t [ZMOD (d : ℤ)] →
      (L i).ratio + (s : ℚ) = (L j).ratio + (t : ℚ) → s = t ∧ i = j

/-- The contribution of a tuple with a singleton shift to the high moment
has vanishing ordinary mean. Integer shifts include the block shifts in the
paper, and all affine evaluations use the shared zero convention. -/
def momentSingletonStatement : Prop :=
  ∀ {b : ArithmeticSequence}, E b →
    ∀ {k r : ℕ} (F : MixedAffineFamily b k), 0 < r →
      ∀ (d : ℕ), 0 < d → (∀ i j, |(F.forms i).ratio - (F.forms j).ratio| < (d : ℚ)) →
      ∀ t : Fin r ⊕ Fin r → ℤ,
        (∀ p q, t p ≡ t q [ZMOD (d : ℤ)]) →
        (∃ p, ∀ q, t q = t p → q = p) →
        Tendsto (fun X : ℝ => prefixAverage X (fun n =>
          (∏ p : Fin r, affineProduct F.forms F.factors ((n : ℤ) + t (.inl p))) *
          (∏ p : Fin r, star (affineProduct F.forms F.factors ((n : ℤ) + t (.inr p))))))
          atTop (𝓝 (0 : ℂ))

end OrdinaryV89.MomentSingletonSpec
