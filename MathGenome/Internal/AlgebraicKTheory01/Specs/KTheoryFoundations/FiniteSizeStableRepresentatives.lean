import Mathlib.Algebra.Group.Pointwise.Set.Basic
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.AbsoluteKOne
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.BassStableRange
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.ElementaryGroups

/-! Finite-size factorization and stable representatives in B07. -/

open scoped Pointwise

universe u

namespace KTheoryFoundations.Specs.FiniteSizeStableRepresentatives

open StableLinear (FiniteGL blockGL ofFinite)
open ElementaryGroups (FiniteElementarySubgroup)

def FiniteFactorization : Prop :=
  ∀ {R : Type u} [Ring R] {s n : ℕ}, 1 ≤ s →
    _root_.Specs.KTheoryFoundations.BassStableRange.bassStableRankValue R ≤ (s : ℕ∞) →
    ∀ h : s < n,
      Set.range (blockGL (R := R) h.le) * (FiniteElementarySubgroup R n : Set (FiniteGL R n)) =
        Set.univ

def StableRepresentatives : Prop :=
  ∀ {R : Type u} [Ring R] {s : ℕ}, 1 ≤ s →
    _root_.Specs.KTheoryFoundations.BassStableRange.bassStableRankValue R ≤ (s : ℕ∞) →
    Function.Surjective ((AbsoluteKOne.of (R := R)).comp (ofFinite s))

end KTheoryFoundations.Specs.FiniteSizeStableRepresentatives
