import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.BassDimensionBound
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.FiniteSizeStableRepresentatives

/-! The finite-size and dimension conclusions of B07. -/

open scoped Pointwise

universe u

namespace KTheoryFoundations.Specs.FiniteSizeAndDimension

open StableLinear (FiniteGL blockGL ofFinite)
open ElementaryGroups (FiniteElementarySubgroup)
open _root_.Specs.KTheoryFoundations.BassStableRange (bassStableRankValue)

def FiniteSize : Prop :=
  ∀ {R : Type u} [Ring R] {s : ℕ}, 1 ≤ s → bassStableRankValue R ≤ (s : ℕ∞) →
    (∀ {n : ℕ} (h : s < n),
      Set.range (blockGL (R := R) h.le) * (FiniteElementarySubgroup R n : Set (FiniteGL R n)) =
        Set.univ) ∧
    Function.Surjective ((AbsoluteKOne.of (R := R)).comp (ofFinite s))

def Dimension : Prop :=
  ∀ (R : Type u) [CommRing R] [IsNoetherianRing R] (d : ℕ),
    ringKrullDim R ≤ (d : WithBot ℕ∞) →
    bassStableRankValue R ≤ ((d + 1 : ℕ) : ℕ∞) ∧
    (∀ {n : ℕ} (h : d + 1 < n),
      Set.range (blockGL (R := R) h.le) * (FiniteElementarySubgroup R n : Set (FiniteGL R n)) =
        Set.univ) ∧
    Function.Surjective ((AbsoluteKOne.of (R := R)).comp (ofFinite (d + 1)))

end KTheoryFoundations.Specs.FiniteSizeAndDimension
