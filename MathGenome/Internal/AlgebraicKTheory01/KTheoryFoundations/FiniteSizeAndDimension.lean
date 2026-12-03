import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.BassDimensionBound
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.FiniteSizeStableRepresentatives

/-! Finite-size factorization and stable `K₁` representatives at the Bass bound. -/

open scoped Pointwise

universe u

namespace KTheoryFoundations

/-- Above the size bound, invertible matrices factor as a padded size-`s` matrix
times an elementary matrix. Every stable `K₁` class has a size-`s` representative. -/
theorem finiteSize_of_bassStableRank_le {R : Type u} [Ring R] {s : ℕ}
    (hs : 1 ≤ s) (hr : bassStableRank R ≤ (s : ℕ∞)) :
    (∀ {n : ℕ} (h : s < n),
      Set.range (blockGL (R := R) h.le) * (FiniteElementarySubgroup R n : Set (FiniteGL R n)) =
        Set.univ) ∧
    Function.Surjective ((KOne.of (R := R)).comp (StableGL.ofFinite s)) :=
  ⟨fun h => finiteGL_eq_blockGL_mul_elementary hs hr h,
    KOne.ofFinite_surjective_of_bassStableRank_le hs hr⟩

/-- For a commutative Noetherian ring of dimension at most `d`, both finite-size
conclusions hold with `s = d + 1`. -/
theorem finiteSize_of_ringKrullDim_le (R : Type u) [CommRing R] [IsNoetherianRing R]
    (d : ℕ) (hd : ringKrullDim R ≤ (d : WithBot ℕ∞)) :
    bassStableRank R ≤ ((d + 1 : ℕ) : ℕ∞) ∧
    (∀ {n : ℕ} (h : d + 1 < n),
      Set.range (blockGL (R := R) h.le) * (FiniteElementarySubgroup R n : Set (FiniteGL R n)) =
        Set.univ) ∧
    Function.Surjective ((KOne.of (R := R)).comp (StableGL.ofFinite (d + 1))) := by
  have hr : bassStableRank R ≤ ((d + 1 : ℕ) : ℕ∞) :=
    bassStableRank_le_iff.mpr (bassStableRange_of_ringKrullDim_le R d hd)
  exact ⟨hr, finiteSize_of_bassStableRank_le (Nat.succ_le_succ (Nat.zero_le d)) hr⟩

end KTheoryFoundations
