import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Intrinsic

/-! The dyadic grids used in the two midpoint constructions of C01.02. -/

namespace Specs.Geo05.DyadicGrids

universe u

def GridPropertyType :=
  ∀ {X : Type u} [MetricSpace X],
    X → X → ℝ → ((n : ℕ) → Fin (2 ^ n + 1) → X) → Prop

def gridPropertyValue : GridPropertyType.{u} :=
  fun x y L p =>
    (∀ n, p n 0 = x) ∧
    (∀ n, p n (Fin.last (2 ^ n)) = y) ∧
    (∀ n (i : Fin (2 ^ n + 1)),
      p (n + 1) ⟨2 * i.val, by
        rw [pow_succ]
        have := i.isLt
        omega⟩ = p n i) ∧
    (∀ n (i j : Fin (2 ^ n + 1)),
      dist (p n i) (p n j) ≤ L * |(i.val : ℝ) - (j.val : ℝ)| / (2 : ℝ) ^ n)

def Approximate : Prop :=
  ∀ {X : Type u} [MetricSpace X] {x y : X} {L : ℝ},
    Intrinsic.hasApproximateMidpointsValue X → 0 ≤ L → dist x y < L →
    ∃ p : (n : ℕ) → Fin (2 ^ n + 1) → X, gridPropertyValue x y L p ∧
      ∀ n i (hi : i < 2 ^ n),
        dist (p n ⟨i, by omega⟩) (p n ⟨i + 1, by omega⟩) < L / (2 : ℝ) ^ n

def Exact : Prop :=
  ∀ {X : Type u} [MetricSpace X] {x y : X} {L : ℝ},
    Intrinsic.hasExactMidpointsValue X → 0 ≤ L → dist x y ≤ L →
    ∃ p : (n : ℕ) → Fin (2 ^ n + 1) → X, gridPropertyValue x y L p

end Specs.Geo05.DyadicGrids
