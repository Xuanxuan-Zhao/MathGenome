import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Path

open unitInterval

namespace Geo05

/-- The time of the (i)-th point of the level-(n) dyadic grid. -/
noncomputable def dyadicTime (n : ℕ) (i : Fin (2 ^ n + 1)) : I :=
  ⟨(i.val : ℝ) / (2 : ℝ) ^ n, by
    have hi : i.val ≤ 2 ^ n := Nat.lt_succ_iff.mp i.isLt
    have hi' : (i.val : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast hi
    exact ⟨div_nonneg (Nat.cast_nonneg _) (by positivity),
      (div_le_one (by positivity)).mpr hi'⟩⟩

end Geo05

namespace Specs.Geo05

open _root_.Geo05

/-- Coherent dyadic grids with a common distance bound extend to a path
in a complete metric space, preserving every prescribed grid value. -/
def dyadicPathExtension : Prop :=
  ∀ {X : Type*} [MetricSpace X] [CompleteSpace X] (x y : X)
    (L : ℝ) (hL : 0 ≤ L) (p : ∀ n : ℕ, Fin (2 ^ n + 1) → X),
    (∀ n, p n 0 = x) →
    (∀ n, p n (Fin.last (2 ^ n)) = y) →
    (∀ n (i : Fin (2 ^ n + 1)),
      p (n + 1) ⟨2 * i.val, by
        have hi := i.isLt
        rw [pow_succ]
        omega⟩ = p n i) →
    (∀ n (i j : Fin (2 ^ n + 1)),
      dist (p n i) (p n j) ≤ L * |(i.val : ℝ) - (j.val : ℝ)| / (2 : ℝ) ^ n) →
    ∃ γ : Path x y, LipschitzWith ⟨L, hL⟩ γ ∧
      ∀ n i, γ (dyadicTime n i) = p n i

end Specs.Geo05
