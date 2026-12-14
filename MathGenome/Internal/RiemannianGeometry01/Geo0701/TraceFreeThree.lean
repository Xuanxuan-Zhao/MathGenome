import MathGenome.Internal.RiemannianGeometry01.Geo0701.MetricContractions
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.TraceFreeThree
import Mathlib.LinearAlgebra.Multilinear.Basis
import Mathlib.Tactic.Linarith

namespace Geo0701.TraceFreeThree

open LinearMap (BilinForm)
open MetricTensorAlgebra MetricContractions
open scoped BigOperators

/-- A totally trace-free algebraic curvature tensor in dimension three is zero. -/
theorem eq_zero_of_totallyTraceFree {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (g : BilinForm ℝ V) (hg : g.Nondegenerate) (hs : g.IsSymm)
    (hdim : Module.finrank ℝ V = 3) (L : CovariantFour V) (hL : IsAlgebraicCurvature L)
    (htrace : IsTotallyTraceFree g hg L) : L = 0 := by
  obtain ⟨b₀, ε₀, hε₀, hb₀⟩ := exists_signedOrthonormalBasis g hg hs
  let e := finCongr hdim
  let b := b₀.reindex e
  let ε : Fin 3 → ℝ := ε₀ ∘ e.symm
  have hε : ∀ i, ε i = 1 ∨ ε i = -1 := fun i => hε₀ (e.symm i)
  have hb (i j : Fin 3) : g (b i) (b j) = if i = j then ε i else 0 := by
    simpa [b, ε, Module.Basis.reindex_apply] using hb₀ (e.symm i) (e.symm j)
  let R (i j k l : Fin 3) := L ![b i, b j, b k, b l]
  have swapFirst (i j k l : Fin 3) : R j i k l = -R i j k l :=
    hL.1 (b i) (b j) (b k) (b l)
  have swapLast (i j k l : Fin 3) : R i j l k = -R i j k l :=
    hL.2.1 (b i) (b j) (b k) (b l)
  have firstRepeat (i k l : Fin 3) : R i i k l = 0 :=
    CharZero.neg_eq_self_iff.mp (swapFirst i i k l).symm
  have lastRepeat (i j k : Fin 3) : R i j k k = 0 :=
    CharZero.neg_eq_self_iff.mp (swapLast i j k k).symm
  have sign_ne_zero (i : Fin 3) : ε i ≠ 0 := by
    rcases hε i with h | h <;> simp [h]
  have contraction (j l : Fin 3) : ∑ i, ε i * R i j i l = 0 := by
    calc
      _ = ricci g hg L (b j) (b l) :=
        (ricci_eq_sum_signed g hg b ε hε hb L (b j) (b l)).symm
      _ = 0 := by
        have hz : ricci g hg L = 0 := htrace ricciSlots
        rw [hz]
        rfl

  -- An off-diagonal contraction has at most one nonzero summand.
  have mixed_zero (i j l : Fin 3) (hjl : j ≠ l) : R i j i l = 0 := by
    by_cases hij : i = j
    · subst j
      exact firstRepeat i i l
    by_cases hil : i = l
    · subst l
      exact lastRepeat i j i
    have isolate : (∑ k : Fin 3, ε k * R k j k l) = ε i * R i j i l := by
      apply Finset.sum_eq_single i
      · intro k _ hki
        have hk : k = j ∨ k = l := by omega
        rcases hk with rfl | rfl
        · rw [firstRepeat, mul_zero]
        · rw [lastRepeat, mul_zero]
      · simp
    exact (mul_eq_zero.mp (isolate.symm.trans (contraction j l))).resolve_left (sign_ne_zero i)

  -- The diagonal contractions are the pairwise sums of weighted sectional entries.
  let K (i j : Fin 3) := ε i * ε j * R i j i j
  have K_swap (i j : Fin 3) : K j i = K i j := by
    dsimp only [K]
    rw [swapFirst i j j i, swapLast i j i j, neg_neg, mul_comm (ε j) (ε i)]
  have K_self (i : Fin 3) : K i i = 0 := by simp [K, firstRepeat]
  have weighted (j : Fin 3) : ∑ i, K i j = 0 := by
    calc
      _ = (∑ i, ε i * R i j i j) * ε j := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        exact mul_right_comm (ε i) (ε j) (R i j i j)
      _ = 0 := by rw [contraction, zero_mul]
  have h0 : K 0 1 + K 0 2 = 0 := by
    simpa only [Fin.sum_univ_three, K_self, zero_add, K_swap 0 1, K_swap 0 2] using weighted 0
  have h1 : K 0 1 + K 1 2 = 0 := by
    simpa only [Fin.sum_univ_three, K_self, add_zero, K_swap 1 2] using weighted 1
  have h2 : K 0 2 + K 1 2 = 0 := by
    simpa only [Fin.sum_univ_three, K_self, add_zero] using weighted 2
  have h01 : K 0 1 = 0 := by linarith only [h0, h1, h2]
  have h02 : K 0 2 = 0 := by linarith only [h0, h1, h2]
  have h12 : K 1 2 = 0 := by linarith only [h0, h1, h2]
  have K_zero (i j : Fin 3) : K i j = 0 := by
    fin_cases i <;> fin_cases j
    · exact K_self 0
    · exact h01
    · exact h02
    · exact (K_swap 0 1).trans h01
    · exact K_self 1
    · exact h12
    · exact (K_swap 0 2).trans h02
    · exact (K_swap 1 2).trans h12
    · exact K_self 2

  have repeated (i j l : Fin 3) : R i j i l = 0 := by
    by_cases hjl : j = l
    · subst l
      exact (mul_eq_zero.mp (K_zero i j)).resolve_left
        (mul_ne_zero (sign_ne_zero i) (sign_ne_zero j))
    · exact mixed_zero i j l hjl
  have component_zero (i j k l : Fin 3) : R i j k l = 0 := by
    by_cases hij : i = j
    · subst j
      exact firstRepeat i k l
    by_cases hkl : k = l
    · subst l
      exact lastRepeat i j k
    -- Two pairs of distinct indices in a three-element set share an index.
    have common : i = k ∨ i = l ∨ j = k ∨ j = l := by omega
    rcases common with rfl | rfl | rfl | rfl
    · exact repeated i j l
    · rw [swapLast i j i k, repeated, neg_zero]
    · rw [swapFirst j i j l, repeated, neg_zero]
    · rw [swapFirst j i k j, swapLast j i j k, repeated, neg_zero, neg_zero]

  apply Module.Basis.ext_multilinear (fun _ : Fin 4 => b)
  intro v
  have hv : (fun a => b (v a)) = (![b (v 0), b (v 1), b (v 2), b (v 3)] : Fin 4 → V) := by
    funext a
    fin_cases a <;> rfl
  rw [hv]
  exact component_zero (v 0) (v 1) (v 2) (v 3)

end Geo0701.TraceFreeThree
