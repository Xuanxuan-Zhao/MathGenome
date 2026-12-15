import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.Ultralimit
import Mathlib.Data.Nat.Find
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Filter
open scoped Topology

namespace Geo05

universe u

variable {X : ℕ → Type u} [∀ i, MetricSpace (X i)] {o : ∀ i, X i}

/-- Bound the distance along a finite chain by the difference of its geometric tails. -/
private theorem dist_le_dyadic_tail_sub {M : Type*} [PseudoMetricSpace M] (a : ℕ → M)
    {j k : ℕ} (hjk : j ≤ k)
    (h : ∀ l : ℕ, l < k → dist (a l) (a (l + 1)) ≤ (1 / 2 : ℝ) ^ l) :
    dist (a k) (a j) ≤ 2 * (1 / 2 : ℝ) ^ j - 2 * (1 / 2 : ℝ) ^ k := by
  induction hjk with
  | refl => simp
  | @step k hjk ih =>
    have hprev := ih (fun l hl => h l (Nat.lt_succ_of_lt hl))
    have hlast := h k (Nat.lt_succ_self k)
    calc
      dist (a (k + 1)) (a j) ≤ dist (a (k + 1)) (a k) + dist (a k) (a j) :=
        dist_triangle _ _ _
      _ ≤ (1 / 2 : ℝ) ^ k + (2 * (1 / 2 : ℝ) ^ j - 2 * (1 / 2 : ℝ) ^ k) := by
        rw [dist_comm (a (k + 1)) (a k)]
        exact add_le_add hlast hprev
      _ = 2 * (1 / 2 : ℝ) ^ j - 2 * (1 / 2 : ℝ) ^ (k + 1) := by
        rw [pow_succ]
        ring

/-- Diagonalize along a free ultrafilter, using the last good index at each coordinate.
The positive index in the source corresponds to the Lean index plus one. -/
theorem existsUltraDiagonal (ω : Ultrafilter ℕ) (hω : FreeUltrafilter ω)
    (x : ℕ → AdmissibleSequence X o)
    (hx : ∀ j : ℕ, ultraDist ω (x j) (x (j + 1)) ≤ (1 / 2 : ℝ) ^ (j + 1)) :
    ∃ y : AdmissibleSequence X o,
      (∀ i, dist (y.val i) ((x 0).val i) ≤ 2) ∧
      ∀ j : ℕ, ultraDist ω y (x j) ≤ 2 * (1 / 2 : ℝ) ^ j := by
  classical
  let good (i k : ℕ) : Prop :=
    ∀ l : ℕ, l < k → dist ((x l).val i) ((x (l + 1)).val i) ≤ (1 / 2 : ℝ) ^ l
  let k (i : ℕ) := Nat.findGreatest (good i) i
  have hk (i : ℕ) : good i (k i) :=
    Nat.findGreatest_spec (m := 0) (Nat.zero_le i) (fun l hl => (Nat.not_lt_zero l hl).elim)
  have hstep (l : ℕ) :
      ∀ᶠ i in ω.toFilter, dist ((x l).val i) ((x (l + 1)).val i) ≤ (1 / 2 : ℝ) ^ l := by
    have hlt : ultraDist ω (x l) (x (l + 1)) < (1 / 2 : ℝ) ^ l := by
      refine (hx l).trans_lt ?_
      rw [pow_succ]
      have hpos : 0 < (1 / 2 : ℝ) ^ l := pow_pos (by norm_num) _
      linarith
    exact ((tendstoUltraDist ω (x l) (x (l + 1))).eventually_lt_const hlt).mono
      (fun _ h => h.le)
  have hω' : ω.toFilter ≤ atTop := hω.trans_eq Nat.cofinite_eq_atTop
  have hlarge (j : ℕ) : ∀ᶠ i in ω.toFilter, j ≤ k i := by
    have hgood : ∀ᶠ i in ω.toFilter, ∀ l ∈ Finset.range j,
        dist ((x l).val i) ((x (l + 1)).val i) ≤ (1 / 2 : ℝ) ^ l :=
      (eventually_all_finset _).2 (fun l _ => hstep l)
    filter_upwards [hω' (eventually_ge_atTop j), hgood] with i hi hgood
    exact Nat.le_findGreatest hi (fun l hl => hgood l (Finset.mem_range.2 hl))
  have hcoord (i j : ℕ) (hjk : j ≤ k i) :
      dist ((x (k i)).val i) ((x j).val i) ≤ 2 * (1 / 2 : ℝ) ^ j := by
    refine (dist_le_dyadic_tail_sub (fun l => (x l).val i) hjk (hk i)).trans ?_
    exact sub_le_self _ (mul_nonneg (by norm_num) (pow_nonneg (by norm_num) _))
  have hzero (i : ℕ) : dist ((x (k i)).val i) ((x 0).val i) ≤ 2 := by
    simpa using hcoord i 0 (Nat.zero_le _)
  let y : AdmissibleSequence X o := ⟨fun i => (x (k i)).val i, by
    obtain ⟨B, hB⟩ := (x 0).property
    exact ⟨2 + B, fun i => (dist_triangle _ ((x 0).val i) _).trans
      (add_le_add (hzero i) (hB i))⟩⟩
  refine ⟨y, hzero, fun j => ?_⟩
  exact le_of_tendsto (tendstoUltraDist ω y (x j)) ((hlarge j).mono fun i hi => hcoord i j hi)

/-- A sequence of classes with dyadically bounded successive distances has a class
within the corresponding geometric tail of each term. -/
theorem existsUltralimitDiagonal (ω : Ultrafilter ℕ) (hω : FreeUltrafilter ω)
    (x : ℕ → Ultralimit ω X o)
    (hx : ∀ j : ℕ, dist (x j) (x (j + 1)) ≤ (1 / 2 : ℝ) ^ (j + 1)) :
    ∃ y : Ultralimit ω X o, ∀ j : ℕ, dist y (x j) ≤ 2 * (1 / 2 : ℝ) ^ j := by
  have hrep (j : ℕ) : ∃ a : AdmissibleSequence X o, ultralimitMk ω a = x j :=
    ultralimitMkSurjective o ω (x j)
  choose a ha using hrep
  have hstep (j : ℕ) : ultraDist ω (a j) (a (j + 1)) ≤ (1 / 2 : ℝ) ^ (j + 1) := by
    rw [← ultralimitDistMk, ha, ha]
    exact hx j
  obtain ⟨y, _, hy⟩ := existsUltraDiagonal ω hω a hstep
  refine ⟨ultralimitMk ω y, fun j => ?_⟩
  rw [← ha j, ultralimitDistMk]
  exact hy j

end Geo05
