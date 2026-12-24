import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Max

noncomputable section

open Function

namespace YeChenExp

/-- The negative logarithm of the modulus at time `j`. -/
def orbitLogModulus (c : ℂ) (j : ℕ) (x : ℂ) : ℝ :=
  -Real.log ‖(f c)^[j] x‖

/-- The maximum of zero and the negative log moduli at times before `n`. -/
def priorLogMax (c : ℂ) (n : ℕ) (x : ℂ) : ℝ :=
  (insert 0 ((Finset.range n).image fun j => orbitLogModulus c j x)).max'
    (Finset.insert_nonempty _ _)

/-- The increase in the negative log modulus relative to the previous maximum. -/
def recordGap (c : ℂ) (n : ℕ) (x : ℂ) : ℝ :=
  orbitLogModulus c n x - priorLogMax c n x

private def priorModuli (c : ℂ) (n : ℕ) (x : ℂ) : Finset ℝ :=
  insert 1 ((Finset.range n).image fun j => ‖(f c)^[j] x‖)

private theorem priorModuli_nonempty (c : ℂ) (n : ℕ) (x : ℂ) :
    (priorModuli c n x).Nonempty :=
  Finset.insert_nonempty _ _

/-- The minimum of one and the moduli at times before `n`. -/
def cappedOrbitMin (c : ℂ) (n : ℕ) (x : ℂ) : ℝ :=
  (priorModuli c n x).min' (priorModuli_nonempty c n x)

private theorem mem_priorModuli {c : ℂ} {n : ℕ} {x : ℂ} {r : ℝ} :
    r ∈ priorModuli c n x ↔ r = 1 ∨ ∃ j < n, ‖(f c)^[j] x‖ = r := by
  simp [priorModuli]

private theorem orbitNorm_pos {c x : ℂ} (hc : c ≠ 0) (hx : x ≠ 0) (j : ℕ) :
    0 < ‖(f c)^[j] x‖ := by
  apply norm_pos_iff.mpr
  cases j with
  | zero => exact hx
  | succ j =>
    rw [iterate_succ_apply', f]
    exact mul_ne_zero hc (Complex.exp_ne_zero _)

private theorem priorModulus_pos {c x : ℂ} {n : ℕ} {r : ℝ}
    (hc : c ≠ 0) (hx : x ≠ 0) (hr : r ∈ priorModuli c n x) : 0 < r := by
  rcases mem_priorModuli.mp hr with rfl | ⟨j, _, rfl⟩
  · exact zero_lt_one
  · exact orbitNorm_pos hc hx j

private theorem cappedOrbitMin_mem (c : ℂ) (n : ℕ) (x : ℂ) :
    cappedOrbitMin c n x ∈ priorModuli c n x :=
  Finset.min'_mem _ _

private theorem priorLogMax_eq_neg_log (c : ℂ) (n : ℕ) (x : ℂ)
    (hc : c ≠ 0) (hx : x ≠ 0) :
    priorLogMax c n x = -Real.log (cappedOrbitMin c n x) := by
  have hmem (u : ℝ) :
      u ∈ insert 0 ((Finset.range n).image fun j => orbitLogModulus c j x) ↔
        ∃ r ∈ priorModuli c n x, -Real.log r = u := by
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_range, mem_priorModuli]
    constructor
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · exact ⟨1, Or.inl rfl, by simp⟩
      · exact ⟨_, Or.inr ⟨j, hj, rfl⟩, rfl⟩
    · rintro ⟨r, rfl | ⟨j, hj, rfl⟩, rfl⟩
      · exact Or.inl (by simp)
      · exact Or.inr ⟨j, hj, rfl⟩
  rw [priorLogMax, Finset.max'_eq_iff]
  constructor
  · exact (hmem _).mpr ⟨_, cappedOrbitMin_mem c n x, rfl⟩
  · intro u hu
    obtain ⟨r, hr, rfl⟩ := (hmem u).mp hu
    exact neg_le_neg (Real.log_le_log
      (priorModulus_pos hc hx (cappedOrbitMin_mem c n x)) (Finset.min'_le _ r hr))

/-- The gap is the logarithm of the capped previous minimum divided by the new modulus. -/
theorem recordGap_eq_log_ratio (c : ℂ) (n : ℕ) (x : ℂ) (hc : c ≠ 0) (hx : x ≠ 0)
    (_hn : 1 ≤ n) :
    recordGap c n x = Real.log (cappedOrbitMin c n x / ‖(f c)^[n] x‖) := by
  have hm := priorModulus_pos hc hx (cappedOrbitMin_mem c n x)
  rw [recordGap, priorLogMax_eq_neg_log c n x hc hx, orbitLogModulus,
    Real.log_div (ne_of_gt hm) (ne_of_gt (orbitNorm_pos hc hx n)), sub_neg_eq_add,
    neg_add_eq_sub]

/-- A positive gap is equivalent to a new strict minimum of the modulus below one. -/
theorem recordGap_pos_iff (c : ℂ) (n : ℕ) (x : ℂ) (hc : c ≠ 0) (hx : x ≠ 0)
    (hn : 1 ≤ n) :
    0 < recordGap c n x ↔
      ‖(f c)^[n] x‖ < 1 ∧ ∀ j < n, ‖(f c)^[n] x‖ < ‖(f c)^[j] x‖ := by
  have hm := priorModulus_pos hc hx (cappedOrbitMin_mem c n x)
  have hnorm := orbitNorm_pos hc hx n
  rw [recordGap_eq_log_ratio c n x hc hx hn, Real.log_pos_iff (div_nonneg hm.le hnorm.le),
    one_lt_div hnorm, cappedOrbitMin, Finset.lt_min'_iff]
  constructor
  · intro h
    exact ⟨h _ (mem_priorModuli.mpr (Or.inl rfl)),
      fun j hj => h _ (mem_priorModuli.mpr (Or.inr ⟨j, hj, rfl⟩))⟩
  · rintro ⟨hOne, hEarlier⟩ r hr
    rcases mem_priorModuli.mp hr with rfl | ⟨j, hj, rfl⟩
    · exact hOne
    · exact hEarlier j hj

end YeChenExp
