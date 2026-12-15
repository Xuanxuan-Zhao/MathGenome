import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.DyadicPaths
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

namespace Geo05

open unitInterval Set
open scoped NNReal

private def doubleIndex (n : ℕ) (i : Fin (2 ^ n + 1)) : Fin (2 ^ (n + 1) + 1) :=
  ⟨2 * i.val, by
    have hi := i.isLt
    rw [pow_succ]
    omega⟩

private theorem dyadicTime_double (n : ℕ) (i : Fin (2 ^ n + 1)) :
    dyadicTime (n + 1) (doubleIndex n i) = dyadicTime n i := by
  apply Subtype.ext
  change ((2 * i.val : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1) = (i.val : ℝ) / (2 : ℝ) ^ n
  rw [Nat.cast_mul, Nat.cast_ofNat, pow_succ]
  field_simp

private theorem dyadicTime_zero (n : ℕ) : dyadicTime n 0 = 0 := by
  apply Subtype.ext
  simp [dyadicTime]

private theorem dyadicTime_last (n : ℕ) : dyadicTime n (Fin.last (2 ^ n)) = 1 := by
  apply Subtype.ext
  change ((2 ^ n : ℕ) : ℝ) / (2 : ℝ) ^ n = 1
  rw [Nat.cast_pow, Nat.cast_ofNat, div_self (by positivity)]

private theorem dist_dyadicTime (n : ℕ) (i j : Fin (2 ^ n + 1)) :
    dist (dyadicTime n i) (dyadicTime n j) =
      |(i.val : ℝ) - (j.val : ℝ)| / (2 : ℝ) ^ n := by
  change |(i.val : ℝ) / (2 : ℝ) ^ n - (j.val : ℝ) / (2 : ℝ) ^ n| = _
  have hpos : 0 < (2 : ℝ) ^ n := by positivity
  rw [div_sub_div_same, abs_div, abs_of_pos hpos]

private theorem denseRange_dyadicTime :
    DenseRange (fun a : (Σ n : ℕ, Fin (2 ^ n + 1)) => dyadicTime a.1 a.2) := by
  apply Metric.dense_iff.mpr
  intro t ε hε
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (show (1 / 2 : ℝ) < 1 by norm_num)
  have hmesh : 1 / (2 : ℝ) ^ n < ε := by simpa only [div_pow, one_pow] using hn
  let a : ℝ := (t : ℝ) * (2 : ℝ) ^ n
  have ha : 0 ≤ a := mul_nonneg t.2.1 (by positivity)
  have hle : a ≤ (2 : ℝ) ^ n := mul_le_of_le_one_left (by positivity) t.2.2
  have hi : ⌊a⌋₊ ≤ 2 ^ n := by
    apply Nat.floor_le_of_le
    exact_mod_cast hle
  let i : Fin (2 ^ n + 1) := ⟨⌊a⌋₊, Nat.lt_succ_of_le hi⟩
  refine ⟨dyadicTime n i, ?_, ⟨⟨n, i⟩, rfl⟩⟩
  change |(⌊a⌋₊ : ℝ) / (2 : ℝ) ^ n - (t : ℝ)| < ε
  have hfloor : (⌊a⌋₊ : ℝ) / (2 : ℝ) ^ n ≤ (t : ℝ) :=
    (div_le_iff₀ (by positivity)).mpr (Nat.floor_le ha)
  have herr : (t : ℝ) - (⌊a⌋₊ : ℝ) / (2 : ℝ) ^ n < 1 / (2 : ℝ) ^ n := by
    rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ (by positivity)]
    simpa only [add_comm] using Nat.lt_floor_add_one a
  rw [abs_of_nonpos (sub_nonpos.mpr hfloor), neg_sub]
  exact herr.trans hmesh

/-- Extend coherent grids on the dyadic points of the unit interval. -/
theorem dyadicPathExtension : Specs.Geo05.dyadicPathExtension := by
  classical
  intro X _ _ x y L hL p hzero hlast hdouble hbound
  let K : ℝ≥0 := ⟨L, hL⟩
  -- Each grid point has a representative at any finer level.
  have refineGrid (n m : ℕ) (hnm : n ≤ m) (i : Fin (2 ^ n + 1)) :
      ∃ j, dyadicTime m j = dyadicTime n i ∧ p m j = p n i := by
    induction hnm with
    | refl => exact ⟨i, rfl, rfl⟩
    | @step m _ ih =>
      obtain ⟨j, ht, hp⟩ := ih
      exact ⟨doubleIndex m j, (dyadicTime_double m j).trans ht, (hdouble m j).trans hp⟩
  let time : (Σ n : ℕ, Fin (2 ^ n + 1)) → I := fun a => dyadicTime a.1 a.2
  let value : (Σ n : ℕ, Fin (2 ^ n + 1)) → X := fun a => p a.1 a.2
  have pairBound (a b : (Σ n : ℕ, Fin (2 ^ n + 1))) :
      dist (value a) (value b) ≤ L * dist (time a) (time b) := by
    let m := max a.1 b.1
    obtain ⟨i, hti, hpi⟩ := refineGrid a.1 m (le_max_left _ _) a.2
    obtain ⟨j, htj, hpj⟩ := refineGrid b.1 m (le_max_right _ _) b.2
    change dist (p a.1 a.2) (p b.1 b.2) ≤
      L * dist (dyadicTime a.1 a.2) (dyadicTime b.1 b.2)
    rw [← hti, ← htj, ← hpi, ← hpj, dist_dyadicTime, ← mul_div_assoc]
    exact hbound m i j
  have consistent (a b) (h : time a = time b) : value a = value b := by
    apply dist_le_zero.mp
    simpa [h] using pairBound a b
  let D := range time
  let f : D → X := fun t => value t.2.choose
  have f_time (a) : f ⟨time a, mem_range_self a⟩ = value a :=
    consistent _ a (Exists.choose_spec (mem_range_self a))
  have f_lipschitz : LipschitzWith K f := by
    apply LipschitzWith.of_dist_le_mul
    rintro ⟨s, a, rfl⟩ ⟨t, b, rfl⟩
    rw [f_time, f_time]
    exact pairBound a b
  have denseD : Dense D := denseRange_dyadicTime
  let g : I → X := denseD.extend f
  have g_cont : Continuous g :=
    (denseD.uniformContinuous_extend f_lipschitz.uniformContinuous).continuous
  have g_agrees (t : D) : g t = f t :=
    denseD.extend_of_ind f_lipschitz.uniformContinuous t
  have g_time (n i) : g (dyadicTime n i) = p n i :=
    (g_agrees ⟨time ⟨n, i⟩, mem_range_self (f := time) ⟨n, i⟩⟩).trans (f_time ⟨n, i⟩)
  have g_lipschitz : LipschitzWith K g := by
    apply LipschitzWith.of_dist_le_mul
    have hclosed : IsClosed {q : I × I | dist (g q.1) (g q.2) ≤ L * dist q.1 q.2} :=
      isClosed_le ((g_cont.comp continuous_fst).dist (g_cont.comp continuous_snd))
        (continuous_const.mul (continuous_fst.dist continuous_snd))
    exact isClosed_property2 denseD.denseRange_val hclosed fun s t => by
      rw [g_agrees, g_agrees]
      exact f_lipschitz.dist_le_mul s t
  refine ⟨⟨⟨g, g_cont⟩, ?_, ?_⟩, g_lipschitz, g_time⟩
  · exact (dyadicTime_zero 0 ▸ g_time 0 0).trans (hzero 0)
  · exact (dyadicTime_last 0 ▸ g_time 0 (Fin.last (2 ^ 0))).trans (hlast 0)

end Geo05
