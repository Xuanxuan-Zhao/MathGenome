import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D03.U215.Main
import MathGenome.Internal.NotesSupplements057.NotesR057.D03.U215.Cells
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Normed

/-! R057-D03-215. Failure of limit comparison without eventual positivity. -/
open Filter Topology SingleVariableAnalysis.Riemann.Improper
namespace NotesR057.D03.U215
noncomputable section

private def a (n : ℕ) : ℝ := (-1 : ℝ)^n / Real.sqrt n
private def b (n : ℕ) : ℝ := a n + 1 / (n : ℝ)

private theorem a_zero : Tendsto a atTop (𝓝 0) := by
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  have h : Tendsto (fun n : ℕ => (Real.sqrt n)⁻¹) atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  simpa [Function.comp_def, a, abs_div, abs_pow, abs_of_nonneg (Real.sqrt_nonneg _)] using h

private theorem sums_a : ∃ L : ℝ, Tendsto
    (fun t : ℝ => ∑ n ∈ Finset.Ico 1 ⌊t⌋₊, a n) atTop (𝓝 L) := by
  let u := fun n : ℕ => 1 / Real.sqrt ((n : ℝ) + 1)
  have hm : Antitone u := by
    intro i j hij
    exact one_div_le_one_div_of_le (by positivity)
      (Real.sqrt_le_sqrt (by exact_mod_cast Nat.add_le_add_right hij 1))
  have hu : Tendsto u atTop (𝓝 0) := by
    have h : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    simp only [u, one_div]
    exact (Real.tendsto_sqrt_atTop.comp h).inv_tendsto_atTop
  obtain ⟨L,hL⟩ := hm.tendsto_alternating_series_of_tendsto_zero hu
  refine ⟨-L, ?_⟩
  have he : ∀ i : ℕ, a (1+i) = -((-1 : ℝ)^i * u i) := by
    intro i
    rw [Nat.add_comm]
    simp [a, u, pow_succ, div_eq_mul_inv]
  simp only [Finset.sum_Ico_eq_sum_range, he, Finset.sum_neg_distrib]
  exact hL.neg.comp ((tendsto_sub_atTop_nat 1).comp tendsto_nat_floor_atTop)

private theorem sums_harmonic : Tendsto
    (fun t : ℝ => ∑ n ∈ Finset.Ico 1 ⌊t⌋₊, 1 / (n : ℝ)) atTop atTop := by
  simp only [Finset.sum_Ico_eq_sum_range, Nat.cast_add, Nat.cast_one, add_comm (1 : ℝ)]
  exact Real.tendsto_sum_range_one_div_nat_succ_atTop.comp
    ((tendsto_sub_atTop_nat 1).comp tendsto_nat_floor_atTop)

private theorem remainder (u : ℕ → ℝ) (hu : Tendsto u atTop (𝓝 0)) :
    Tendsto (fun t : ℝ => (t - ⌊t⌋₊) * u ⌊t⌋₊) atTop (𝓝 0) := by
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_zero_iff_abs_tendsto_zero u).mp hu |>.comp tendsto_nat_floor_atTop)
    (Eventually.of_forall fun t => abs_nonneg _) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  simp only [Function.comp_apply, abs_mul, abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le ht))]
  exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [Nat.lt_floor_add_one t])

private theorem integrals :
    RightConverges .real (step a) 1 ⊤ ∧ RightDivergesPos (step b) 1 ⊤ := by
  obtain ⟨L,hL⟩ := sums_a
  constructor
  · have hg := hL.add (remainder a a_zero)
    rw [add_zero] at hg
    refine ⟨L, step_regular a, fun ε hε => ?_⟩
    obtain ⟨A,hA⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hg ε hε)
    refine ⟨⟨max 1 A + 1, (le_max_left _ _).trans_lt (lt_add_one _),
      WithTop.coe_lt_top _⟩, fun t ht => ?_⟩
    change dist (show ℝ from RightTruncation .real (step a) 1 ⊤ (step_regular a) t) L < ε
    rw [step_truncation]
    exact hA t.val ((le_max_right _ _).trans ((lt_add_one _).trans ht).le)
  · have hb : Tendsto b atTop (𝓝 0) := by
      have hi : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_natCast_atTop_atTop.inv_tendsto_atTop
      unfold b
      simpa [one_div] using a_zero.add hi
    have hf := (hL.add_atTop sums_harmonic).atTop_add (remainder b hb)
    refine ⟨step_regular b, fun B => ?_⟩
    obtain ⟨A,hA⟩ := eventually_atTop.mp (hf.eventually (eventually_gt_atTop B))
    refine ⟨⟨max 1 A + 1, (le_max_left _ _).trans_lt (lt_add_one _),
      WithTop.coe_lt_top _⟩, fun t ht => ?_⟩
    apply lt_of_lt_of_eq _ (step_truncation b (step_regular b) t).symm
    simp only [b, Finset.sum_add_distrib]
    exact hA t.val ((le_max_right _ _).trans ((lt_add_one _).trans ht).le)

private theorem a_ne {n : ℕ} (hn : 1 ≤ n) : a n ≠ 0 := by
  have : 0 < n := hn
  unfold a
  exact div_ne_zero (pow_ne_zero _ (by norm_num)) (by positivity)

private theorem ratio : Tendsto (fun x => step b x / step a x) atTop (𝓝 1) := by
  have h : Tendsto (fun x : ℝ => 1 + a ⌊x⌋₊) atTop (𝓝 (1 + (0 : ℝ))) :=
    tendsto_const_nhds.add (a_zero.comp tendsto_nat_floor_atTop)
  rw [add_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  simp only [step, Specs.NotesR057.D03.U215.stepValue, ite_eq_left hx, b]
  have hn : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
  have hs : a ⌊x⌋₊ ^ 2 = 1 / (⌊x⌋₊ : ℝ) := by
    rw [a, div_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [← hs, eq_div_iff (a_ne hn)]
  ring

private theorem signs (A : ℝ) : ∃ x y : ℝ, A < x ∧ x < y ∧
    0 < step a x ∧ 0 < step b x ∧ step a y < 0 ∧ step b y < 0 := by
  obtain ⟨k,hk⟩ := exists_nat_gt (max A 1)
  let n := 2*k
  have h1 : (1 : ℝ) < k := (le_max_right _ _).trans_lt hk
  have hn : (1 : ℝ) < n := by dsimp [n]; push_cast; linarith
  have hm : (1 : ℝ) < ((n+1 : ℕ) : ℝ) := by push_cast; linarith
  have cell (u : ℕ → ℝ) (i : ℕ) (hi : (1 : ℝ) < i) : step u i = u i :=
    step_on_cell u (by exact_mod_cast hi.le) le_rfl (lt_add_one _)
  refine ⟨n, (n+1 : ℕ), ?_, by push_cast; linarith, ?_⟩
  · dsimp [n]; push_cast; linarith [(le_max_left _ _).trans_lt hk]
  rw [cell a n hn, cell b n hn, cell a _ hm, cell b _ hm]
  have he : (-1 : ℝ)^n = 1 := by simp [n, pow_mul]
  have hp : 0 < (n : ℝ) := by linarith
  have hq : 0 < Real.sqrt ((n+1 : ℕ) : ℝ) := by positivity
  have ha : 0 < a n := by rw [a, he]; positivity
  have ho : a (n+1) = -(1 / Real.sqrt ((n+1 : ℕ) : ℝ)) := by
    rw [a, pow_succ, he, ← neg_div]; ring
  refine ⟨ha, add_pos ha (by positivity), ?_, ?_⟩
  · rw [ho]; exact neg_neg_of_pos (by positivity)
  · rw [b, ho]
    linarith [one_div_lt_one_div_of_lt hq (Real.sqrt_lt_self_iff.mpr hm)]

theorem comparison_example :
  let g := step (fun n => (-1 : ℝ)^n / Real.sqrt n)
  let f := step (fun n => (-1 : ℝ)^n / Real.sqrt n + 1 / (n : ℝ))
  (∀ x : ℝ, 1 ≤ x → g x ≠ 0) ∧
  (∀ A : ℝ, ∃ x y : ℝ, A < x ∧ x < y ∧ 0 < g x ∧ 0 < f x ∧ g y < 0 ∧ f y < 0) ∧
  Tendsto (fun x => f x / g x) atTop (𝓝 1) ∧
  RightConverges .real g 1 ⊤ ∧ RightDivergesPos f 1 ⊤ ∧ ¬ RightConverges .real f 1 ⊤ := by
  dsimp only
  obtain ⟨hg,hf⟩ := integrals
  refine ⟨?_, signs, ratio, hg, hf, right_infinite_not_converges _ _ _ (.inl hf)⟩
  intro x hx
  simp only [step, Specs.NotesR057.D03.U215.stepValue, ite_eq_left hx]
  exact a_ne (Nat.le_floor (by simpa using hx))

end
end NotesR057.D03.U215
