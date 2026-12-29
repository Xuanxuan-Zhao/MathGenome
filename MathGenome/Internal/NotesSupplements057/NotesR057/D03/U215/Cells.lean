import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D03.U215.Cells
import MathGenome.Internal.SingleVariableAnalysis.SingleVariableAnalysis.Ch08.FiniteChanges
import MathGenome.Internal.SingleVariableAnalysis.SingleVariableAnalysis.Ch10.OscillatoryExample
import Batteries.Tactic.OpenPrivate

/-! R057-D03-215. Add full cells followed by one possibly degenerate cell. -/
open SingleVariableAnalysis.Riemann SingleVariableAnalysis.Riemann.Improper
open private SingleVariableAnalysis.Riemann.Improper.constant_integral from
  MathGenome.Internal.SingleVariableAnalysis.SingleVariableAnalysis.Ch10.OscillatoryExample

namespace NotesR057.D03.U215

noncomputable def step (u : ℕ → ℝ) (x : ℝ) : ℝ := Specs.NotesR057.D03.U215.stepValue u x

theorem step_on_cell (u : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : (n : ℝ) ≤ x) (hy : x < n + 1) : step u x = u n := by
  have h : (1 : ℝ) ≤ n := by exact_mod_cast hn
  simp only [step, Specs.NotesR057.D03.U215.stepValue, ite_eq_left (h.trans hx),
    (Nat.floor_eq_iff (by linarith : 0 ≤ x)).mpr ⟨hx, hy⟩]

private theorem step_bounded (u : ℕ → ℝ) (a b : ℝ) : BoundedOnInterval (step u) a b := by
  have hf : (step u '' Set.Icc a b).Finite := by
    apply ((Set.finite_Iic ⌊b⌋₊).image u |>.insert 0).subset
    rintro _ ⟨x, hx, rfl⟩
    unfold step Specs.NotesR057.D03.U215.stepValue
    split
    · exact Or.inr ⟨⌊x⌋₊, Nat.floor_mono hx.2, rfl⟩
    · exact Or.inl rfl
  exact ⟨hf.bddBelow, hf.bddAbove⟩

private theorem cell (u : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) {b : ℝ}
    (hb : (n : ℝ) ≤ b) (he : b ≤ n + 1) :
    ∃ h : RealIntegrable (step u) n b, realIntegral _ h = (b - n) * u n := by
  obtain ⟨hc, hv⟩ := SingleVariableAnalysis.Riemann.Improper.constant_integral hb (u n)
  have hs : {x | x ∈ Set.Icc (n : ℝ) b ∧ u n ≠ step u x}.Finite := by
    apply (Set.finite_singleton b).subset
    rintro x ⟨hx, hne⟩
    exact hx.2.eq_or_lt.resolve_right fun h =>
      hne (step_on_cell u hn hx.1 (h.trans_le he)).symm
  obtain ⟨h, hh⟩ := real_finite_changes _ _ (RealIntegrable.bounded hc) (step_bounded u _ _) hs hc
  exact ⟨h, hh.trans hv⟩

private theorem append_cell (u : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) {b : ℝ}
    (hb : (n : ℝ) ≤ b) (he : b ≤ n + 1)
    (hl : RealIntegrable (step u) 1 n) :
    ∃ h : RealIntegrable (step u) 1 b,
      realIntegral _ h = realIntegral _ hl + (b - n) * u n := by
  obtain ⟨hr, hv⟩ := cell u hn hb he
  obtain ⟨hi, ha⟩ := real_split (step u) (by exact_mod_cast hn : (1 : ℝ) ≤ n) hb
    (step_bounded u _ _)
  exact ⟨hi.mpr ⟨hl, hr⟩, (ha _ hl hr).trans (congrArg (_ + ·) hv)⟩

private theorem integer_cells (u : ℕ → ℝ) (n : ℕ) (hn : 1 ≤ n) :
    ∃ h : RealIntegrable (step u) 1 n, realIntegral _ h = ∑ k ∈ Finset.Ico 1 n, u k := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [Nat.cast_one]
    exact ⟨realIntegrable_degenerate _ _, by rw [realIntegral_degenerate]; simp⟩
  | succ n hn ih =>
    obtain ⟨hl, hv⟩ := ih
    rw [Nat.cast_succ, Finset.sum_Ico_succ_top hn]
    obtain ⟨h, hh⟩ := append_cell u hn (le_add_of_nonneg_right zero_le_one) le_rfl hl
    exact ⟨h, by rw [hh, hv, add_sub_cancel_left, one_mul]⟩

theorem step_integral (u : ℕ → ℝ) {t : ℝ} (ht : 1 ≤ t) :
    ∃ h : RealIntegrable (step u) 1 t, realIntegral (step u) h =
      (∑ n ∈ Finset.Ico 1 ⌊t⌋₊, u n) + (t - ⌊t⌋₊) * u ⌊t⌋₊ := by
  have hn : 1 ≤ ⌊t⌋₊ := Nat.le_floor (by simpa using ht)
  obtain ⟨hl, hv⟩ := integer_cells u _ hn
  obtain ⟨h, hh⟩ := append_cell u hn (Nat.floor_le (zero_le_one.trans ht))
    (Nat.lt_floor_add_one t).le hl
  exact ⟨h, by rw [hh, hv]⟩

theorem step_error (u : ℕ → ℝ) {t : ℝ} (ht : 1 ≤ t) (h : RealIntegrable (step u) 1 t) :
    |realIntegral (step u) h - ∑ n ∈ Finset.Ico 1 ⌊t⌋₊, u n| ≤ |u ⌊t⌋₊| := by
  obtain ⟨_, hv⟩ := step_integral u ht
  rw [hv, add_sub_cancel_left, abs_mul,
    abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le (zero_le_one.trans ht)))]
  exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [Nat.lt_floor_add_one t])

theorem step_regular (u : ℕ → ℝ) : RightRegular .real (step u) 1 ⊤ :=
  ⟨WithTop.coe_lt_top _, fun t => (step_integral u t.property.1.le).choose⟩

theorem step_truncation (u : ℕ → ℝ) (h : RightRegular .real (step u) 1 ⊤)
    (t : RightIndex 1 ⊤) :
    (show ℝ from RightTruncation .real (step u) 1 ⊤ h t) =
      (∑ n ∈ Finset.Ico 1 ⌊t.val⌋₊, u n) + (t.val - ⌊t.val⌋₊) * u ⌊t.val⌋₊ :=
  (step_integral u t.property.1.le).choose_spec

end NotesR057.D03.U215
