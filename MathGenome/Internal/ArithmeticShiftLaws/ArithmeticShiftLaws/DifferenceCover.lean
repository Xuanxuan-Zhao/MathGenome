import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.DifferenceCover
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open MeasureTheory Set
open scoped BigOperators ENNReal Pointwise Topology

namespace ArithmeticShiftLaws

/-- A chain in the unit interval whose successive increments lie in D. -/
private def IsDifferenceChain (D : Set ℝ) (t : ℝ) (n : ℕ) (f : ℕ → ℝ) : Prop :=
  f 0 = 0 ∧ f n = t ∧
    (∀ i ≤ n, f i ∈ Icc (-1) 1) ∧
    ∀ i < n, f (i + 1) - f i ∈ D

private lemma exists_differenceChain {D : Set ℝ} (hD : D ∈ 𝓝 (0 : ℝ))
    {t : ℝ} (ht : t ∈ Icc (-1) 1) : ∃ n f, IsDifferenceChain D t n f := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hD
  obtain ⟨n, hn⟩ := exists_nat_gt (|t| / ε + 1)
  have hnpos : 0 < (n : ℝ) := by
    have := div_nonneg (abs_nonneg t) hε.le
    linarith
  have hstep : t / n ∈ D := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_div, abs_of_pos hnpos]
    apply (div_lt_iff₀ hnpos).2
    have h := (div_lt_iff₀ hε).1 (show |t| / ε < (n : ℝ) by linarith)
    simpa [mul_comm] using h
  refine ⟨n, fun i => (i : ℝ) * (t / n), by simp, ?_, ?_, ?_⟩
  · field_simp [hnpos.ne']
  · intro i hi
    have hnonneg : 0 ≤ (i : ℝ) / n := div_nonneg (Nat.cast_nonneg _) hnpos.le
    have hle : (i : ℝ) / n ≤ 1 := (div_le_one hnpos).2 (by exact_mod_cast hi)
    have heq : (i : ℝ) * (t / n) = ((i : ℝ) / n) * t := by ring
    change (i : ℝ) * (t / n) ∈ Icc (-1) 1
    rw [heq]
    exact ⟨by nlinarith [mul_le_mul_of_nonneg_left ht.1 hnonneg],
      by nlinarith [mul_le_mul_of_nonneg_left ht.2 hnonneg]⟩
  · intro i _
    push_cast
    have heq : ((i : ℝ) + 1) * (t / n) - (i : ℝ) * (t / n) = t / n := by ring
    rwa [heq]

/-- A jump over at least one intervening vertex shortens a chain. -/
private lemma differenceChain_shortcut {D : Set ℝ} {t : ℝ} {n : ℕ} {f : ℕ → ℝ}
    (hf : IsDifferenceChain D t n f) {i j : ℕ} (hij : i + 1 < j) (hj : j ≤ n)
    (hjump : f j - f i ∈ D) :
    ∃ m < n, ∃ g, IsDifferenceChain D t m g := by
  obtain ⟨hstart, hend, hmem, hstep⟩ := hf
  let skip := j - i - 1
  let m := n - skip
  let g (k : ℕ) := if k ≤ i then f k else f (k + skip)
  have hskip : i + 1 + skip = j := by dsimp [skip]; omega
  have hm : m + skip = n := by dsimp [m, skip]; omega
  have hmgt : i < m := by omega
  refine ⟨m, by dsimp [m, skip]; omega, g, ?_, ?_, ?_, ?_⟩
  · simpa [g] using hstart
  · simpa [g, not_le.mpr hmgt, hm] using hend
  · intro k hk
    unfold g
    split
    · exact hmem k (by omega)
    · exact hmem (k + skip) (by omega)
  · intro k hk
    by_cases hki : k < i
    · simpa [g, show k ≤ i by omega, show k + 1 ≤ i by omega] using hstep k (by omega)
    · obtain rfl | hgt := (le_of_not_gt hki).eq_or_lt
      · simpa [g, hskip] using hjump
      · have hnext : k + 1 + skip = k + skip + 1 := by omega
        simpa [g, not_le.mpr hgt, show ¬ k + 1 ≤ i by omega, hnext] using
          hstep (k + skip) (by omega)

theorem differenceCover : Specs.differenceCover := by
  classical
  intro E hE hbounded hpos t ht
  have hfinite : volume E ≠ ∞ := by
    apply ne_of_lt
    calc
      volume E ≤ volume (Icc (-1 : ℝ) 1) := measure_mono hbounded
      _ < ∞ := by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
  have hD : E - E ∈ 𝓝 (0 : ℝ) :=
    Measure.sub_mem_nhds_zero_of_addHaar_pos_ne_top volume E hE
      (pos_iff_ne_zero.mpr hpos) hfinite
  let P (n : ℕ) := ∃ f, IsDifferenceChain (E - E) t n f
  have hex : ∃ n, P n := exists_differenceChain hD ht
  let n := Nat.find hex
  obtain ⟨f, hf⟩ : P n := Nat.find_spec hex
  have hnojump {i j : ℕ} (hij : i + 1 < j) (hj : j ≤ n) : f j - f i ∉ E - E := by
    intro hd
    obtain ⟨m, hm, hmP⟩ := differenceChain_shortcut hf hij hj hd
    exact (not_lt_of_ge (Nat.find_min' hex hmP)) hm
  obtain ⟨hstart, hend, hmem, hstep⟩ := hf
  -- Translates at even vertices cannot intersect, since that would allow a shortcut.
  let k := n / 2 + 1
  let A (i : Fin k) := (fun x : ℝ => x + f (2 * (i : ℕ))) ⁻¹' E
  have hind (i : Fin k) : 2 * (i : ℕ) ≤ n := by
    have := i.isLt
    dsimp [k] at this
    omega
  have hdisjoint : Pairwise (fun i j => Disjoint (A i) (A j)) := by
    have hordered {i j : Fin k} (hij : i < j) : Disjoint (A i) (A j) := by
      refine Set.disjoint_left.mpr ?_
      intro x hxi hxj
      change x + f (2 * (i : ℕ)) ∈ E at hxi
      change x + f (2 * (j : ℕ)) ∈ E at hxj
      have hlt : (i : ℕ) < (j : ℕ) := hij
      apply hnojump (show 2 * (i : ℕ) + 1 < 2 * (j : ℕ) by omega) (hind j)
      have hd := sub_mem_sub hxj hxi
      rwa [add_sub_add_left_eq_sub] at hd
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hordered hlt
    · exact (hordered hgt).symm
  have hAmeas (i : Fin k) : MeasurableSet (A i) :=
    hE.preimage (measurable_id.add_const _)
  have hAsub : (⋃ i, A i) ⊆ Icc (-2 : ℝ) 2 := by
    intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    have hsum := hbounded hi
    have hcenter := hmem _ (hind i)
    change -1 ≤ x + f (2 * (i : ℕ)) ∧ x + f (2 * (i : ℕ)) ≤ 1 at hsum
    exact ⟨by linarith [hsum.1, hcenter.2], by linarith [hsum.2, hcenter.1]⟩
  have hmass : (k : ℝ≥0∞) * volume E ≤ 4 := by
    calc
      (k : ℝ≥0∞) * volume E = volume (⋃ i, A i) := by
        rw [measure_iUnion hdisjoint hAmeas, tsum_fintype]
        simp [A, measure_preimage_add_right, nsmul_eq_mul]
      _ ≤ volume (Icc (-2 : ℝ) 2) := measure_mono hAsub
      _ = 4 := by rw [Real.volume_Icc]; norm_num
  have hn : n ≤ 2 * k := by dsimp [k]; omega
  have hcount : (n : ℝ≥0∞) * volume E ≤ 8 := by
    calc
      (n : ℝ≥0∞) * volume E ≤ (2 * (k : ℝ≥0∞)) * volume E :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hn) zero_le
      _ = 2 * ((k : ℝ≥0∞) * volume E) := mul_assoc _ _ _
      _ ≤ 2 * 4 := mul_le_mul_of_nonneg_left hmass zero_le
      _ = 8 := by norm_num
  have hterms (i : Fin n) :
      ∃ a ∈ E, ∃ b ∈ E, a - b = f ((i : ℕ) + 1) - f i :=
    Set.mem_sub.mp (hstep i i.isLt)
  choose a ha b hb hab using hterms
  refine ⟨n, a, b, fun i => ⟨ha i, hb i⟩, ?_, hcount⟩
  simp_rw [hab]
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => f (j + 1) - f j),
    Finset.sum_range_sub, hend, hstart, sub_zero]

end ArithmeticShiftLaws
