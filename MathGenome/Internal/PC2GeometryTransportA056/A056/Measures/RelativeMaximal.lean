import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.RelativeMaximal
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.C05_03
import Mathlib.MeasureTheory.Measure.Prod

noncomputable section
open MeasureTheory Metric Set
open scoped ENNReal

namespace A056
namespace RelativeMaximal

abbrev maximal {d : ℕ} (μ ν : Measure (E d)) := relativeMaximal μ ν

variable {d : ℕ} (μ ν : Measure (E d)) [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure ν]

omit [IsLocallyFiniteMeasure ν] in
theorem lt_iff (x : E d) (t : ℝ≥0∞) :
    t < relativeMaximal μ ν x ↔
      ∃ r : ℝ, (0 < r ∧ r ≤ 1 ∧ 0 < μ (ball x r)) ∧
        t * μ (ball x r) < ν (ball x r) := by
  unfold relativeMaximal
  simp only [lt_iSup_iff]
  refine exists_congr fun r => ?_
  constructor
  · rintro ⟨h, ht⟩
    exact ⟨h, (ENNReal.lt_div_iff_mul_lt (.inl h.2.2.ne')
      (.inl measure_ball_lt_top.ne)).mp ht⟩
  · rintro ⟨h, ht⟩
    exact ⟨h, (ENNReal.lt_div_iff_mul_lt (.inl h.2.2.ne')
      (.inl measure_ball_lt_top.ne)).mpr ht⟩

omit [IsLocallyFiniteMeasure μ] in
private theorem smaller_ball (x : E d) {r : ℝ} {a : ℝ≥0∞} (h : a < μ (ball x r)) :
    ∃ q : ℚ, 0 < (q : ℝ) ∧ (q : ℝ) < r ∧ a < μ (ball x q) := by
  let I := {q : ℚ // 0 < (q : ℝ) ∧ (q : ℝ) < r}
  let B := fun q : I => ball x (q.val : ℝ)
  have hd : Directed (· ⊆ ·) B := by
    intro i j
    rcases le_total (i.val : ℝ) (j.val : ℝ) with hle | hle
    · exact ⟨j, ball_subset_ball hle, Subset.rfl⟩
    · exact ⟨i, Subset.rfl, ball_subset_ball hle⟩
  have he : ball x r = ⋃ q, B q := by
    refine Subset.antisymm ?_ (iUnion_subset fun q => ball_subset_ball q.property.2.le)
    intro y hy
    obtain ⟨q, hq, hr⟩ := exists_rat_btwn (mem_ball.mp hy)
    exact mem_iUnion.mpr ⟨⟨q, dist_nonneg.trans_lt hq, hr⟩, mem_ball.mpr hq⟩
  rw [he, hd.measure_iUnion, lt_iSup_iff] at h
  obtain ⟨q, hq⟩ := h
  exact ⟨q.val, q.property.1, q.property.2, hq⟩

omit [IsLocallyFiniteMeasure ν] in
theorem lt_iff_rat (x : E d) (t : ℝ≥0∞) :
    t < relativeMaximal μ ν x ↔
      ∃ q : ℚ, (0 < (q : ℝ) ∧ (q : ℝ) ≤ 1) ∧
        0 < μ (ball x q) ∧ t * μ (ball x q) < ν (ball x q) := by
  rw [lt_iff]
  constructor
  · rintro ⟨r, ⟨_, hr, hm⟩, hn⟩
    obtain ⟨p, hp, hpr, hmp⟩ := smaller_ball μ x hm
    obtain ⟨q, _, hqr, hnq⟩ := smaller_ball ν x hn
    obtain ⟨s, hs, hsr⟩ := exists_rat_btwn (max_lt hpr hqr)
    have hps := (le_max_left _ _).trans hs.le
    have hqs := (le_max_right _ _).trans hs.le
    exact ⟨s, ⟨hp.trans_le hps, hsr.le.trans hr⟩,
      hmp.trans_le (measure_mono (ball_subset_ball hps)),
      (mul_le_mul_right (measure_mono (ball_subset_ball hsr.le)) t).trans_lt
        (hnq.trans_le (measure_mono (ball_subset_ball hqs)))⟩
  · rintro ⟨q, ⟨hq, hq'⟩, hm, hn⟩
    exact ⟨q, ⟨hq, hq', hm⟩, hn⟩

theorem measurable_ball_mass (r : ℝ) : Measurable fun x => μ (ball x r) :=
  measurable_measure_prodMk_left (ν := μ)
    (s := {p : E d × E d | dist p.2 p.1 < r})
    (measurableSet_lt (measurable_snd.dist measurable_fst) measurable_const)

end RelativeMaximal
open RelativeMaximal

theorem measurable_relativeMaximal {d : ℕ} (μ ν : Measure (E d))
    [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure ν] :
    Measurable (relativeMaximal μ ν) := by
  apply measurable_of_Ioi
  intro t
  have he : relativeMaximal μ ν ⁻¹' Ioi t =
      ⋃ q : ℚ, ⋃ (_ : 0 < (q : ℝ) ∧ (q : ℝ) ≤ 1),
        {x | 0 < μ (ball x q)} ∩ {x | t * μ (ball x q) < ν (ball x q)} := by
    ext x
    simp only [mem_preimage, mem_Ioi, lt_iff_rat, mem_iUnion, mem_inter_iff,
      mem_ofPred_eq, exists_prop]
  rw [he]
  exact MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun _ =>
    (measurableSet_lt measurable_const (measurable_ball_mass μ q)).inter
      (measurableSet_lt (measurable_const.mul (measurable_ball_mass μ q))
        (measurable_ball_mass ν q))

private theorem family_bound {d : ℕ} (μ ν : Measure (E d)) (t : ℝ≥0∞)
    {ι : Type} (c : ι → E d) (r : ι → ℝ) (hr : ∀ j, 0 < r j)
    (hm : ∀ j, t * μ (ball (c j) (r j)) < ν (ball (c j) (r j)))
    (s : Set ι) (hd : s.PairwiseDisjoint fun j => closedBall (c j) (r j)) :
    t * μ (⋃ j ∈ s, ball (c j) (r j)) ≤ ν univ := by
  have h : s.PairwiseDisjoint fun j => ball (c j) (r j) :=
    fun _ hj _ hk hne => (hd hj hk hne).mono ball_subset_closedBall ball_subset_closedBall
  have hc := h.countable_of_isOpen (fun _ _ => isOpen_ball)
    (fun j _ => ⟨c j, mem_ball_self (hr j)⟩)
  apply le_trans _ (measure_mono (μ := ν)
    (subset_univ (⋃ j ∈ s, ball (c j) (r j))))
  rw [measure_biUnion hc h (fun _ _ => measurableSet_ball),
    measure_biUnion hc h (fun _ _ => measurableSet_ball), ← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum fun j => (hm j.val).le

theorem relativeMaximal_weak (d : ℕ) :
    ∃ N : ℕ, ∀ (μ ν : Measure (E d))
      [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure ν] (t : ℝ), 0 < t →
      μ {x | ENNReal.ofReal t < relativeMaximal μ ν x} ≤
        N * ν univ / ENNReal.ofReal t := by
  classical
  rcases d with _ | d
  · refine ⟨1, ?_⟩
    intro μ ν _ _ t ht
    rw [Nat.cast_one, one_mul, ENNReal.le_div_iff_mul_le
      (.inl (ENNReal.ofReal_pos.mpr ht).ne') (.inl ENNReal.ofReal_ne_top), mul_comm]
    let S := {x | ENNReal.ofReal t < relativeMaximal μ ν x}
    change ENNReal.ofReal t * μ S ≤ ν univ
    rcases S.eq_empty_or_nonempty with he | ⟨x, hx⟩
    · simp [he]
    obtain ⟨r, ⟨hr, _, _⟩, h⟩ := (RelativeMaximal.lt_iff μ ν x _).mp hx
    have hs : S ⊆ ball x r := by
      intro y _
      rw [Subsingleton.elim y x]
      exact mem_ball_self hr
    exact (mul_le_mul_right (measure_mono hs) _).trans
      (h.le.trans (measure_mono (subset_univ _)))
  · obtain ⟨N, hN⟩ := JointAnalysis.AN03.boundedOverlap.{0} (d+1) (Nat.succ_pos d)
    refine ⟨N, ?_⟩
    intro μ ν _ _ t ht
    rw [ENNReal.le_div_iff_mul_le
      (.inl (ENNReal.ofReal_pos.mpr ht).ne') (.inl ENNReal.ofReal_ne_top), mul_comm]
    let S := {x | ENNReal.ofReal t < relativeMaximal μ ν x}
    let c : S → E (d+1) := Subtype.val
    choose r hr hm using fun j : S => (RelativeMaximal.lt_iff μ ν (c j) _).mp j.property
    obtain ⟨s, hd, hc, _⟩ := hN S c r (fun j => (hr j).1) ⟨1, fun j => (hr j).2.1⟩
    let U := fun i => ⋃ j ∈ s i, ball (c j) (r j)
    have hs : S ⊆ ⋃ i, U i := fun x hx => hc ⟨⟨x, hx⟩, rfl⟩
    refine (mul_le_mul_right ((measure_mono hs).trans (measure_iUnion_fintype_le μ U))
      (ENNReal.ofReal t)).trans ?_
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ _i : Fin N, ν univ := Finset.sum_le_sum fun i _ =>
        family_bound μ ν _ c r (fun j => (hr j).1) hm (s i) (hd i)
      _ = _ := by simp [nsmul_eq_mul]

end A056
