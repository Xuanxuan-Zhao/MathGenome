import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.ConeStrata
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.PlaneCompact
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.RadonRestriction

open MeasureTheory Filter Metric Set
open scoped ENNReal Topology
namespace A056
variable {n m : ℕ}

private theorem transverse {P W : G n m} {V : G n (n-m)}
    (hV : V.val = perpProj W) (hd : dist P W < 1/4) (x : E n) :
    X x V (1/4) ⊆ (X x P (1/2) ∪ {x})ᶜ := by
  rintro y ⟨hne, hy⟩ (hp | he)
  · have heq : perpProj V = W.val := by
      rw [perpProj, hV, perpProj, sub_sub_cancel]
    rw [heq] at hy
    rw [plane_dist] at hd
    let z := y - x
    have h := ((P.val - W.val).le_opNorm z).trans
      (mul_le_mul_of_nonneg_right hd.le (norm_nonneg _))
    have ht := norm_add_le ((P.val - W.val) z) (W.val z)
    rw [sub_apply, sub_add_cancel] at ht
    rw [sub_apply] at h
    have hu := norm_add_le (z - P.val z) (P.val z)
    rw [sub_add_cancel] at hu
    have hb : ‖z - P.val z‖ < 1/2 * ‖z‖ := hp.2
    change ‖W.val z‖ < 1/4 * ‖z‖ at hy
    linarith
  · exact hne he

private theorem coneMassMeasurable {k : ℕ} (V : G n k) (r : ℝ)
    (μ : Measure (E n)) [IsFiniteMeasure μ] :
    Measurable (fun x => μ (ball x r ∩ X x V (1/4))) := by
  exact measurable_measure_prodMk_left (ν := μ)
    (s := {p : E n × E n | dist p.2 p.1 < r ∧ p.2 ≠ p.1 ∧
      ‖perpProj V (p.2 - p.1)‖ < 1/4 * ‖p.2 - p.1‖})
    (by
      simp only [Set.setOf_and]
      refine MeasurableSet.inter (measurableSet_lt ?_ ?_) (MeasurableSet.inter
        (isOpen_ne_fun continuous_snd continuous_fst).measurableSet (measurableSet_lt ?_ ?_))
      all_goals fun_prop)

private theorem windowMass {k : ℕ} (V : G n k) (x : E n) (r : ℝ) (A : Set (E n)) :
    (H m).restrict A (ball x r ∩ X x V (1/4)) = H m (A ∩ ball x r ∩ X x V (1/4)) := by
  have hc : MeasurableSet (X x V (1/4)) :=
    by
      rw [X, Set.setOf_and]
      refine MeasurableSet.inter (isOpen_ne_fun continuous_id continuous_const).measurableSet
        (measurableSet_lt ?_ ?_)
      all_goals fun_prop
  rw [Measure.restrict_apply (measurableSet_ball.inter hc), inter_comm _ A, inter_assoc]

private theorem rationalConeBound {k : ℕ} (V : G n k) (x : E n) (μ : Measure (E n))
    (ε R : ℝ) (h : ∀ q : ℚ, (q : ℝ) ∈ Ioo 0 R →
      μ (ball x q ∩ X x V (1/4)) ≤ ENNReal.ofReal ε * ENNReal.ofReal ((q : ℝ)/4) ^ m)
    {r : ℝ} (hr : r < R) :
    μ (ball x r ∩ X x V (1/4)) ≤ ENNReal.ofReal ε * ENNReal.ofReal (r/4) ^ m := by
  let U := fun q : {q : ℚ // (q : ℝ) ∈ Ioo 0 r} =>
    ball x (q.val : ℝ) ∩ X x V (1/4)
  have he : ball x r ∩ X x V (1/4) = ⋃ q, U q := by
    ext y
    rw [mem_iUnion]
    constructor
    · rintro ⟨hy, hc⟩
      obtain ⟨q, hq, hqr⟩ := exists_rat_btwn (mem_ball.mp hy)
      exact ⟨⟨q, dist_nonneg.trans_lt hq, hqr⟩, mem_ball.mpr hq, hc⟩
    · rintro ⟨q, hy, hc⟩
      exact ⟨mem_ball.mpr ((mem_ball.mp hy).trans q.property.2), hc⟩
  have hd : Directed (· ⊆ ·) U := by
    intro p q
    rcases le_total (p.val : ℝ) (q.val : ℝ) with h | h
    · exact ⟨q, inter_subset_inter (ball_subset_ball h) Subset.rfl, Subset.rfl⟩
    · exact ⟨p, Subset.rfl, inter_subset_inter (ball_subset_ball h) Subset.rfl⟩
  rw [he, hd.measure_iUnion]
  refine iSup_le fun q => (h q.val ⟨q.property.1, q.property.2.trans hr⟩).trans ?_
  exact mul_le_mul_right (pow_le_pow_left₀ bot_le (ENNReal.ofReal_le_ofReal
    (div_le_div_of_nonneg_right q.property.2.le (by norm_num))) m) _

theorem coneStrata : ConeStrataSpec.coneStrata := by
  intro n m hm hmn S A hS hl hAS hA hf ε hε
  letI := plane_compact n m
  obtain ⟨F, hF, hcover⟩ := Metric.totallyBounded_iff.mp
    (isCompact_univ (X := G n m)).totallyBounded (1/4) (by norm_num)
  obtain ⟨c, _, hc⟩ := plane_complement n m
  let μ := (H m).restrict A
  haveI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hf.ne
  let D := fun (W : G n m) (p : ℚ) =>
    {x : E n | μ (ball x p ∩ X x (c W) (1/4)) ≤
      ENNReal.ofReal ε * ENNReal.ofReal ((p : ℝ)/4) ^ m}
  let B := fun (W : G n m) (q : ℚ) => A ∩
    ⋂ p : {p : ℚ // (p : ℝ) ∈ Ioo 0 (q : ℝ)}, D W p.val
  refine ⟨F, hF, B, ?_, ?_⟩
  · intro W _ q _
    refine ⟨inter_subset_left, hA.inter (le_toOuterMeasure_caratheodory _ _
      (MeasurableSet.iInter fun p => measurableSet_le
        (coneMassMeasurable (c W) p.val μ) measurable_const)), c W, ?_⟩
    intro x hx r _ hr
    rw [← windowMass]
    exact rationalConeBound (c W) x μ ε q
      (fun p hp => mem_iInter.mp hx.2 ⟨p,hp⟩) hr
  · rintro x hx ⟨P, ht⟩
    obtain ⟨W, hW, hd⟩ := mem_iUnion₂.mp (hcover (mem_univ P))
    let δ := ENNReal.ofReal ε * ENNReal.ofReal (1/4) ^ m
    have hδ : 0 < δ := by unfold δ; positivity
    obtain ⟨R, hR, hb⟩ := (nhdsGT_basis (0 : ℝ)).mem_iff.mp
      ((ht (1/2) (by norm_num)).eventually (gt_mem_nhds hδ))
    obtain ⟨q, hq, hqr⟩ := exists_rat_btwn hR
    refine ⟨W, hW, q, hq, hx, mem_iInter.mpr ?_⟩
    rintro ⟨p, hp, hpq⟩
    change μ (ball x p ∩ X x (c W) (1/4)) ≤
      ENNReal.ofReal ε * ENNReal.ofReal ((p : ℝ)/4) ^ m
    unfold μ
    rw [windowMass]
    have hb' : (ENNReal.ofReal p ^ m)⁻¹ *
        H m ((S ∩ ball x p) \ (X x P (1/2) ∪ {x})) < δ :=
      hb (show (p : ℝ) ∈ Ioo 0 R from ⟨hp, hpq.trans hqr⟩)
    have he := (ENNReal.inv_mul_le_iff (by positivity) (by finiteness)).mp hb'.le
    refine (measure_mono ?_).trans (he.trans ?_)
    · rintro y ⟨⟨hy, hyr⟩, hyc⟩
      exact ⟨⟨hAS hy, hyr⟩, transverse (hc W) (mem_ball.mp hd) x hyc⟩
    · unfold δ
      rw [show (p : ℝ)/4 = (p : ℝ) * (1/4) by ring, ENNReal.ofReal_mul hp.le, mul_pow,
        mul_left_comm]
end A056
