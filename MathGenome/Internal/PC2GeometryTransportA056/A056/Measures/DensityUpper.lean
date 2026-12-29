import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.DensityUpper
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.RadonRestriction
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.HausdorffData
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.OpenBallVolumes
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.C05_03

open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace A056.DensityUpper
variable {n m : ℕ} {S : Set (E n)}

private noncomputable def content (m : ℕ) (δ : ℝ≥0∞) : OuterMeasure (E n) :=
  c m • OuterMeasure.mkMetric'.pre (fun A => ediam A ^ (m : ℝ)) δ

private lemma mass (m : ℕ) (F : Set (E n)) :
    H m F = ⨆ δ > 0, content m δ F := by
  simp only [H, Measure.smul_apply, smul_eq_mul, Measure.hausdorffMeasure,
    ← OuterMeasure.coe_mkMetric, OuterMeasure.mkMetric, OuterMeasure.mkMetric',
    OuterMeasure.iSup_apply, ENNReal.mul_iSup, content, smul_apply]

private lemma diam (x : E n) {r : ℝ} (hr : 0 < r) :
    ediam (closedBall x r) ≤ 2 * ENNReal.ofReal r := by
  rw [two_mul, ← ENNReal.ofReal_add hr.le hr.le]
  apply ediam_le_of_forall_dist_le
  intro y hy z hz
  exact (dist_triangle_right y z x).trans (add_le_add (mem_closedBall.mp hy) (mem_closedBall.mp hz))

private lemma cost (x : E n) {r : ℝ} (hr : 0 < r) {δ : ℝ≥0∞}
    (hd : 2 * ENNReal.ofReal r ≤ δ) :
    content m δ (closedBall x r) ≤ ω m * ENNReal.ofReal r ^ m := by
  unfold content
  rw [smul_apply, smul_eq_mul]
  refine (mul_le_mul_right (OuterMeasure.mkMetric'.pre_le ((diam x hr).trans hd)) _).trans ?_
  change c m * ediam (closedBall x r) ^ (m : ℝ) ≤ _
  rw [ENNReal.rpow_natCast]
  refine (mul_le_mul_right (pow_le_pow_left₀ bot_le (diam x hr) m) _).trans ?_
  rw [mul_pow, ← mul_assoc, c_natCast, ENNReal.div_mul_cancel (by positivity) (by finiteness)]

private lemma estimate (hn : 1 ≤ n) (hl : IsLocallyFiniteMeasure ((H m).restrict S))
    {a : ℝ≥0∞} (ha : 1 < a) {F O : Set (E n)} (hS : F ⊆ S)
    (hf : ∀ x ∈ F, a < setUpperDensity m S x) (ho : IsOpen O) (hO : F ⊆ O) :
    a * H m F ≤ (H m).restrict S O := by
  let μ := (H m).restrict S
  rw [mass, ENNReal.mul_iSup]
  refine iSup_le fun δ => ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun hδ => ?_
  let A := fun x : E n => {r : ℝ | closedBall x r ⊆ O ∧ 2 * ENNReal.ofReal r ≤ δ ∧
    a * (ω m * ENNReal.ofReal r ^ m) < μ (ball x r)}
  have fine : ∀ x ∈ F, ∀ b > 0, (A x ∩ Ioo 0 b).Nonempty := by
    intro x hx b hb
    obtain ⟨d, hd, hdO⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds (hO hx))
    obtain ⟨e, -, he, hed⟩ := ENNReal.lt_iff_exists_real_btwn.mp hδ
    have ep := ENNReal.ofReal_pos.mp he
    have hu := hf x hx
    rw [setUpperDensity, (nhdsGT_basis (0 : ℝ)).limsup_eq_iInf_iSup] at hu
    have ht := hu.trans_le (iInf₂_le (min b (min d (e / 2)))
      (lt_min hb (lt_min hd (half_pos ep))))
    obtain ⟨r, hr⟩ := lt_iSup_iff.mp ht
    obtain ⟨⟨hr0, hrb⟩, hrat⟩ := lt_iSup_iff.mp hr
    obtain ⟨hrb, hrd, hre⟩ := (show r < b ∧ r < d ∧ r < e / 2 by simpa using hrb)
    refine ⟨r, ⟨(closedBall_subset_ball hrd).trans hdO, ?_, ?_⟩, hr0, hrb⟩
    · rw [two_mul, ← ENNReal.ofReal_add hr0.le hr0.le]
      exact (ENNReal.ofReal_le_ofReal (by linarith : r + r ≤ e)).trans hed.le
    · unfold μ
      rw [Measure.restrict_apply measurableSet_ball, inter_comm]
      exact (ENNReal.lt_div_iff_mul_lt
        (.inl (mul_ne_zero (ω_pos m).ne' (pow_ne_zero _ (ENNReal.ofReal_pos.mpr hr0).ne')))
        (.inr (zero_lt_one.trans ha).ne')).mp hrat
  obtain ⟨t, r, ht, -, hr, hz, hd⟩ := JointAnalysis.AN03.disjointCoverAE n hn μ F A fine
  let B := fun x => closedBall x (r x)
  let U := ⋃ x ∈ t, B x
  have hnul : content m δ (F \ U) = 0 := by
    apply le_zero_iff.mp
    calc
      _ ≤ H m (F \ U) := by rw [mass]; exact le_iSup₂_of_le δ hδ le_rfl
      _ = H m ((F \ U) ∩ S) := by rw [inter_eq_self_of_subset_left (sdiff_subset.trans hS)]
      _ ≤ μ (F \ U) := Measure.le_restrict_apply _ _
      _ = 0 := hz
  have hle := measure_le_inter_add_sdiff (content m δ) F U
  rw [hnul, add_zero] at hle
  calc
    _ ≤ a * content m δ U := mul_le_mul_right (hle.trans (measure_mono inter_subset_right)) _
    _ ≤ a * ∑' x : t, content m δ (B x) := mul_le_mul_right (measure_biUnion_le _ ht B) _
    _ ≤ μ U := by
      unfold U
      rw [measure_biUnion ht hd (fun _ _ => measurableSet_closedBall), ← ENNReal.tsum_mul_left]
      refine ENNReal.tsum_le_tsum fun x => ?_
      have h := hr x x.property
      exact (mul_le_mul_right (cost x.val h.2.1 h.1.2.1) a).trans
        (h.1.2.2.le.trans (measure_mono ball_subset_closedBall))
    _ ≤ μ O := measure_mono (iUnion₂_subset fun x hx => (hr x hx).1.1)

private lemma level (hn : 1 ≤ n) (hl : IsLocallyFiniteMeasure ((H m).restrict S))
    {a : ℝ≥0∞} (ha : 1 < a) :
    ∀ᵐ x ∂(H m).restrict S, setUpperDensity m S x ≤ a := by
  let μ := (H m).restrict S
  let D := {x | a < setUpperDensity m S x}
  have hD : MeasurableSet D :=
    measurableSet_lt measurable_const (RadonRestriction.measurableSetUpper hl)
  have localNull (k : ℕ) : μ (D ∩ ball 0 k) = 0 := by
    let T := D ∩ ball (0 : E n) k
    have ht : MeasurableSet T := hD.inter measurableSet_ball
    have hfin : μ T < ∞ := (measure_mono inter_subset_right).trans_lt measure_ball_lt_top
    change μ T = 0
    by_contra hne
    have hlt : μ T < a * μ T := by
      simpa only [one_mul] using ENNReal.mul_lt_mul_left hne hfin.ne ha
    obtain ⟨O, hO, ho, hsmall⟩ := T.exists_isOpen_lt_of_lt _ hlt
    have h := estimate hn hl ha (F := T ∩ S) inter_subset_right
      (fun _ hx => hx.1.1) ho (inter_subset_left.trans hO)
    rw [← Measure.restrict_apply ht] at h
    exact hsmall.not_ge h
  rw [ae_iff]
  simp only [not_le]
  change μ D = 0
  have hcover : D = ⋃ k : ℕ, D ∩ ball (0 : E n) k := by
    rw [← inter_iUnion, iUnion_ball_nat, inter_univ]
  rw [hcover]
  exact measure_iUnion_null localNull

theorem upper (hm : 1 ≤ m) (hmn : m ≤ n)
    (_hS : MeasurableSet[(H (X := E n) m).toOuterMeasure.caratheodory] S)
    (hl : IsLocallyFiniteMeasure ((H m).restrict S)) :
    ∀ᵐ x ∂(H m).restrict S, setUpperDensity m S x ≤ 1 := by
  obtain ⟨u, -, hu, ht⟩ := exists_seq_strictAnti_tendsto' ENNReal.one_lt_top
  filter_upwards [ae_all_iff.mpr (fun k => level (hm.trans hmn) hl (hu k).1)] with x hx
  exact ge_of_tendsto' ht hx

end A056.DensityUpper
