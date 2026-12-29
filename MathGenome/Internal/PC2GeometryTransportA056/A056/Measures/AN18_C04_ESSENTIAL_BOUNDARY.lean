import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.AN18_C04_ESSENTIAL_BOUNDARY
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C04_DE_GIORGI
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C04_BLOWUP
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.PhasePerimeter
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.FineMassContent
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.BVJumps
import Mathlib.MeasureTheory.Integral.Indicator

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal
namespace A056
namespace Essential
variable {n : ℕ} {Ω s : Set (E n)} {μ : Measure Ω} {ν : Ω → E n}

lemma ballCont (x : E n) (m : Measure (E n)) (hm : m ≤ volume)
    {r : ℝ} (hr : 0 < r) : ContinuousAt (fun t => m (ball x t)) r := by
  refine tendsto_measure_of_ae_tendsto_indicator (𝓝 r) measurableSet_ball
    (fun _ => measurableSet_ball) (B := ball x (r+1)) measurableSet_ball
    ((hm _).trans_lt measure_ball_lt_top).ne ?_ ?_
  · filter_upwards [gt_mem_nhds (show r < r+1 by linarith)] with t ht
    exact ball_subset_ball ht.le
  · have h : m (sphere x r) = 0 := hm.absolutelyContinuous
      (Measure.addHaar_sphere_of_ne_zero volume x hr.ne')
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp h] with y hy
    change dist y x ≠ r at hy
    rcases hy.lt_or_gt with hlt|hgt
    · filter_upwards [lt_mem_nhds hlt] with t ht using iff_of_true ht hlt
    · filter_upwards [gt_mem_nhds hgt] with t ht using iff_of_false
        (not_lt.mpr ht.le) (not_lt.mpr hgt.le)

noncomputable def frac (s : Set (E n)) (x : E n) (r : ℝ) :=
  volume (s ∩ ball x r) / volume (ball x r)

lemma fracCont (x : E n) (s : Set (E n)) {r : ℝ} (hr : 0 < r) :
    ContinuousAt (frac s x) r := by
  have h := ENNReal.Tendsto.div (ballCont x (volume.restrict s) Measure.restrict_le_self hr)
    (Or.inr (measure_ball_pos volume x hr).ne') (ballCont x volume le_rfl hr)
    (Or.inl measure_ball_lt_top.ne)
  simp only [Measure.restrict_apply measurableSet_ball, inter_comm] at h
  exact h

lemma total (hs : NullMeasurableSet s volume) (x : E n) {r : ℝ} (hr : 0 < r) :
    frac s x r + volume (ball x r \ s) / volume (ball x r) = 1 := by
  rw [frac, ← ENNReal.add_div, inter_comm, measure_inter_add_sdiff₀ _ hs,
    ENNReal.div_self (measure_ball_pos volume x hr).ne' measure_ball_lt_top.ne]

lemma both (hs : NullMeasurableSet s volume) (x : E n) {a : ℝ≥0∞} (ha : a ≤ 2⁻¹)
    (h : a < limsup (frac s x) (𝓝[>] 0))
    (k : a < limsup (fun r => volume (ball x r \ s) / volume (ball x r)) (𝓝[>] 0))
    (ε : ℝ) (he : 0 < ε) :
    ∃ r ∈ Ioo 0 ε, a ≤ frac s x r ∧ a ≤ volume (ball x r \ s) / volume (ball x r) := by
  have e := eventually_mem_set.mpr (Ioo_mem_nhdsGT he)
  obtain ⟨u,hu,hu'⟩ := ((frequently_lt_of_lt_limsup (h := h)).and_eventually e).exists
  obtain ⟨v,hv,hv'⟩ := ((frequently_lt_of_lt_limsup (h := k)).and_eventually e).exists
  by_cases h' : a ≤ frac s x v
  · exact ⟨v,hv',h',hv.le⟩
  obtain ⟨r,hr,eq⟩ := isPreconnected_Ioo.intermediate_value hv' hu'
    (show ContinuousOn (frac s x) (Ioo 0 ε) from fun _ ht =>
      (fracCont x s ht.1).continuousWithinAt) (show a ∈ Icc _ _ from ⟨(lt_of_not_ge h').le,hu.le⟩)
  refine ⟨r,hr,eq.ge,ha.trans ?_⟩
  rw [← ENNReal.one_sub_inv_two, tsub_le_iff_right]
  exact (total hs x hr.1).ge.trans (by rw [eq,add_comm]; exact add_le_add_right ha _)

lemma inclusion [NeZero n] (ho : IsOpen Ω) (hs : HasLocallyFinitePerimeter Ω s)
    (hp : IsOutwardPolar s μ ν) : reducedBoundary μ ν ⊆ essentialBoundary Ω s := by
  intro x hx
  have ht := (perimeterBlowup ho hs hp x hx).2.2.2.2
  have hc : Tendsto (fun r => volume (ball x r \ s) / volume (ball x r)) (𝓝[>] 0)
      (𝓝 (1/2 : ℝ≥0∞)) := by
    have t := ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1 : ℝ≥0∞))) ht
      (Or.inl ENNReal.one_ne_top)
    rw [ENNReal.sub_half ENNReal.one_ne_top] at t
    apply t.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact ENNReal.sub_eq_of_eq_add_rev' ENNReal.one_ne_top
      (total hs.2.1 x (show 0 < r from hr)).symm
  exact ⟨hx.1.choose, ht.limsup_eq.symm ▸ (by simp : (0 : ℝ≥0∞) < 1/2),
    hc.limsup_eq.symm ▸ (by simp : (0 : ℝ≥0∞) < 1/2)⟩

lemma transfer {A : Set (E n)} {b : ℝ} {d : ℕ} (ho : IsOpen Ω)
    [μ.OuterRegular] (hb : 0 < b) (hA : A ⊆ Ω) (hz : μ.map Subtype.val A = 0)
    (hf : ∀ x ∈ A, ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ r < ε ∧
      ENNReal.ofReal b * ENNReal.ofReal r ^ d ≤ μ.map Subtype.val (ball x r)) :
    H d A = 0 := by
  have emb := MeasurableEmbedding.subtype_coe ho.measurableSet
  rw [emb.map_apply] at hz
  have ht : Tendsto (fun t : ℝ => ENNReal.ofReal t) (𝓝[>] 0) (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) from continuousWithinAt_id)
  have hC : c d * 10 ^ d ≠ ∞ := ENNReal.mul_ne_top (c_lt_top _).ne (by finiteness)
  have h := ENNReal.Tendsto.div (ENNReal.Tendsto.const_mul ht (Or.inr hC))
    (Or.inr (ENNReal.ofReal_pos.mpr hb).ne') tendsto_const_nhds (Or.inl ENNReal.ofReal_ne_top)
  rw [mul_zero,ENNReal.zero_div] at h
  apply nonpos_iff_eq_zero.mp
  apply ge_of_tendsto h
  filter_upwards [self_mem_nhdsWithin] with t ht'
  obtain ⟨U,hu,huo,hut⟩ := (Subtype.val ⁻¹' A : Set Ω).exists_isOpen_lt_of_lt
    (ENNReal.ofReal t) (hz.trans_lt (ENNReal.ofReal_pos.mpr ht'))
  have sub : A ⊆ Subtype.val '' U := fun x hx => ⟨⟨x,hA hx⟩,hu hx,rfl⟩
  refine (fineMassContent hb sub (ho.isOpenEmbedding_subtypeVal.isOpenMap _ huo) hf).trans ?_
  rw [emb.map_apply, Set.preimage_image_eq _ Subtype.val_injective]
  exact ENNReal.div_le_div_right (mul_le_mul_right hut.le _) _

lemma exceptional [NeZero n] (ho : IsOpen Ω) (hs : HasLocallyFinitePerimeter Ω s)
    (hp : IsOutwardPolar s μ ν) :
    H (n-1 : ℕ) (essentialBoundary Ω s \ reducedBoundary μ ν) = 0 := by
  have : μ.Regular := (PerimeterLimit.radon ho hp).2.2.1
  have hm : IsPerimeterMeasure s μ := by
    obtain ⟨_,_,D,hD,hμ,_⟩ := hp
    exact ⟨D,hD,hμ⟩
  let a (i : ℕ) : ℝ := 1 / (i + 1 : ℝ)
  let A (i : ℕ) := {x : E n | x ∈ Ω ∧ x ∉ reducedBoundary μ ν ∧
    ENNReal.ofReal (a i) ≤ 2⁻¹ ∧
    ENNReal.ofReal (a i) < limsup (frac s x) (𝓝[>] 0) ∧
    ENNReal.ofReal (a i) < limsup (fun r => volume (ball x r \ s) / volume (ball x r)) (𝓝[>] 0)}
  have hcover : essentialBoundary Ω s \ reducedBoundary μ ν ⊆ ⋃ i, A i := by
    rintro x ⟨⟨hx,h1,h2⟩,hn⟩
    have ht : Tendsto (fun i => ENNReal.ofReal (a i)) atTop (𝓝 0) := by
      simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal
        (show Tendsto a atTop (𝓝 0) from tendsto_one_div_add_atTop_nhds_zero_nat)
    obtain ⟨i,hi,hj,hk⟩ := ((ht.eventually (gt_mem_nhds (show (0 : ℝ≥0∞) < 2⁻¹ by simp))).and
      ((ht.eventually (gt_mem_nhds h1)).and (ht.eventually (gt_mem_nhds h2)))).exists
    exact mem_iUnion.mpr ⟨i,hx,hn,hi.le,hj,hk⟩
  refine measure_mono_null hcover (measure_iUnion_null fun i => ?_)
  obtain ⟨b,hb,hbound⟩ := phasePerimeter n (a i) (by unfold a; positivity)
  refine transfer (μ := μ) ho hb (fun _ hx => hx.1) ?_ ?_
  · rw [(deGiorgi ho hs hp).2.2.1,Measure.restrict_apply' (reducedBorel ho hs hp).1]
    exact measure_mono_null (t := ∅) (fun _ hx => (hx.1.2.1 hx.2).elim) measure_empty
  · intro x hx ε hε
    obtain ⟨δ,hδ,hsub⟩ := Metric.isOpen_iff.mp ho x hx.1
    obtain ⟨r,hr,h1,h2⟩ := both hs.2.1 x hx.2.2.1 hx.2.2.2.1 hx.2.2.2.2
      (min ε δ) (lt_min hε hδ)
    refine ⟨r,hr.1,hr.2.trans_le (min_le_left _ _),?_⟩
    rw [Measure.map_apply measurable_subtype_coe measurableSet_ball]
    exact hbound ho hs hm x r hr.1
      ((ball_subset_ball (hr.2.le.trans (min_le_right _ _))).trans hsub)
      (ENNReal.mul_le_of_le_div h1) (ENNReal.mul_le_of_le_div h2)

end Essential

theorem essentialBoundary_result : essentialBoundarySpec := by
  intro n inst Ω s ho hs μ ν hp
  refine ⟨Essential.inclusion ho hs hp, Essential.exceptional ho hs hp, ?_⟩
  rintro rfl
  obtain ⟨_,_,hr,he,_⟩ := bvJumps ho hs hp
  exact hr.trans he.symm

end A056
