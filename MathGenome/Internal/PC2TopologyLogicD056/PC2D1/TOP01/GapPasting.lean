import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.GapPasting
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.TOP01.CantorGaps

open Set Filter Topology
namespace PC2D1.TOP01.GapPasting
open CantorGaps
universe u

private theorem outside (t : unitInterval) (h : t.val ∉ cantorSet) :
    ∃ i, t.val ∈ gap i := by
  rw [← mem_iUnion, ← CantorGaps.complement]
  exact ⟨t.property, h⟩

private theorem inside (i : Index) {t : unitInterval} (h : t.val ∈ gap i) :
    t.val ∉ cantorSet := by
  have hm : t.val ∈ ⋃ j, gap j := mem_iUnion.mpr ⟨i, h⟩
  rw [← CantorGaps.complement] at hm
  exact hm.2

theorem paste : Specs.paste.{u} := by
  classical
  intro X _ g hg e p small
  let q (i : Index) (t : unitInterval) :=
    (p i).extend ((t.val - lo i) / (hi i - lo i))
  have cq (i : Index) : Continuous (q i) :=
    (p i).continuous_extend.comp ((continuous_subtype_val.sub continuous_const).div_const _)
  let F (t : unitInterval) :=
    if h : t.val ∈ cantorSet then g ⟨t.val, h⟩ else q (outside t h).choose t
  have onC (t : unitInterval) (h : t.val ∈ cantorSet) : F t = g ⟨t.val, h⟩ :=
    dite_eq_left h
  have onGap (i : Index) (t : unitInterval) (h : t.val ∈ gap i) : F t = q i t := by
    have hn := inside i (t := t) h
    have he : (outside t hn).choose = i := by
      by_contra ne
      exact disjoint_left.mp (disjointGaps ne) (outside t hn).choose_spec h
    unfold F
    rw [dite_eq_right hn, he]
  have onClosed (i : Index) (t : unitInterval) (h : t.val ∈ Icc (lo i) (hi i)) :
      F t = q i t := by
    rcases h.1.eq_or_lt with ha | ha
    · have ht : t.val ∈ cantorSet := ha ▸ (e i).1
      rw [onC t ht]
      unfold q
      conv_rhs => rw [← ha, sub_self, zero_div, Path.extend_zero]
      exact congrArg g (Subtype.ext ha.symm)
    rcases h.2.eq_or_lt with hb | hb
    · have ht : t.val ∈ cantorSet := hb.symm ▸ (e i).2
      rw [onC t ht]
      unfold q
      conv_rhs => rw [hb, div_self (sub_pos.mpr (lengths i).2).ne', Path.extend_one]
      exact congrArg g (Subtype.ext hb)
    exact onGap i t ⟨ha, hb⟩
  refine ⟨F, continuous_iff_continuousAt.mpr ?_, fun t => onC _ t.property, onClosed⟩
  intro t
  by_cases ht : t.val ∈ cantorSet
  swap
  · obtain ⟨i, hi⟩ := outside t ht
    apply (cq i).continuousAt.congr
    filter_upwards [continuous_subtype_val.continuousAt (isOpen_Ioo.mem_nhds hi)]
      with s hs using (onGap i s hs).symm
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨r, hr, gr⟩ := Metric.continuousAt_iff.mp (hg.continuousAt (x := ⟨t.val, ht⟩))
    (ε / 2) (half_pos hε)
  obtain ⟨δ, hd, sd⟩ := small (ε / 2) (half_pos hε)
  have large : ∀ᶠ s in 𝓝 t, ∀ i ∈ {i : Index | min δ (r / 2) ≤ hi i - lo i},
      s.val ∈ gap i → dist (F s) (F t) < ε := by
    apply (eventually_all_finite (finiteLarge _ (lt_min hd (half_pos hr)))).mpr
    intro i _
    by_cases h : t.val ∈ Icc (lo i) (hi i)
    · filter_upwards [Metric.tendsto_nhds.mp (cq i).continuousAt ε hε] with s hs
      intro hs'
      rw [onGap i s hs', onClosed i t h]
      exact hs
    · have hn : ∀ᶠ s in 𝓝 t, s.val ∉ Icc (lo i) (hi i) :=
        continuous_subtype_val.continuousAt (isClosed_Icc.isOpen_compl.mem_nhds h)
      filter_upwards [hn] with s hs using fun h' => (hs (Ioo_subset_Icc_self h')).elim
  filter_upwards [large, Metric.ball_mem_nhds t (half_pos hr)] with s hs hst
  change dist s.val t.val < r / 2 at hst
  by_cases hc : s.val ∈ cantorSet
  · rw [onC s hc, onC t ht]
    exact (gr (x := ⟨s.val, hc⟩) (hst.trans (half_lt_self hr))).trans (half_lt_self hε)
  obtain ⟨i, hi'⟩ := outside s hc
  rcases le_or_gt (min δ (r / 2)) (hi i - lo i) with hl | hl
  · exact hs i hl hi'
  obtain ⟨hd', hr'⟩ := lt_min_iff.mp hl
  have near : dist (lo i) t.val < r := by
    apply lt_of_le_of_lt (dist_triangle _ s.val _)
    rw [dist_comm (lo i), Real.dist_eq, abs_of_pos (sub_pos.mpr hi'.1)]
    linarith [hi'.2]
  rw [onGap i s hi', onC t ht]
  apply lt_of_le_of_lt (dist_triangle _ (g ⟨lo i, (e i).1⟩) _)
  have hm : q i s ∈ range (p i) := by
    rw [← Path.extend_range]
    exact ⟨_, rfl⟩
  have hb := (isCompact_range (p i).continuous).isBounded
  have h₁ := (Metric.dist_le_diam_of_mem hb hm (p i).source_mem_range).trans_lt (sd i hd')
  exact (add_lt_add h₁ (gr (x := ⟨lo i, (e i).1⟩) near)).trans_eq (add_halves ε)

end PC2D1.TOP01.GapPasting
