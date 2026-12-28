import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.C04_06
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.CompactGap
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.Linarith

open Set Filter Topology
namespace FourVolumeAnalysis.AN17
universe u v

theorem boundaryGap_pos {X : Type u} [NormedAddCommGroup X] {U : Set X}
    {T : Icc (0 : ℝ) 1 × ↥(closure U) → X}
    (h : CompactHomotopy U T)
    (hne : ∀ (t : Icc (0 : ℝ) 1) (x : ↥(frontier U)),
      x.val ≠ T (t, ⟨x.val, frontier_subset_closure x.property⟩)) :
    0 < boundaryGap U T := by
  let A := {p : Icc (0 : ℝ) 1 × ↥(closure U) | p.2.val ∈ frontier U}
  have hc : IsClosed A := isClosed_frontier.preimage
    (continuous_subtype_val.comp continuous_snd)
  have hg := compactHomotopy_gap_pos h hc (fun p hp => hne p.1 ⟨_, hp⟩)
  refine hg.trans_le (le_iInf fun t => le_iInf fun x => ?_)
  exact iInf_le (fun p : A => ‖p.val.2.val - T p.val‖ₑ)
    ⟨(t, ⟨x.val, frontier_subset_closure x.property⟩), x.property⟩

theorem compactMap_approximation {D : Type u} [TopologicalSpace D] {X : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {T : D → X} (h : CompactMap T)
    (ε : ℝ) (he : 0 < ε) :
    ∃ (s : Finset X) (E : Submodule ℝ X) (P : D → X),
      (↑s : Set X) ⊆ closure (range T) ∧ FiniteDimensional ℝ E ∧
      IsCompact (convexHull ℝ (↑s : Set X)) ∧ convexHull ℝ (↑s : Set X) ⊆ E ∧
      Continuous P ∧ range P ⊆ convexHull ℝ (↑s : Set X) ∧
      ∀ x, ‖P x - T x‖ ≤ ε / 2 := by
  classical
  obtain ⟨a, ha, hf, hc⟩ := finite_cover_balls_of_compact h.2 (half_pos he)
  let s := hf.toFinset
  have hs : (s : Set X) = a := hf.coe_toFinset
  let w (x : D) (z : X) := max 0 (ε / 2 - dist (T x) z)
  let b (x : D) := ∑ z ∈ s, w x z
  have hw (x : D) (z : X) : 0 ≤ w x z := le_max_left ..
  have hb (x : D) : 0 < b x := by
    obtain ⟨z, hz, hd⟩ := mem_iUnion₂.mp (hc (subset_closure (mem_range_self x)))
    exact Finset.sum_pos' (fun z _ => hw x z)
      ⟨z, hf.mem_toFinset.mpr hz, lt_max_of_lt_right (sub_pos.mpr hd)⟩
  let c (x : D) (z : X) := w x z / b x
  have hn (x : D) (z : X) : 0 ≤ c x z := div_nonneg (hw x z) (hb x).le
  have ho (x : D) : ∑ z ∈ s, c x z = 1 := by
    unfold c
    rw [← Finset.sum_div]
    exact div_self (hb x).ne'
  let E := Submodule.span ℝ (s : Set X)
  let P (x : D) := ∑ z ∈ s, c x z • z
  refine ⟨s, E, P, hs ▸ ha, FiniteDimensional.span_of_finite ℝ s.finite_toSet,
    s.finite_toSet.isCompact_convexHull ℝ, convexHull_min Submodule.subset_span E.convex,
    ?_, ?_, ?_⟩
  · have ht := h.1
    have hwc (z : X) : Continuous (fun x => w x z) := by unfold w; fun_prop
    have hbc : Continuous b := continuous_finsetSum _ (fun z _ => hwc z)
    exact continuous_finsetSum _ fun z _ =>
      ((hwc z).div hbc (fun x => (hb x).ne')).smul continuous_const
  · rintro _ ⟨x, rfl⟩
    exact (convex_convexHull ℝ (s : Set X)).sum_mem (z := id)
      (fun z _ => hn x z) (ho x) (fun _ hz => subset_convexHull ℝ _ hz)
  · intro x
    rw [← dist_eq_norm_sub, ← Metric.mem_closedBall]
    have near (z : X) (hz : c x z ≠ 0) : z ∈ Metric.closedBall (T x) (ε / 2) := by
      rw [Metric.mem_closedBall, dist_comm]
      by_contra! hfar
      exact hz (by simp [c, w, max_eq_left (sub_nonpos.mpr hfar.le)])
    unfold P
    rw [← Finset.sum_filter_of_ne (p := fun z => c x z ≠ 0)
      (fun z _ hne hz => hne (by rw [hz, zero_smul]))]
    exact (convex_closedBall _ _).sum_mem (z := id) (fun z _ => hn x z)
      (by rw [Finset.sum_filter_of_ne (fun _ _ h => h), ho])
      (fun z hz => near z (Finset.mem_filter.mp hz).2)

namespace SliceExample
noncomputable section

abbrev H := lp (fun _ : ℕ => ℝ) 2
abbrev B := Metric.closedBall (0 : H) 1
abbrev I := Icc (0 : ℝ) 1
private def e (n : ℕ) : H := lp.single 2 n (1 : ℝ)
private def center (n : ℕ) : H := (1/2 : ℝ) • e n

private theorem sep {i j : ℕ} (h : i ≠ j) : 1 ≤ dist (e i) (e j) := by
  rw [dist_eq_norm_sub]
  simpa [e, lp.coeFn_sub, lp.single_apply, h] using
    lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0) (e i - e j) i

private theorem csep {i j : ℕ} (h : i ≠ j) : 1/2 ≤ dist (center i) (center j) := by
  unfold center
  rw [dist_eq_norm_sub, ← smul_sub, norm_smul, ← dist_eq_norm_sub, Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0 : ℝ) < 1/2)]
  linarith [sep h]

private def time (n : ℕ) (t : I) : ℝ := max 0 (1 - |3 * ((2 : ℝ)^n * t.val - 1)|)
private def space (n : ℕ) (x : B) : ℝ := max 0 (1 - 8 * dist x.val (center n))
private def term (n : ℕ) (p : I × ↥B) : H := (time n p.1 * space n p.2) • e n
private def T (p : I × ↥B) : H := ∑' n, term n p

private theorem disjointTime (t : I) {i j : ℕ} (h : i < j)
    (hi : time i t ≠ 0) (hj : time j t ≠ 0) : False := by
  have bound (n : ℕ) (hn : time n t ≠ 0) : |3 * ((2 : ℝ)^n * t.val - 1)| < 1 := by
    by_contra! h'
    exact hn (max_eq_left (sub_nonpos.mpr h'))
  have hpow := mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.succ_le_of_lt h)) t.property.1
  rw [pow_succ, mul_right_comm] at hpow
  linarith [(abs_lt.mp (bound i hi)).1, (abs_lt.mp (bound j hj)).2]

private theorem slice (t : I) : ∃ i, ∀ x : B, T (t, x) = term i (t, x) := by
  suffices ∃ i, ∀ j, j ≠ i → time j t = 0 by
    obtain ⟨i, hi⟩ := this
    exact ⟨i, fun x => tsum_eq_single i (fun j hj => by simp [term, hi j hj])⟩
  by_cases h : ∃ i, time i t ≠ 0
  · obtain ⟨i, hi⟩ := h
    refine ⟨i, fun j hj => by_contra fun hn => ?_⟩
    rcases lt_or_gt_of_ne hj with hji|hij
    · exact disjointTime t hji hn hi
    · exact disjointTime t hij hi hn
  · exact ⟨0, fun j _ => by_contra fun hn => h ⟨j, hn⟩⟩

private theorem localIndex (x : B) : ∃ i, ∀ j, j ≠ i → 1/4 ≤ dist x.val (center j) := by
  by_cases h : ∃ i, dist x.val (center i) < 1/4
  · obtain ⟨i, hi⟩ := h
    refine ⟨i, fun j hj => ?_⟩
    rw [dist_comm] at hi
    linarith [csep (Ne.symm hj), dist_triangle (center i) x.val (center j)]
  · push Not at h
    exact ⟨0, fun j _ => h j⟩

private theorem cont : Continuous T := by
  rw [continuous_iff_continuousAt]
  intro p
  obtain ⟨i, hi⟩ := localIndex p.2
  have hc : Continuous (term i) := by unfold term time space; fun_prop
  apply hc.continuousAt.congr
  have hv : Continuous (fun q : I × ↥B => q.2.val) := continuous_subtype_val.comp continuous_snd
  filter_upwards [hv.continuousAt (x := p) (Metric.ball_mem_nhds p.2.val
    (by norm_num : (0 : ℝ) < 1/8))] with q hq
  change dist q.2.val p.2.val < 1/8 at hq
  symm
  apply tsum_eq_single i
  intro j hj
  have hs : space j q.2 = 0 := by
    apply max_eq_left
    rw [dist_comm] at hq
    linarith [hi j hj, dist_triangle p.2.val q.2.val (center j)]
  simp [term, hs]

private theorem compactSlice (t : I) : CompactMap (fun x => T (t, x)) := by
  refine ⟨cont.comp (continuous_const.prodMk continuous_id), ?_⟩
  obtain ⟨i, hi⟩ := slice t
  apply (isCompact_Icc.image (show Continuous (fun a : ℝ => (time i t * a) • e i)
    by fun_prop) : IsCompact ((fun a : ℝ => (time i t * a) • e i) '' Icc 0 1)).closure_of_subset
  rintro _ ⟨x, rfl⟩
  refine ⟨space i x, ⟨le_max_left .., max_le zero_le_one ?_⟩, (hi x).symm⟩
  exact sub_le_self _ (mul_nonneg (by norm_num) dist_nonneg)

private theorem hits (n : ℕ) : e n ∈ range T := by
  let t : I := ⟨((2 : ℝ)^n)⁻¹, inv_nonneg.mpr (by positivity),
    inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))⟩
  have ht : time n t = 1 := by
    simp [time, t]
  have hm : center n ∈ B := by
    rw [Metric.mem_closedBall, dist_zero_right, center, norm_smul, e,
      lp.norm_single (by norm_num)]
    norm_num
  let x : B := ⟨center n, hm⟩
  refine ⟨(t, x), ?_⟩
  unfold T
  rw [tsum_eq_single n]
  · simp [term, ht, space, x]
  · intro j hj
    have hs : space j x = 0 := by
      apply max_eq_left
      change 1 - 8 * dist (center n) (center j) ≤ 0
      linarith [csep (Ne.symm hj)]
    simp [term, hs]

private theorem noncompact : ¬ IsCompact (closure (range T)) := by
  intro hc
  obtain ⟨x, _, φ, hφ, hx⟩ := hc.tendsto_subseq (x := e)
    (fun n => subset_closure (hits n))
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hx.cauchySeq 1 one_pos
  exact (sep (hφ (Nat.lt_succ_self N)).ne).not_gt
    (hN N le_rfl (N+1) (Nat.le_succ N))

end
end SliceExample

open SliceExample in
theorem sliceCompact_not_joint :
    ∃ F : Icc (0 : ℝ) 1 × ↥B → H, Continuous F ∧
      (∀ t, CompactMap (fun x => F (t, x))) ∧
      (∀ n : ℕ, lp.single 2 n (1 : ℝ) ∈ range F) ∧
      ¬ IsCompact (closure (range F)) :=
  ⟨T, cont, compactSlice, hits, noncompact⟩

end FourVolumeAnalysis.AN17
