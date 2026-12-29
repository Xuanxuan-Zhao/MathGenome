import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.D03_09
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.InclusionLimit
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.D03_08
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.UniformConvergence

open Set Filter Metric
open scoped NNReal Topology
noncomputable section
namespace FourVolumes.EQ02.D03_09
universe u

theorem relativeLimit : _root_.Specs.FourVolumes.EQ02.D03_09.relativeLimit.{u} :=
  @InclusionLimit.polygonLimit.{u}

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {K : Set E} {F : E → Set E} {ξ : E} {ρ T : ℝ} {M : ℝ≥0}

omit [FiniteDimensional ℝ E] in
private theorem build (hc : CompactValuesOn K F) (hb : closedBall ξ ρ ⊆ K)
    (hv : ∀ y ∈ closedBall ξ ρ, ∀ v ∈ F y, ‖v‖ ≤ M)
    {d : ℝ} (hd : 0 < d) (n : ℕ) (hn : (M : ℝ) * (n * d) ≤ ρ) :
    ∃ (x : ℝ → E) (w : ℕ → E), x 0 = ξ ∧
      (∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ n * d → dist (x s) (x t) ≤ M * (t - s)) ∧
      ∀ i : ℕ, i < n → w i ∈ F (x (i * d)) ∧
        ∀ t ∈ Icc (i * d) ((i + 1 : ℝ) * d), x t = x (i * d) + (t - i * d) • w i := by
  induction n with
  | zero =>
    refine ⟨fun _ => ξ, fun _ => 0, rfl, ?_, by simp⟩
    intro s t _ h _
    rw [dist_self]
    exact mul_nonneg M.coe_nonneg (sub_nonneg.mpr h)
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul] at hn
    have h₀ : 0 ≤ (n : ℝ) * d := by positivity
    have h₁ := (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hd.le :
      (n : ℝ) * d ≤ n * d + d) M.coe_nonneg).trans hn
    obtain ⟨x, w, hx, hl, he⟩ := ih h₁
    have hmem : x (n * d) ∈ closedBall ξ ρ := by
      rw [mem_closedBall, dist_comm, ← hx]
      simpa using (hl 0 (n * d) le_rfl h₀ le_rfl).trans (by simpa using h₁ :
        (M : ℝ) * (n * d - 0) ≤ ρ)
    obtain ⟨v, hvF⟩ := (hc _ (hb hmem)).1
    let y := fun t : ℝ => if t ≤ n * d then x t else x (n * d) + (t - n * d) • v
    have left (t : ℝ) (ht : t ≤ n * d) : y t = x t := ite_eq_left ht
    have right (t : ℝ) (ht : n * d ≤ t) : y t = x (n * d) + (t - n * d) • v := by
      rcases ht.eq_or_lt with rfl | h
      · simp [y]
      · exact ite_eq_right h.not_ge
    have bound (s t : ℝ) (hs : n * d ≤ s) (hst : s ≤ t) :
        dist (y s) (y t) ≤ M * (t - s) := by
      rw [right s hs, right t (hs.trans hst), dist_comm, dist_add_left, dist_eq_norm,
        ← sub_smul, sub_sub_sub_cancel_right, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hst),
        mul_comm]
      exact mul_le_mul_of_nonneg_right (hv _ hmem _ hvF) (sub_nonneg.mpr hst)
    refine ⟨y, fun i => if i = n then v else w i, (left 0 h₀).trans hx, ?_, ?_⟩
    · intro s t hs hst _
      by_cases ht : t ≤ n * d
      · rw [left s (hst.trans ht), left t ht]
        exact hl s t hs hst ht
      by_cases h : n * d ≤ s
      · exact bound s t h hst
      have hs' := le_of_not_ge h
      have hfirst := hl s (n * d) hs hs' le_rfl
      rw [← left s hs', ← left _ le_rfl] at hfirst
      exact (dist_triangle _ (y (n * d)) _).trans ((add_le_add hfirst
        (bound _ t le_rfl (le_of_not_ge ht))).trans (by ring_nf; exact le_rfl))
    · intro i hi
      rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl | h
      · simp only [ite_true, left _ le_rfl]
        exact ⟨hvF, fun t ht => right t ht.1⟩
      have hi' : (i : ℝ) + 1 ≤ n := by exact_mod_cast h
      have hle := mul_le_mul_of_nonneg_right hi' hd.le
      simp only [ite_eq_right h.ne, left _ (mul_le_mul_of_nonneg_right (by linarith : (i : ℝ) ≤ n) hd.le)]
      exact ⟨(he i h).1, fun t ht => (left _ (ht.2.trans hle)).trans ((he i h).2 t ht)⟩

private theorem extractPath (p : ℕ → ℝ → E)
    (hb : ∀ n, MapsTo (p n) (Icc 0 T) (closedBall ξ ρ))
    (hl : ∀ n, LipschitzOnWith M (p n) (Icc 0 T)) :
    ∃ (φ : ℕ → ℕ) (x : ℝ → E), StrictMono φ ∧
      TendstoUniformlyOn (p ∘ φ) x atTop (Icc 0 T) := by
  classical
  let q : ℕ → BoundedContinuousFunction (Icc 0 T) E := fun n =>
    BoundedContinuousFunction.mkOfCompact ⟨_, (hl n).continuousOn.domRestrict⟩
  have hq : IsCompact (closure (range q)) := by
    apply BoundedContinuousFunction.arzela_ascoli _ (isCompact_closedBall ξ ρ)
    · rintro _ t ⟨n, rfl⟩
      exact hb n t.property
    · apply UniformEquicontinuous.equicontinuous
      apply LipschitzWith.uniformEquicontinuous _ M
      rintro ⟨_, n, rfl⟩
      exact lipschitzOnWith_iff_restrict.mp (hl n)
  obtain ⟨g, _, φ, hφ, hg⟩ := hq.tendsto_subseq (x := q)
    (fun n => subset_closure (mem_range_self n))
  let x := fun t : ℝ => if ht : t ∈ Icc 0 T then g ⟨t, ht⟩ else ξ
  refine ⟨φ, x, hφ, tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mpr ?_⟩
  rw [show x ∘ (@Subtype.val ℝ (· ∈ Icc 0 T)) = ⇑g by
    funext t; exact dif_pos t.property]
  exact BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hg

private theorem polygon (hc : CompactValuesOn K F) (hb : closedBall ξ ρ ⊆ K)
    (hv : ∀ y ∈ closedBall ξ ρ, ∀ v ∈ F y, ‖v‖ ≤ M)
    (hT : 0 < T) (ht : (M : ℝ) * T ≤ ρ) (n : ℕ) (hn : 0 < n) :
    ∃ p : PolygonData E 0 T, p.path 0 = ξ ∧ MapsTo p.path (Icc 0 T) (closedBall ξ ρ) ∧
      LipschitzOnWith M p.path (Icc 0 T) ∧
      ∀ i : Fin p.n, ∀ t ∈ Ioo (p.node i.castSucc) (p.node i.succ),
        ∃ z ∈ K, dist z (p.path t) ≤ (M : ℝ) * (T / n) ∧
          ∃ v ∈ F z, dist (p.velocity i) v ≤ (M : ℝ) * (T / n) := by
  let d := T / n
  have hd : 0 < d := by unfold d; positivity
  have hend : n * d = T := mul_div_cancel₀ T (by positivity : (n : ℝ) ≠ 0)
  obtain ⟨x, w, hx, hl, he⟩ := build hc hb hv hd n (by rw [hend]; exact ht)
  rw [hend] at hl
  have hm : MapsTo x (Icc 0 T) (closedBall ξ ρ) := by
    intro t h
    rw [mem_closedBall, dist_comm, ← hx]
    have h' := hl 0 t le_rfl h.1 h.2
    rw [sub_zero] at h'
    exact h'.trans ((mul_le_mul_of_nonneg_left h.2 M.coe_nonneg).trans ht)
  let p : PolygonData E 0 T := {
    n := n
    node := fun i => i.val * d
    first := by simp
    last := hend
    increasing := by
      intro i j hij
      exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) hd
    path := x
    velocity := fun i => w i
    edge := by
      intro i
      simpa using (he i.val i.isLt).2 }
  refine ⟨p, hx, hm, ?_, ?_⟩
  · apply LipschitzOnWith.of_dist_le_mul
    intro s hs t h
    rcases le_total s t with hst | hts
    · rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)]
      exact hl s t hs.1 hst h.2
    · rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hts)]
      exact hl t s h.1 hts hs.2
  · intro i t h
    let a := (i.val : ℝ) * d
    have ha : 0 ≤ a := by unfold a; positivity
    have hat : a < t := h.1
    have ht' : t < a + d := by
      have hh : t < (↑(i.val + 1) : ℝ) * d := h.2
      simpa [a, add_mul] using hh
    have hT' := h.2.trans_le ((p.increasing.monotone (Fin.le_last _)).trans p.last.le)
    refine ⟨x a, hb (hm ⟨ha, hat.le.trans hT'.le⟩), ?_, w i.val, (he _ i.isLt).1, ?_⟩
    · exact (hl a t ha hat.le hT'.le).trans
        (mul_le_mul_of_nonneg_left (by linarith : t - a ≤ d) M.coe_nonneg)
    · change dist (w i.val) (w i.val) ≤ (M : ℝ) * d
      rw [dist_self]
      positivity

theorem solutionInBall {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Set E} {F : E → Set E}
    (hc : CompactValuesOn K F) (hv : ConvexValuesOn K F) (hu : InclusionUSCOn K F)
    {ξ : E} {ρ T : ℝ} {M : ℝ≥0} (hb : closedBall ξ ρ ⊆ K)
    (hs : ∀ y ∈ closedBall ξ ρ, ∀ v ∈ F y, ‖v‖ ≤ M)
    (hT : 0 < T) (ht : T < ρ / (M + 1 : ℝ)) :
    ∃ x : ℝ → E, x 0 = ξ ∧ MapsTo x (Icc 0 T) (closedBall ξ ρ) ∧
      LipschitzOnWith M x (Icc 0 T) ∧ InclusionPath K F (Icc 0 T) x := by
  have hρ : (M : ℝ) * T ≤ ρ := by
    rw [lt_div_iff₀ (by positivity)] at ht
    nlinarith
  choose p hp hm hl ha using fun n : ℕ => polygon hc hb hs hT hρ (n+1) (Nat.succ_pos n)
  obtain ⟨φ, x, hφ, hx⟩ := extractPath (fun n => (p n).path) hm hl
  have hmx : MapsTo x (Icc 0 T) (closedBall ξ ρ) := by
    intro t h
    exact isClosed_closedBall.mem_of_tendsto (hx.tendsto_at h)
      (Eventually.of_forall fun m => hm (φ m) h)
  refine ⟨x, ?_, hmx, ?_, ?_⟩
  · have h := hx.tendsto_at (show (0 : ℝ) ∈ Icc 0 T from ⟨le_rfl, hT.le⟩)
    simp only [Function.comp_apply, hp] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  · apply LipschitzOnWith.of_dist_le_mul
    intro s h r hr
    exact le_of_tendsto ((hx.tendsto_at h).dist (hx.tendsto_at hr))
      (Eventually.of_forall fun m => lipschitzOnWith_iff_dist_le_mul.mp (hl (φ m)) s h r hr)
  · have he : Tendsto (fun m => (M : ℝ) * (T / ↑(φ m + 1))) atTop (𝓝 0) := by
      have h := (tendsto_const_div_atTop_nhds_zero_nat T).comp
        ((tendsto_add_atTop_nat 1).comp hφ.tendsto_atTop)
      simpa only [Function.comp_def, mul_zero] using h.const_mul (M : ℝ)
    exact (InclusionLimit.polygonLimit hc hv hu (p ∘ φ) he (fun m => ha (φ m))
      (fun m => hl (φ m)) hx (fun _ h => hb (hmx h))).1

theorem localForward (ho : IsOpen K) (hc : CompactValuesOn K F) (hv : ConvexValuesOn K F)
    (hu : InclusionUSCOn K F) (ξ : E) (hξ : ξ ∈ K) :
    ∃ T : ℝ, 0 < T ∧ ∃ x : ℝ → E, x 0 = ξ ∧ InclusionPath K F (Icc 0 T) x := by
  obtain ⟨R, hR⟩ := ((D03_08.closingGraph hc).mp hu).2 ξ hξ
  have hK := ho.mem_nhds hξ
  rw [nhdsWithin_eq_nhds.mpr hK] at hR
  obtain ⟨ρ, hρ, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem hK hR)
  let M := R.toNNReal
  have hp : 0 < ρ / (M + 1 : ℝ) := by positivity
  obtain ⟨T, hT, ht⟩ := exists_between hp
  obtain ⟨x, hx, _, _, h⟩ := solutionInBall hc hv hu (ξ := ξ) (M := M)
    (fun _ hy => (hb hy).1)
    (fun _ hy v h => ((hb hy).2 v h).trans (Real.le_coe_toNNReal R)) hT ht
  exact ⟨T, hT, x, hx, h⟩

end FourVolumes.EQ02.D03_09
