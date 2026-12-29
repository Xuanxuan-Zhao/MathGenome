import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.Polygons
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.EulerDefect
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic.Abel

open Set Filter Topology MeasureTheory
namespace FourVolumes.EQ02
variable {E : Type*} [NormedAddCommGroup E] {B : Set (ℝ × E)}
  {f : ℝ → E → E} {M : ℝ}

theorem eulerDelta_tendsto (hf : BoundedFieldOn B f M) :
    Tendsto (eulerDelta B f M) (𝓝 0) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨d, hd, hu⟩ := Metric.uniformContinuousOn_iff.mp
    (hf.1.uniformContinuousOn_of_continuous hf.2.1) (ε / 2) (half_pos hε)
  have hm : Tendsto (fun x : ℝ => M * x) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := M)).mul (show Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0) from tendsto_id)
  filter_upwards [gt_mem_nhds hd, hm.eventually (gt_mem_nhds hd)] with x hx hmx
  have hn : 0 ≤ eulerDelta B f M x := by
    apply Real.sSup_nonneg
    rintro _ ⟨p, _, q, _, _, _, rfl⟩
    exact norm_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hn]
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  apply Real.sSup_le _ (half_pos hε).le
  rintro _ ⟨p, hp, q, hq, ht, hy, rfl⟩
  rw [← dist_eq_norm]
  apply (hu p hp q hq _).le
  rw [Prod.dist_eq, Real.dist_eq, dist_eq_norm]
  exact max_lt (ht.trans_lt hx) (hy.trans_lt hmx)

theorem eulerDelta_le_linear {I : Set ℝ} {K : Set E} {f : ℝ → E → E} {M H L h : ℝ}
    (hf : BoundedFieldOn (I ×ˢ K) f M) (hH : 0 ≤ H) (hL : 0 ≤ L) (hh : 0 ≤ h)
    (time : ∀ x ∈ K, ∀ t ∈ I, ∀ r ∈ I, ‖f t x - f r x‖ ≤ H * |t - r|)
    (state : ∀ t ∈ I, ∀ x ∈ K, ∀ y ∈ K, ‖f t x - f t y‖ ≤ L * ‖x - y‖) :
    eulerDelta (I ×ˢ K) f M h ≤ (H + L * M) * h := by
  apply Real.sSup_le _ (mul_nonneg (add_nonneg hH (mul_nonneg hL hf.2.2.1)) hh)
  rintro _ ⟨⟨t,x⟩, ⟨ht,hx⟩, ⟨r,y⟩, ⟨hr,hy⟩, ha, hb, rfl⟩
  rw [add_mul, mul_assoc]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (f r x) _).trans
    (add_le_add ((time x hx t ht r hr).trans (mul_le_mul_of_nonneg_left ha hH))
      ((state r hr x hx y hy).trans (mul_le_mul_of_nonneg_left hb hL)))

private theorem sample_le_delta (hf : BoundedFieldOn B f M) {p q : ℝ × E}
    (hp : p ∈ B) (hq : q ∈ B) {h : ℝ} (ht : |p.1 - q.1| ≤ h)
    (hx : ‖p.2 - q.2‖ ≤ M * h) :
    ‖f p.1 p.2 - f q.1 q.2‖ ≤ eulerDelta B f M h := by
  refine le_csSup ?_ ⟨p, hp, q, hq, ht, hx, rfl⟩
  refine ⟨M + M, ?_⟩
  rintro _ ⟨a, ha, b, hb, _, _, rfl⟩
  exact (norm_sub_le _ _).trans (add_le_add (hf.2.2.2 a ha) (hf.2.2.2 b hb))

namespace PolygonData
variable [NormedSpace ℝ E] {s b : ℝ}

private theorem node_mem (p : PolygonData E s b) (i : Fin (p.n + 1)) :
    p.node i ∈ Icc s b :=
  ⟨p.first.ge.trans (p.increasing.monotone (Fin.zero_le i)),
    (p.increasing.monotone (Fin.le_last i)).trans p.last.le⟩

/-- Glue an increment estimate over all complete and partial edges. -/
private theorem glue (p : PolygonData E s b) (g : ℝ → E) (C : ℝ)
    (edgeBound : ∀ i : Fin p.n, ∀ x y : ℝ, p.node i.castSucc ≤ x → x ≤ y →
      y ≤ p.node i.succ → ‖g y - g x‖ ≤ C * (y - x))
    (x y : ℝ) (hx : s ≤ x) (hxy : x ≤ y) (hy : y ≤ b) :
    ‖g y - g x‖ ≤ C * (y - x) := by
  suffices h : ∀ j : Fin (p.n + 1), ∀ z : ℝ, x ≤ z → z ≤ p.node j →
      ‖g z - g x‖ ≤ C * (z - x) from h _ y hxy (hy.trans p.last.ge)
  intro j
  induction j using Fin.induction with
  | zero =>
    intro z hz h
    rw [p.first] at h
    simp [le_antisymm (h.trans hx) hz]
  | succ i ih =>
    intro z hz h
    rcases le_total z (p.node i.castSucc) with h'|h'
    · exact ih z hz h'
    rcases le_total (p.node i.castSucc) x with h''|h''
    · exact edgeBound i x z h'' hz h
    refine (norm_sub_le_norm_sub_add_norm_sub _ (g (p.node i.castSucc)) _).trans ?_
    refine (add_le_add (edgeBound i _ _ le_rfl h' h) (ih _ h'' le_rfl)).trans_eq ?_
    rw [← mul_add, sub_add_sub_cancel]

theorem euler_lipschitz {B : Set (ℝ × E)} {f : ℝ → E → E} {M s b : ℝ}
    (p : PolygonData E s b) (hf : BoundedFieldOn B f M) (he : p.IsForwardEuler f)
    (stay : ∀ t ∈ Icc s b, (t, p.path t) ∈ B) :
    ∀ t ∈ Icc s b, ∀ r ∈ Icc s b, ‖p.path t - p.path r‖ ≤ M * |t - r| := by
  have bound := p.glue p.path M (by
    intro i x y hx hxy hy
    have hv : ‖p.velocity i‖ ≤ M := by
      rw [he i]
      exact hf.2.2.2 _ (stay _ (p.node_mem _))
    rw [p.edge i y ⟨hx.trans hxy, hy⟩, p.edge i x ⟨hx, hxy.trans hy⟩,
      add_sub_add_left_eq_sub, ← sub_smul, sub_sub_sub_cancel_right, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hxy), mul_comm]
    exact mul_le_mul_of_nonneg_right hv (sub_nonneg.mpr hxy))
  intro t ht r hr
  rcases le_total r t with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact bound r t hr.1 h ht.2
  · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
    exact bound t r ht.1 h hr.2

private theorem step_le_mesh (p : PolygonData E s b) (i : Fin p.n) :
    p.node i.succ - p.node i.castSucc ≤ p.mesh := by
  apply Finset.le_max'
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)

theorem euler_residual [CompleteSpace E] {B : Set (ℝ × E)} {f : ℝ → E → E} {M s b : ℝ}
    (p : PolygonData E s b) (hf : BoundedFieldOn B f M) (he : p.IsForwardEuler f)
    (stay : ∀ t ∈ Icc s b, (t, p.path t) ∈ B) :
    ∀ t ∈ Icc s b, ‖p.path t - p.path s - ∫ r in s..t, f r (p.path r)‖ ≤
      (t - s) * eulerDelta B f M p.mesh := by
  have lip := p.euler_lipschitz hf he stay
  have hl : LipschitzOnWith ⟨M, hf.2.2.1⟩ p.path (Icc s b) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [dist_eq_norm, Real.dist_eq]
    exact lip x hx y hy
  let F := fun r => f r (p.path r)
  have hc : ContinuousOn F (Icc s b) :=
    hf.2.1.comp (continuousOn_id.prodMk hl.continuousOn) (fun x hx => stay x hx)
  have hi : ∀ x y : ℝ, s ≤ x → x ≤ y → y ≤ b → IntervalIntegrable F volume x y :=
    fun _ _ hx hxy hy => ContinuousOn.intervalIntegrable_of_Icc hxy
      (hc.mono (Icc_subset_Icc hx hy))
  let g := fun t => p.path t - ∫ r in s..t, F r
  intro t ht
  rw [mul_comm]
  suffices h : ‖g t - g s‖ ≤ eulerDelta B f M p.mesh * (t - s) by
    simpa only [g, F, intervalIntegral.integral_same, sub_zero,
      sub_right_comm (p.path t) _ (p.path s)] using h
  apply p.glue g _ _ s t le_rfl ht.1 ht.2
  intro i x y hx hxy hy
  have hsx := (p.node_mem i.castSucc).1.trans hx
  have hyb := hy.trans (p.node_mem i.succ).2
  have hstep : p.path y - p.path x = (y - x) • p.velocity i := by
    rw [p.edge i y ⟨hx.trans hxy, hy⟩, p.edge i x ⟨hx, hxy.trans hy⟩,
      add_sub_add_left_eq_sub, ← sub_smul, sub_sub_sub_cancel_right]
  have eq : g y - g x = ∫ r in x..y, p.velocity i - F r := by
    dsimp only [g]
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hi x y hsx hxy hyb),
      intervalIntegral.integral_const, ← hstep,
      ← intervalIntegral.integral_add_adjacent_intervals (hi s x le_rfl hsx (hxy.trans hyb))
        (hi x y hsx hxy hyb)]
    abel
  rw [eq, ← abs_of_nonneg (sub_nonneg.mpr hxy)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro r hr
  rw [uIoc_of_le hxy] at hr
  have hr' : r ∈ Icc s b := ⟨hsx.trans hr.1.le, hr.2.trans hyb⟩
  have ha : |p.node i.castSucc - r| ≤ p.mesh := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hx.trans hr.1.le))]
    exact (sub_le_sub (hr.2.trans hy) (le_refl (p.node i.castSucc))).trans (p.step_le_mesh i)
  rw [he i]
  exact sample_le_delta hf (stay _ (p.node_mem i.castSucc)) (stay r hr') ha
    ((lip _ (p.node_mem _) r hr').trans (mul_le_mul_of_nonneg_left ha hf.2.2.1))

end PolygonData
end FourVolumes.EQ02
