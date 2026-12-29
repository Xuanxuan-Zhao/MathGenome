import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.InclusionLimit
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.ACVector
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.Polygons
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.Inclusions
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

open Set Filter MeasureTheory
open scoped Topology Pointwise NNReal
noncomputable section
namespace FourVolumes.EQ02.InclusionLimit
universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {K : Set E} {F : E → Set E} {a b : ℝ} {x : ℝ → E}

private theorem average {s r : ℝ} (hsr : s < r) (hac : AbsolutelyContinuousOnInterval x s r)
    {S : Set E} (hc : Convex ℝ S) (hcl : IsClosed S)
    (hv : ∀ᵐ t ∂volume.restrict (Ioc s r), ∃ v ∈ S, HasDerivAt x v t) :
    (r - s)⁻¹ • (x r - x s) ∈ S := by
  let _ := FiniteDimensional.complete ℝ E
  obtain ⟨v, hd, hp⟩ := ACVector.ac_recovery hac
  obtain ⟨hi, he⟩ := hp s left_mem_uIcc r right_mem_uIcc
  rw [uIcc_of_le hsr.le] at hd
  have hm : ∀ᵐ t ∂volume.restrict (Ioc s r), v t ∈ S := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hd, hv] with t ht ht'
    obtain ⟨w, hw, hw'⟩ := ht'
    exact (ht.unique hw').symm ▸ hw
  have h0 : volume (Ioc s r) ≠ 0 := by simp [Real.volume_Ioc, hsr]
  have h := hc.set_average_mem hcl h0 (measure_Ioc_lt_top.ne) hm hi.1
  rw [setAverage_eq, Real.volume_real_Ioc_of_le hsr.le] at h
  rw [he, add_sub_cancel_left, intervalIntegral.integral_of_le hsr.le]
  exact h

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem shrink {v : E} {S : Set E} (hc : IsCompact S)
    (h : ∀ ε : ℝ, 0 < ε → v ∈ S + Metric.closedBall (0 : E) ε) : v ∈ S := by
  rw [← hc.isClosed.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨w, hw, u, hu, he⟩ := h (ε/2) (half_pos hε)
  refine ⟨w, hw, ?_⟩
  rw [← he, dist_eq_norm, add_sub_cancel_left]
  exact lt_of_le_of_lt (by simpa using Metric.mem_closedBall.mp hu : ‖u‖ ≤ ε/2) (half_lt_self hε)

private def Approx (K : Set E) (F : E → Set E) (I : Set ℝ) (x : ℝ → E) (e : ℝ) : Prop :=
  ∀ᵐ t ∂volume.restrict I, ∃ w, HasDerivAt x w t ∧
    ∃ z ∈ K, dist z (x t) ≤ e ∧ ∃ v ∈ F z, dist w v ≤ e

omit [FiniteDimensional ℝ E] in
private theorem exactApprox (h : InclusionPath K F (Icc a b) x) :
    Approx K F (Icc a b) x 0 := by
  unfold Approx
  filter_upwards [ae_restrict_mem measurableSet_Icc, h.2.2.2.2] with t ht hd
  obtain ⟨v, hv, hd⟩ := hd
  exact ⟨v, hd, x t, h.2.2.1 ht, (dist_self _).le, v, hv, (dist_self _).le⟩

private def Estimates (F : E → Set E) (I : Set ℝ) (x : ℝ → E) (y : ℕ → ℝ → E) : Prop :=
  ∀ t ∈ I, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ᶠ m in atTop, ∀ s ∈ I, ∀ r ∈ I, s < r →
      dist s t < δ → dist r t < δ →
      (r - s)⁻¹ • (y m r - y m s) ∈ F (x t) + Metric.closedBall (0 : E) ε

/-- Uniform control of all subsegments near a fixed time, before taking limits. -/
private theorem estimates (hc : CompactValuesOn K F) (hv : ConvexValuesOn K F)
    (hu : InclusionUSCOn K F) {y : ℕ → ℝ → E} {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (ha : ∀ m, Approx K F (Icc a b) (y m) (e m))
    (hac : ∀ m, LocallyACOn (Icc a b) (y m))
    (hy : TendstoUniformlyOn y x atTop (Icc a b)) (hx : MapsTo x (Icc a b) K)
    (hcont : ContinuousOn x (Icc a b)) : Estimates F (Icc a b) x y := by
  let _ := FiniteDimensional.proper ℝ E
  intro t ht ε hε
  obtain ⟨ρ, hρ, hsub⟩ := Metric.mem_nhdsWithin_iff.mp (hu _ (hx ht) _ (half_pos hε))
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousWithinAt_iff.mp (hcont t ht) (ρ/3) (by positivity)
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hy (ρ/3) (by positivity),
    he.eventually (gt_mem_nhds (show (0:ℝ) < ρ/3 by positivity)),
    he.eventually (gt_mem_nhds (half_pos hε))] with m hm heρ heε
  intro s hs r hr hsr hst hrt
  have hI : Icc s r ⊆ Icc a b := Icc_subset_Icc hs.1 hr.2
  apply average hsr (hac m s r (by rwa [uIcc_of_le hsr.le]))
    ((hv _ (hx ht)).add (convex_closedBall _ _))
    (((hc _ (hx ht)).2.add (isCompact_closedBall _ _)).isClosed)
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Icc_self.trans hI) (ha m)] with u hu' hau
  have huI := hI (Ioc_subset_Icc_self hu')
  have hut : dist u t < δ := by
    rw [Real.dist_eq, abs_lt] at hst hrt ⊢
    constructor <;> linarith [hu'.1, hu'.2]
  obtain ⟨w, hw, z, hz, hzw, v, hfv, hwv⟩ := hau
  have hz' : dist z (x t) < ρ := by
    linarith [dist_triangle z (y m u) (x u), dist_triangle z (x u) (x t),
      dist_comm (x u) (y m u), hm u huI, hd huI hut]
  have hmem : v ∈ F (x t) + (ε/2) • Metric.closedBall (0 : E) 1 := hsub ⟨hz', hz⟩ hfv
  rw [smul_unitClosedBall_of_nonneg (half_pos hε).le] at hmem
  obtain ⟨q, hq, d, hd', rfl⟩ := hmem
  refine ⟨w, ⟨q, hq, w - q, ?_, add_sub_cancel _ _⟩, hw⟩
  rw [Metric.mem_closedBall, dist_zero_right, ← dist_eq_norm]
  have hdq : dist (q + d) q ≤ ε/2 := by
    simpa [dist_eq_norm] using Metric.mem_closedBall.mp hd'
  linarith [dist_triangle w (q+d) q]

omit [FiniteDimensional ℝ E] in
private theorem polygonApprox (p : PolygonData E a b) {e : ℝ}
    (ha : ∀ i : Fin p.n, ∀ t ∈ Ioo (p.node i.castSucc) (p.node i.succ),
      ∃ z ∈ K, dist z (p.path t) ≤ e ∧ ∃ v ∈ F z, dist (p.velocity i) v ≤ e) :
    Approx K F (Icc a b) p.path e := by
  classical
  have hn : ∀ᵐ t ∂(volume : Measure ℝ), t ∉ range p.node :=
    by simpa only [ae_iff, not_not, ofPred_mem_eq] using (Set.finite_range p.node).countable.measure_zero (volume : Measure ℝ)
  unfold Approx
  filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hn] with t ht hnt
  have hne : ∀ j, p.node j ≠ t := fun j hj => hnt ⟨j, hj⟩
  let S := Finset.univ.filter (fun j => p.node j < t)
  have hs : (0 : Fin (p.n+1)) ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_ne (p.first.le.trans ht.1) (hne _)⟩
  obtain ⟨j, hj, hmax⟩ := S.exists_max_image id ⟨_, hs⟩
  have hjt := (Finset.mem_filter.mp hj).2
  obtain ⟨i, rfl⟩ := Fin.eq_castSucc_of_ne_last (show j ≠ Fin.last p.n by
    rintro rfl
    exact (not_lt_of_ge (ht.2.trans p.last.ge)) hjt)
  have hti : t < p.node i.succ := by
    apply lt_of_le_of_ne _ (hne _).symm
    by_contra! h
    exact (not_le_of_gt Fin.castSucc_lt_succ)
      (hmax i.succ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
  refine ⟨p.velocity i, ?_, ha i t ⟨hjt, hti⟩⟩
  have hd := (((hasDerivAt_id' t).sub_const (p.node i.castSucc)).smul_const
    (p.velocity i)).const_add (p.path (p.node i.castSucc))
  rw [one_smul] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hjt hti] with u hu
  exact p.edge i u (Ioo_subset_Icc_self hu)

private theorem commonLimit (hc : CompactValuesOn K F) (hv : ConvexValuesOn K F)
    (hu : InclusionUSCOn K F) (hab : a ≤ b) {y : ℕ → ℝ → E} {e : ℕ → ℝ}
    (he : Tendsto e atTop (𝓝 0)) (ha : ∀ m, Approx K F (Icc a b) (y m) (e m))
    {L : ℝ≥0} (hl : ∀ m, LipschitzOnWith L (y m) (Icc a b))
    (hy : TendstoUniformlyOn y x atTop (Icc a b)) (hx : MapsTo x (Icc a b) K) :
    InclusionPath K F (Icc a b) x ∧ Estimates F (Icc a b) x y := by
  let _ := FiniteDimensional.proper ℝ E
  have hL : LipschitzOnWith L x (Icc a b) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro s hs r hr
    exact le_of_tendsto ((hy.tendsto_at hs).dist (hy.tendsto_at hr))
      (Eventually.of_forall fun m => lipschitzOnWith_iff_dist_le_mul.mp (hl m) s hs r hr)
  have hest := estimates hc hv hu he ha
    (fun m _ _ h => ((hl m).mono h).absolutelyContinuousOnInterval) hy hx hL.continuousOn
  have hac : LocallyACOn (Icc a b) x :=
    fun _ _ h => (hL.mono h).absolutelyContinuousOnInterval
  refine ⟨⟨inferInstance, nonempty_Icc.mpr hab, hx, hac, ?_⟩, hest⟩
  obtain ⟨v, hd, _⟩ := ACVector.ac_recovery (hac a b (by rw [uIcc_of_le hab]))
  rw [uIcc_of_le hab, ← Measure.restrict_congr_set Ioo_ae_eq_Icc] at hd
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  filter_upwards [hd, ae_restrict_mem measurableSet_Ioo] with t hdt ht
  have ht' := Ioo_subset_Icc_self ht
  have hc' := (hc _ (hx ht')).2
  refine ⟨v t, shrink hc' ?_, hdt⟩
  intro ε hε
  obtain ⟨δ, hδ, hm⟩ := hest t ht' ε hε
  have hclosed := (hc'.add (isCompact_closedBall (0 : E) ε)).isClosed
  apply hclosed.mem_of_tendsto ((hasDerivAt_iff_tendsto_slope.mp hdt).mono_left
    (nhdsGT_le_nhdsNE t))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht.2),
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds t hδ)] with r hrt hr hδr
  have hr' : r ∈ Icc a b := ⟨ht'.1.trans (le_of_lt hrt), le_of_lt hr⟩
  rw [slope_def_module]
  apply hclosed.mem_of_tendsto (tendsto_const_nhds.smul
    ((hy.tendsto_at hr').sub (hy.tendsto_at ht')))
  exact hm.mono fun m h => h t ht' r hr' hrt (by simpa using hδ) hδr

theorem polygonLimit :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Set E} {F : E → Set E}, CompactValuesOn K F → ConvexValuesOn K F →
    InclusionUSCOn K F → ∀ {a b : ℝ} {x : ℝ → E} {L : ℝ≥0} (p : ℕ → PolygonData E a b)
    {e : ℕ → ℝ}, Tendsto e atTop (𝓝 0) →
    (∀ m, ∀ i : Fin (p m).n, ∀ t ∈ Ioo ((p m).node i.castSucc) ((p m).node i.succ),
      ∃ z ∈ K, dist z ((p m).path t) ≤ e m ∧ ∃ v ∈ F z, dist ((p m).velocity i) v ≤ e m) →
    (∀ m, LipschitzOnWith L ((p m).path) (Icc a b)) →
    TendstoUniformlyOn (fun m => (p m).path) x atTop (Icc a b) → MapsTo x (Icc a b) K →
    InclusionPath K F (Icc a b) x ∧
    ∀ t ∈ Icc a b, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ m in atTop, ∀ s ∈ Icc a b, ∀ r ∈ Icc a b, s < r →
        dist s t < δ → dist r t < δ →
        (r - s)⁻¹ • ((p m).path r - (p m).path s) ∈ F (x t) + Metric.closedBall (0 : E) ε := by
  intro E _ _ _ K F hc hv hu a b x L p e he ha hl hy hx
  have hab : a ≤ b := by
    exact (p 0).first.ge.trans (((p 0).increasing.monotone (Fin.zero_le _)).trans (p 0).last.le)
  exact commonLimit hc hv hu hab he (fun m => polygonApprox (p m) (ha m)) hl hy hx

theorem exactLimit :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Set E} {F : E → Set E}, CompactValuesOn K F → ConvexValuesOn K F →
    InclusionUSCOn K F → ∀ {a b : ℝ} {x : ℝ → E} {L : ℝ≥0} (y : ℕ → ℝ → E),
    (∀ m, InclusionPath K F (Icc a b) (y m)) →
    (∀ m, LipschitzOnWith L (y m) (Icc a b)) →
    TendstoUniformlyOn y x atTop (Icc a b) → MapsTo x (Icc a b) K →
    InclusionPath K F (Icc a b) x ∧
    ∀ t ∈ Icc a b, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ m in atTop, ∀ s ∈ Icc a b, ∀ r ∈ Icc a b, s < r →
        dist s t < δ → dist r t < δ →
        (r - s)⁻¹ • (y m r - y m s) ∈ F (x t) + Metric.closedBall (0 : E) ε := by
  intro E _ _ _ K F hc hv hu a b x L y ha hl hy hx
  exact commonLimit hc hv hu (nonempty_Icc.mp (ha 0).2.1)
    (e := fun _ => 0) tendsto_const_nhds (fun m => exactApprox (ha m)) hl hy hx

theorem initialCluster :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Set E} {F : E → Set E}, CompactValuesOn K F → ConvexValuesOn K F →
    InclusionUSCOn K F → ∀ {h : ℝ} {x : ℝ → E} {v : E},
    InclusionPath K F (Icc 0 h) x →
    MapClusterPt v (𝓝[Ioc 0 h] 0) (fun t => t⁻¹ • (x t - x 0)) → v ∈ F (x 0) := by
  intro E _ _ _ K F hc hv hu h x v hp hcl
  let _ := FiniteDimensional.proper ℝ E
  have hh := nonempty_Icc.mp hp.2.1
  have ht : (0 : ℝ) ∈ Icc 0 h := left_mem_Icc.mpr hh
  have hac := hp.2.2.2.1
  have hcont := (hac 0 h (by rw [uIcc_of_le hh])).continuousOn
  rw [uIcc_of_le hh] at hcont
  have hy : TendstoUniformlyOn (fun _ : ℕ => x) x atTop (Icc 0 h) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    exact Eventually.of_forall fun _ _ _ => by simpa using hε
  have hest := estimates hc hv hu (e := fun _ => 0) tendsto_const_nhds
    (fun _ => exactApprox hp) (fun _ => hac) hy hp.2.2.1 hcont
  have hc' := (hc _ (hp.2.2.1 ht)).2
  apply shrink hc'
  intro ε hε
  obtain ⟨δ, hδ, hm⟩ := hest 0 ht ε hε
  obtain ⟨m, hmem⟩ := hm.exists
  apply (hc'.add (isCompact_closedBall _ _)).isClosed.mem_of_mapClusterPt hcl
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds 0 hδ)] with r hr hd
  simpa using hmem 0 ht r (Ioc_subset_Icc_self hr) hr.1 (by simpa using hδ) hd

end FourVolumes.EQ02.InclusionLimit
