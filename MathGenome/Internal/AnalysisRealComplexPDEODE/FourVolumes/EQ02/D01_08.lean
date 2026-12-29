import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.BoundedStrip
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.Modulus
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.C01_01

open Set Metric Filter MeasureTheory
open scoped Topology Interval
namespace FourVolumes.EQ02

private theorem perturbed_limit {s T M : ℝ} (hst : s < T)
    {W : ℝ → ℝ → ℝ}
    (hc : ContinuousOn (Function.uncurry W) (Icc s T ×ˢ univ))
    (hM : 0 ≤ M) (hb : ∀ t ∈ Icc s T, ∀ y, ‖W t y‖ ≤ M)
    (a : ℕ → ℝ) (ha : ∀ n, ‖a n‖ ≤ 1) (ha0 : Tendsto a atTop (𝓝 0))
    (u : ℕ → ℝ → ℝ)
    (hu : ∀ n, ClassicalIVP (Icc s T ×ˢ univ) (fun t y => W t y + a n)
      (Icc s T) (u n) s (a n)) :
    ∃ x, ∃ φ : ℕ → ℕ, ClassicalIVP (Icc s T ×ˢ univ) W (Icc s T) x s 0 ∧
      ∀ t ∈ Icc s T, Tendsto (fun k : ℕ => u (φ k) t) atTop (𝓝 (x t)) := by
  let J := Icc s T
  have hs : s ∈ J := left_mem_Icc.mpr hst.le
  have bound (n : ℕ) (r : ℝ) (hr : r ∈ J) : ‖W r (u n r) + a n‖ ≤ M+1 :=
    (norm_add_le _ _).trans (add_le_add (hb r hr _) (ha n))
  have pos := add_nonneg hM zero_le_one
  have lip (n : ℕ) : LipschitzOnWith ⟨M+1, pos⟩ (u n) J :=
    (convex_Icc s T).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      ((hu n).1.2.2.2.2) (fun t ht => by exact_mod_cast bound n t ht)
  let F : ℕ → BoundedContinuousFunction J ℝ := fun n =>
    BoundedContinuousFunction.mkOfCompact ⟨_, (lip n).to_restrict.continuous⟩
  have equi : Equicontinuous ((↑) : range F → J → ℝ) := by
    apply Metric.equicontinuous_of_continuity_modulus (fun r => (M+1)*r)
      (by simpa using (tendsto_id.const_mul (M+1) :
        Tendsto (fun r : ℝ => (M+1)*r) (𝓝 0) (𝓝 ((M+1)*0))))
    rintro t r ⟨_, n, rfl⟩
    exact (lip n).dist_le_mul t t.property r r.property
  have compact : IsCompact (closure (range F)) := by
    apply BoundedContinuousFunction.arzela_ascoli (closedBall 0 ((M+1)*(T-s)+1))
      (isCompact_closedBall _ _) _ _ equi
    rintro _ t ⟨n, rfl⟩
    change dist (u n t) 0 ≤ _
    apply (dist_triangle _ (u n s) _).trans
    apply add_le_add
    · apply ((lip n).dist_le_mul t t.property s hs).trans
      apply mul_le_mul_of_nonneg_left _ pos
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr t.property.1)]
      linarith [t.property.2]
    · rw [(hu n).2.2, dist_zero_right]
      exact ha n
  obtain ⟨v, _, φ, hφ, hv⟩ :=
    compact.tendsto_subseq (fun n => subset_closure (mem_range_self n))
  let x : ℝ → ℝ := fun t => if ht : t ∈ J then v ⟨t, ht⟩ else 0
  have ex (t : J) : x t = v t := by simp [x, t.property]
  have cx : ContinuousOn x J := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    convert v.continuous using 1
    exact funext ex
  have lim (t : ℝ) (ht : t ∈ J) :
      Tendsto (fun k => u (φ k) t) atTop (𝓝 (x t)) := by
    rw [ex ⟨t, ht⟩]
    exact (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hv).tendsto_at ⟨t, ht⟩
  refine ⟨x, φ, ?_, lim⟩
  apply (ivp_iff_integral (U := Icc s T ×ˢ univ) (x := x) (f := W) (hu 0).1.1 hs (fun _ ht => ⟨ht, mem_univ _⟩) cx hc).mpr
  intro t ht
  have sub : Ι s t ⊆ J := by
    rw [uIoc_of_le ht.1]
    exact fun _ hr => ⟨hr.1.le, hr.2.trans ht.2⟩
  have la : Tendsto (fun k => a (φ k)) atTop (𝓝 0) := ha0.comp hφ.tendsto_atTop
  have li : Tendsto (fun k => ∫ r in s..t, W r (u (φ k) r) + a (φ k)) atTop
      (𝓝 (∫ r in s..t, W r (x r))) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => M+1)
    · exact Eventually.of_forall fun k =>
        ((hu (φ k)).1.2.2.2.1.mono sub).aestronglyMeasurable measurableSet_uIoc
    · exact Eventually.of_forall fun k => ae_of_all _ fun r hr => bound _ r (sub hr)
    · exact intervalIntegrable_const
    · apply ae_of_all
      intro r hr
      have lw : Tendsto (fun k => W r (u (φ k) r)) atTop (𝓝 (W r (x r))) :=
        (hc (r, x r) ⟨sub hr, mem_univ _⟩).tendsto.comp
          (tendsto_nhdsWithin_iff.mpr
            ⟨tendsto_const_nhds.prodMk_nhds (lim r (sub hr)),
             Eventually.of_forall fun _ => ⟨sub hr, mem_univ _⟩⟩)
      simpa only [add_zero] using lw.add la
  apply tendsto_nhds_unique (lim t ht)
  apply (la.add li).congr
  intro k
  have e := ((hu (φ k)).1.rebase hs).2.2.2.2.2 t ht
  rw [(hu (φ k)).2.2] at e
  exact e.symm

theorem bompiani {s T : ℝ} {ω : ℝ → ℝ → ℝ}
    (hc : ContinuousOn (Function.uncurry ω) (Icc s T ×ˢ Ici 0))
    (hn : ∀ t ∈ Icc s T, ∀ r : ℝ, 0 ≤ r → 0 ≤ ω t r)
    (_hz : ∀ t ∈ Icc s T, ω t 0 = 0)
    (hu : ∀ b ∈ Ioc s T, ∀ p, ClassicalIVP (Icc s T ×ˢ Ici 0) ω (Icc s b) p s 0 →
      ∀ t ∈ Icc s b, p t = 0) :
    HasErrorBarriers s T ω := by
  refine ⟨1, one_pos, ?_⟩
  intro ε he he1
  by_cases hst : s < T
  swap
  · let m := ε/4 + ω s (ε/2) + 1
    refine ⟨ε/4, fun t => (t-s)*m + ε/2, by linarith, ?_⟩
    intro t ht
    have e : t = s := by linarith [ht.1, ht.2]
    subst t
    refine ⟨by simp; linarith, by simp; linarith, 1*m, ?_, ?_⟩
    · exact ((((hasDerivAt_id' s).sub_const s).mul_const m).add_const (ε/2)).hasDerivWithinAt
    · simp [m]
  have hs := left_mem_Icc.mpr hst.le
  have hT := right_mem_Icc.mpr hst.le
  let c := fun y : ℝ => max 0 (min y 1)
  have cm (y : ℝ) : c y ∈ Icc (0 : ℝ) 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  let W := fun t y => ω t (c y)
  have ce (t y : ℝ) (hy : 0 ≤ y) (hy' : y ≤ 1) : W t y = ω t y := by
    simp only [W, c, min_eq_left hy', max_eq_right hy]
  have wn (t : ℝ) (ht : t ∈ Icc s T) (y : ℝ) : 0 ≤ W t y := hn t ht _ (cm y).1
  have wc : ContinuousOn (Function.uncurry W) (Icc s T ×ˢ univ) := by
    have cp : Continuous (fun p : ℝ × ℝ => (p.1, c p.2)) :=
      continuous_fst.prodMk (continuous_const.max (continuous_snd.min continuous_const))
    exact hc.comp cp.continuousOn (fun p hp => ⟨hp.1, (cm p.2).1⟩)
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (hc.mono (show Icc s T ×ˢ Icc (0 : ℝ) 1 ⊆ _ from fun _ hp => ⟨hp.1, hp.2.1⟩))
  have wb (t : ℝ) (ht : t ∈ Icc s T) (y : ℝ) : ‖W t y‖ ≤ M :=
    hM (t, c y) ⟨ht, cm y⟩
  let a := fun n : ℕ => 1 / ((n : ℝ)+1)
  have ap (n : ℕ) : 0 < a n := by unfold a; positivity
  have ab (n : ℕ) : ‖a n‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (ap n).le]
    exact div_le_self zero_le_one (by simp)
  have exists_u (n : ℕ) : ∃ p, ClassicalIVP (Icc s T ×ˢ univ)
      (fun t y => W t y + a n) (Icc s T) p s (a n) :=
    bounded_strip (M := M+1) hst hs (wc.add continuousOn_const)
      (fun p hp => (norm_add_le _ _).trans (add_le_add (wb _ hp.1 _) (ab n)))
  choose u sol using exists_u
  obtain ⟨x, φ, hx, lim⟩ := perturbed_limit hst wc
    ((norm_nonneg _).trans (wb s hs 0)) wb a ab tendsto_one_div_add_atTop_nhds_zero_nat u sol
  have mx : MonotoneOn x (Icc s T) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => W t (x t))
      (convex_Icc _ _) hx.1.2.2.1
      (fun t ht => (hx.1.2.2.2.2 t (interior_subset ht)).mono interior_subset)
      (fun t ht => wn t (interior_subset ht) _)
  have xs := hx.2.2
  have xn (t : ℝ) (ht : t ∈ Icc s T) : 0 ≤ x t := xs ▸ mx hs ht ht.1
  -- Up to any endpoint at height at most one, the projection is inactive.
  have zero (b : ℝ) (hb : b ∈ Ioc s T) (hb1 : x b ≤ 1) : x b = 0 := by
    have sub : Icc s b ⊆ Icc s T := Icc_subset_Icc le_rfl hb.2
    have hg : GraphIn (Icc s T ×ˢ Ici 0) (Icc s b) x :=
      fun t ht => ⟨sub ht, xn t (sub ht)⟩
    have cx := hx.1.2.2.1.mono sub
    refine hu b hb x ⟨⟨⟨ordConnected_Icc, s, left_mem_Icc.mpr hb.1.le,
      b, right_mem_Icc.mpr hb.1.le, hb.1.ne⟩, hg, cx,
      hc.comp (continuousOn_id.prodMk cx) hg, ?_⟩,
      left_mem_Icc.mpr hb.1.le, xs⟩ b (right_mem_Icc.mpr hb.1.le)
    intro t ht
    rw [← ce t _ (xn t (sub ht)) ((mx (sub ht) (Ioc_subset_Icc_self hb) ht.2).trans hb1)]
    exact (hx.1.2.2.2.2 t (sub ht)).mono sub
  have xt : x T = 0 := by
    apply zero T ⟨hst, le_rfl⟩
    by_contra! big
    obtain ⟨b, hb, eb⟩ := intermediate_value_Icc hst.le hx.1.2.2.1
      (show (1 : ℝ) ∈ Icc (x s) (x T) from ⟨xs.symm ▸ zero_le_one, big.le⟩)
    have sb : s < b := lt_of_le_of_ne hb.1 (by rintro rfl; linarith)
    linarith [zero b ⟨sb, hb.2⟩ eb.le]
  obtain ⟨k, hk⟩ := ((lim T hT).eventually (gt_mem_nhds (show x T < ε by rwa [xt]))).exists
  let n := φ k
  change u n T < ε at hk
  have mu : MonotoneOn (u n) (Icc s T) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => W t (u n t) + a n)
      (convex_Icc _ _) (sol n).1.2.2.1
      (fun t ht => ((sol n).1.2.2.2.2 t (interior_subset ht)).mono interior_subset)
      (fun t ht => add_nonneg (wn t (interior_subset ht) _) (ap n).le)
  refine ⟨a n / 2, u n, half_pos (ap n), ?_⟩
  intro t ht
  have lo : a n ≤ u n t := (sol n).2.2 ▸ mu hs ht ht.1
  have hi := (mu ht hT ht.2).trans_lt hk
  refine ⟨(half_lt_self (ap n)).trans_le lo, hi, _, (sol n).1.2.2.2.2 t ht, ?_⟩
  change a n / 2 + ω t (u n t) < W t (u n t) + a n
  rw [ce t _ ((ap n).le.trans lo) (hi.trans he1).le]
  linarith [ap n]

end FourVolumes.EQ02
