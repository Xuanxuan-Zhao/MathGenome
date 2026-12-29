import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.D02_02

open Set Filter MeasureTheory
open scoped Topology
namespace FourVolumes.EQ02.D02_02
universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {J I : Set ℝ} {B : Set E} {f : ℝ → E → E} {x : ℝ → E} {y : ℕ → ℝ → E}

private theorem path_integrable (h : CaratheodoryOn I B f)
    (hJ : MeasurableSet J) (hJI : J ⊆ I) (hx : ContinuousOn x J) (hxB : MapsTo x J B) :
    IntegrableOn (fun t => f t (x t)) J volume := by
  classical
  borelize E
  obtain ⟨hs, hc, m, hm, -, hb⟩ := h
  rcases J.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · simp
  have hsec (z : B) : AEMeasurable (fun t => f t z) (volume.restrict J) :=
    (show AEMeasurable _ (volume.restrict I) from hs z z.2).mono_measure
      (Measure.restrict_mono hJI le_rfl)
  have step (s : SimpleFunc ℝ B) :
      AEMeasurable (fun t => f t (s t)) (volume.restrict J) := by
    have cov : (⋃ z : s.range, s ⁻¹' {z.val}) = univ := by
      refine eq_univ_of_forall fun t => mem_iUnion.mpr ?_
      exact ⟨⟨s t, s.mem_range_self t⟩, rfl⟩
    have aux : AEMeasurable (fun t => f t (s t))
        ((volume.restrict J).restrict (⋃ z : s.range, s ⁻¹' {z.val})) := by
      apply aemeasurable_iUnion_iff.mpr
      intro z
      refine (hsec z.val).restrict.congr ?_
      filter_upwards [ae_restrict_mem (s.measurableSet_fiber z.val)] with t ht
      change s t = z.val at ht
      rw [ht]
    rwa [cov, Measure.restrict_univ] at aux
  let v : J → B := fun t => ⟨x t, hxB t.property⟩
  let w : ℝ → B := fun t => if ht : t ∈ J then v ⟨t, ht⟩ else v ⟨a, ha⟩
  have hv : Continuous v := hx.domRestrict.subtype_mk _
  have hw : StronglyMeasurable w :=
    (hv.measurable.dite (g := fun _ => v ⟨a, ha⟩) measurable_const hJ).stronglyMeasurable
  refine (hm.mono_set hJI).mono' ?_ ?_
  · apply aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun n t => f t (hw.approx n t)) (fun n => (step _).aestronglyMeasurable)
    filter_upwards [ae_restrict_mem hJ, ae_restrict_of_ae_restrict_of_subset hJI hc] with t ht ct
    have cv := (ct.domRestrict.tendsto (w t)).comp (hw.tendsto_approx t)
    have he : (w t).val = x t := by simp [w, ht, v]
    rw [← he]
    exact cv
  · filter_upwards [ae_restrict_mem hJ, ae_restrict_of_ae_restrict_of_subset hJI hb] with t ht bt
    exact bt _ (hxB ht)

private def Control (f : ℝ → E → E) (x : ℝ → E) (y : ℕ → ℝ → E) (J : Set ℝ) : Prop :=
  IntegrableOn (fun t => f t (x t)) J volume ∧
  (∀ᵐ t ∂volume.restrict J, Tendsto (fun n => f t (y n t)) atTop (𝓝 (f t (x t)))) ∧
  ∃ m : ℝ → ℝ, Integrable m volume ∧
    ∀ᶠ n in atTop, IntegrableOn (fun t => f t (y n t)) J volume ∧
      ∀ᵐ t ∂volume.restrict J, ‖f t (y n t) - f t (x t)‖ ≤ m t

private theorem controlOn (hI : MeasurableSet I) (h : CaratheodoryOn I B f)
    (hJ : MeasurableSet J) (hJI : J ⊆ I) (hx : ContinuousOn x J) (hxB : MapsTo x J B)
    (hy : ∀ n, ContinuousOn (y n) J) (hyB : ∀ᶠ n in atTop, MapsTo (y n) J B)
    (hu : TendstoUniformlyOn y x atTop J) : Control f x y J := by
  classical
  refine ⟨path_integrable h hJ hJI hx hxB, ?_, ?_⟩
  · filter_upwards [ae_restrict_mem hJ, ae_restrict_of_ae_restrict_of_subset hJI h.2.1]
      with t ht ct
    exact (ct _ (hxB ht)).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hu.tendsto_at ht, hyB.mono fun n hn => hn ht⟩)
  · obtain ⟨m, hm, -, hb⟩ := h.2.2
    have hi := hm.integrable_indicator hI
    refine ⟨_, hi.add hi, ?_⟩
    filter_upwards [hyB] with n hn
    refine ⟨path_integrable h hJ hJI (hy n) hn, ?_⟩
    filter_upwards [ae_restrict_mem hJ, ae_restrict_of_ae_restrict_of_subset hJI hb] with t ht bt
    rw [Pi.add_apply, indicator_of_mem (hJI ht)]
    exact (norm_sub_le _ _).trans (add_le_add (bt _ (hn ht)) (bt _ (hxB ht)))

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem Control.mono (h : Control f x y I) (hs : J ⊆ I) : Control f x y J := by
  obtain ⟨hi, ht, m, hm, he⟩ := h
  exact ⟨hi.mono_set hs, ae_restrict_of_ae_restrict_of_subset hs ht, m, hm,
    he.mono fun n hn => ⟨hn.1.mono_set hs, ae_restrict_of_ae_restrict_of_subset hs hn.2⟩⟩

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem Control.union (h : Control f x y I) (k : Control f x y J) :
    Control f x y (I ∪ J) := by
  obtain ⟨hi, ht, m, hm, he⟩ := h
  obtain ⟨ki, kt, l, hl, ke⟩ := k
  refine ⟨hi.union ki, (ae_restrict_union_iff _ _ _).mpr ⟨ht, kt⟩, _, hm.norm.add hl.norm, ?_⟩
  filter_upwards [he, ke] with n hn kn
  refine ⟨hn.1.union kn.1, (ae_restrict_union_iff _ _ _).mpr ⟨?_, ?_⟩⟩
  · filter_upwards [hn.2] with t ht'
    exact ht'.trans ((le_abs_self _).trans (le_add_of_nonneg_right (norm_nonneg (l t))))
  · filter_upwards [kn.2] with t ht'
    exact ht'.trans ((le_abs_self _).trans (le_add_of_nonneg_left (norm_nonneg (m t))))

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem Control.limit (h : Control f x y J) :
    Tendsto (fun n => ∫ t in J, ‖f t (y n t) - f t (x t)‖) atTop (𝓝 0) := by
  obtain ⟨hi, ht, m, hm, he⟩ := h
  have result := tendsto_integral_filter_of_dominated_convergence
    (μ := volume.restrict J) (l := atTop)
    (F := fun n t => ‖f t (y n t) - f t (x t)‖) (f := fun _ => (0 : ℝ)) m
    (he.mono fun n hn => (hn.1.aestronglyMeasurable.sub hi.aestronglyMeasurable).norm)
    (he.mono fun n hn => by simpa only [norm_norm] using hn.2)
    hm.restrict (ht.mono fun t ht' => by
      simpa using (ht'.sub (tendsto_const_nhds (x := f t (x t)))).norm)
  simpa using result

theorem cylinder : Spec.cylinder.{u} := by
  intro E _ _ _ J B f hJ h x hx hxB
  have hx' : MapsTo x J B := fun t ht => (hxB t ht).2
  refine ⟨path_integrable h hJ Subset.rfl hx hx', ?_⟩
  intro y hy hyB hu
  exact (controlOn hJ h hJ Subset.rfl hx hx' hy
    (Eventually.of_forall fun n t ht => (hyB n t ht).2) hu).limit

private theorem graphControl {T : Set ℝ} {U : Set (ℝ × E)}
    (hJ : IsCompact J) (hJT : J ⊆ T)
    (h : LocallyOnCylinders T U (fun I B => CaratheodoryOn I B f))
    (hx : ContinuousOn x J) (hg : GraphIn U J x)
    (hy : ∀ n, ContinuousOn (y n) J) (hu : TendstoUniformlyOn y x atTop J) :
    Control f x y J := by
  apply hJ.induction_on (p := Control f x y) _
    (fun _ _ hs ht => ht.mono hs) (fun _ _ => Control.union)
  · intro t ht
    obtain ⟨a, b, r, hr, -, hi, -, hc⟩ := h (t, x t) (hg t ht)
    have hhalf := half_pos hr
    have hnear : Icc a b ∩ x ⁻¹' Metric.ball (x t) (r / 2) ∈ 𝓝[J] t :=
      inter_mem (nhdsWithin_mono t hJT hi) ((hx t ht) (Metric.ball_mem_nhds _ hhalf))
    obtain ⟨δ, hd, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hnear
    let K := Metric.ball t δ ∩ J
    have hk : K ⊆ J := inter_subset_right
    refine ⟨K, inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hd))
      self_mem_nhdsWithin, controlOn measurableSet_Icc hc
        (Metric.isOpen_ball.measurableSet.inter hJ.measurableSet)
        (fun s hs => (hsub hs).1) (hx.mono hk) ?_ (fun n => (hy n).mono hk) ?_ (hu.mono hk)⟩
    · intro s hs
      exact Metric.mem_closedBall.mpr ((Metric.mem_ball.mp (show x s ∈ Metric.ball (x t) (r/2)
        from (hsub hs).2)).le.trans (half_le_self hr.le))
    · filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu _ hhalf] with n hn s hs
      apply Metric.mem_closedBall.mpr
      have h1 : dist (y n s) (x s) < r/2 := by rw [dist_comm]; exact hn s (hk hs)
      have h2 : dist (x s) (x t) < r/2 := (hsub hs).2
      exact (dist_triangle _ (x s) _).trans
        ((add_le_add h1.le h2.le).trans_eq (add_halves r))
  · refine ⟨by simp, by simp, fun _ => 0, integrable_zero _ _ _, ?_⟩
    simp

theorem compactGraph : Spec.compactGraph.{u} := by
  intro E _ _ _ T J U f hJ hJT h x hx hg
  have hconst : TendstoUniformlyOn (fun _ : ℕ => x) x atTop J :=
    Metric.tendstoUniformlyOn_iff.mpr fun ε he =>
      Eventually.of_forall fun n t _ => by simpa using he
  refine ⟨(graphControl hJ hJT h hx hg (fun _ => hx) hconst).1, ?_⟩
  intro y hy _ hu
  exact (graphControl hJ hJT h hx hg hy hu).limit

end FourVolumes.EQ02.D02_02
