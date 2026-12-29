import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.C06_12
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.VolterraLocal
import Batteries.Tactic.OpenPrivate

noncomputable section
open ExpandedFA ExpandedFA.Semigroups MeasureTheory Set Filter Topology
open scoped NNReal
namespace FourVolumes.EQ01.Continuation
open VolterraLocal

variable {𝕜 X Y : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
  {S : C0Semigroup 𝕜 X} {R : ℝ → Y →L[𝕜] X} {F : X → Y} {c γ a b t : ℝ}
  {x : X} {u v : ℝ → X}
open private small_time growth from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.VolterraLocal

omit [CompleteSpace Y] in
theorem Mild.mono {D E : Set ℝ} (hu : Mild S R F x u D) (h : E ⊆ D) :
    Mild S R F x u E := ⟨hu.1.mono h, fun t ht => hu.2 t (h ht)⟩

omit [CompleteSpace Y] in
theorem Mild.zero (hu : Mild S R F x u (Icc 0 a)) (ha : 0 ≤ a) : u 0 = x := by
  simpa [conv, S.at_zero] using hu.2 0 (left_mem_Icc.mpr ha)

omit [CompleteSpace X] [CompleteSpace Y] in
private lemma conv_eq (ht : 0 ≤ t) (e : EqOn u v (Icc 0 t)) :
    conv R F u t = conv R F v t := by
  let : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ht]
  intro s hs
  simp only [e hs]

omit [CompleteSpace Y] in
theorem Mild.transfer (hu : Mild S R F x u (Icc 0 a)) (he : EqOn v u (Icc 0 a)) :
    Mild S R F x v (Icc 0 a) := by
  refine ⟨hu.1.congr he, fun t ht => ?_⟩
  rw [he ht, conv_eq ht.1 (he.mono (Icc_subset_Icc_right ht.2)), hu.2 t ht]

private def path (ha : 0 ≤ a) (hu : ContinuousOn u (Icc 0 a)) : Path ⟨a, ha⟩ X :=
  ⟨fun t => u t, continuousOn_iff_continuous_domRestrict.mp hu⟩

omit [CompleteSpace X] in
private lemma extend_eq (ha : 0 ≤ a) (hu : ContinuousOn u (Icc 0 a)) :
    EqOn (extendPath (path ha hu)) u (Icc 0 a) := by
  intro s hs
  change u (projIcc 0 a ha s).val = _
  rw [projIcc_of_mem ha hs]

private lemma integrable (h : Data S R F c γ) (ht : 0 ≤ t) (hu : ContinuousOn u (Icc 0 t)) :
    IntervalIntegrable (fun s => R (t-s) (F (u s))) volume 0 t := by
  apply ((finite_interval h _ (path ht hu) 0).1 ⟨t,right_mem_Icc.mpr ht⟩).congr
  rw [uIoc_of_le ht]
  intro s hs
  simp only [extend_eq ht hu (Ioc_subset_Icc_self hs)]

private lemma split_eq (h : Data S R F c γ) (ha : 0 ≤ a) (ht : 0 ≤ t)
    (hu : ContinuousOn u (Icc 0 (a+t)))
    (e : u a = S.operators a.toNNReal x + conv R F u a) :
    S.operators (a+t).toNNReal x + conv R F u (a+t) =
      S.operators t.toNNReal (u a) + conv R F (fun s => u (a+s)) t := by
  let : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
  let g := fun s => R (a+t-s) (F (u s))
  have ha' : a ≤ a+t := by linarith
  have hi : IntervalIntegrable g volume 0 (a+t) := integrable h (by linarith) hu
  have hi₁ : IntervalIntegrable g volume 0 a :=
    hi.mono_set (by rw [uIcc_of_le ha, uIcc_of_le (ha.trans ha')]; exact Icc_subset_Icc_right ha')
  have hi₂ : IntervalIntegrable g volume a (a+t) :=
    hi.mono_set (by rw [uIcc_of_le ha', uIcc_of_le (ha.trans ha')]; exact Icc_subset_Icc_left ha)
  have first : (∫ s in (0:ℝ)..a, g s) = S.operators t.toNNReal (conv R F u a) := by
    unfold conv
    rw [← (S.operators t.toNNReal).intervalIntegral_comp_comm
      (integrable h ha (hu.mono (Icc_subset_Icc_right ha')))]
    apply intervalIntegral.integral_congr_Ioo_of_le ha
    intro s hs
    dsimp [g]
    rw [h.compat _ _ (sub_pos.mpr hs.2), Real.coe_toNNReal _ ht, show t+(a-s)=a+t-s by ring]
  have last : (∫ s in a..a+t, g s) = conv R F (fun s => u (a+s)) t := by
    simpa [conv, g] using (intervalIntegral.integral_comp_add_left (a := 0) (b := t) g a).symm
  change _ + (∫ s in (0:ℝ)..a+t, g s) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂, first, last,
    Real.toNNReal_add ha ht, add_comm a.toNNReal, S.add_time, ContinuousLinearMap.comp_apply,
    ← add_assoc, ← map_add, ← e]

theorem restart (h : Data S R F c γ) {x : X} {u : ℝ → X} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : Mild S R F x u (Icc 0 (a+b))) :
    Mild S R F (u a) (fun t => u (a+t)) (Icc 0 b) := by
  have hm : MapsTo (fun t => a+t) (Icc 0 b) (Icc 0 (a+b)) :=
    fun _ ht => ⟨add_nonneg ha ht.1, by linarith [ht.2]⟩
  refine ⟨hu.1.comp (continuous_const.add continuous_id).continuousOn hm, fun t ht => ?_⟩
  exact (hu.2 _ (hm ht)).trans (split_eq h ha ht.1 (hu.1.mono
    (Icc_subset_Icc_right (hm ht).2)) (hu.2 a ⟨ha, by linarith⟩))

theorem glue (h : Data S R F c γ) {x : X} {u v : ℝ → X} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : Mild S R F x u (Icc 0 a))
    (hv : Mild S R F (u a) v (Icc 0 b)) :
    Mild S R F x (join u v a) (Icc 0 (a+b)) := by
  have left : Mild S R F x (join u v a) (Icc 0 a) :=
    hu.transfer fun t ht => ite_eq_left ht.2
  have er (s : ℝ) (hs : a ≤ s) : join u v a s = v (s-a) := by
    rcases hs.eq_or_lt with rfl|hlt
    · simp [join, hv.zero hb]
    · exact ite_eq_right hlt.not_ge
  have right : ContinuousOn (join u v a) (Icc a (a+b)) := by
    have hm : MapsTo (fun t => t-a) (Icc a (a+b)) (Icc 0 b) :=
      fun t ht => ⟨sub_nonneg.mpr ht.1, by linarith [ht.2]⟩
    exact (hv.1.comp (continuous_id.sub continuous_const).continuousOn hm).congr
      fun s hs => er s hs.1
  have hc := left.1.union_of_isClosed right isClosed_Icc isClosed_Icc
  rw [Icc_union_Icc_eq_Icc ha (by linarith)] at hc
  refine ⟨hc, fun s hs => ?_⟩
  rcases le_total s a with e|e
  · exact left.2 s ⟨hs.1,e⟩
  obtain ⟨t,ht,rfl⟩ := show ∃ t : ℝ, 0 ≤ t ∧ s = a+t from ⟨s-a, sub_nonneg.mpr e, by ring⟩
  have he : EqOn (fun r => join u v a (a+r)) v (Icc 0 t) := by
    intro r hr
    change join u v a (a+r) = v r
    rw [er (a+r) (by linarith [hr.1]), add_sub_cancel_left]
  rw [split_eq h ha ht (hc.mono (Icc_subset_Icc_right hs.2))
    (left.2 a (right_mem_Icc.mpr ha)), conv_eq ht he, er _ (by linarith),
    add_sub_cancel_left, show join u v a a = u a from ite_eq_left le_rfl]
  exact hv.2 t ⟨ht,by linarith [hs.2]⟩

private lemma small_unique (h : Data S R F c γ) (K : ℝ) (hK : 0 ≤ K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (d : ℝ), 0 ≤ d → d ≤ δ → ∀ (z : X) (p q : ℝ → X),
      Mild S R F z p (Icc 0 d) → Mild S R F z q (Icc 0 d) →
      (∀ r ∈ Icc 0 d, ‖p r‖ ≤ K) → (∀ r ∈ Icc 0 d, ‖q r‖ ≤ K) → p d = q d := by
  obtain ⟨L,hL⟩ := h.lip K hK
  obtain ⟨T,hT,h1,_,hl⟩ := small_time c 0 L γ h.lt
  refine ⟨T,hT,?_⟩
  intro d hd hdT z p q hp hq bp bq
  let D : ℝ≥0 := ⟨d,hd⟩
  have hD : D ≤ T := hdT
  have hf : factor c L γ D < 1/2 := by
    apply lt_of_le_of_lt _ hl
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hd hdT (sub_nonneg.mpr h.lt.le)) (mul_nonneg h.c_nonneg L.2))
        (sub_nonneg.mpr h.lt.le)
  have eq (w : ℝ → X) (hw : Mild S R F z w (Icc 0 d)) (r : Time D) :
      path hd hw.1 r = free S z D r + term R F (path hd hw.1) r := by
    change w r = _ + conv R F (extendPath (path hd hw.1)) r
    rw [conv_eq r.property.1 ((extend_eq hd hw.1).mono (Icc_subset_Icc_right r.property.2))]
    exact hw.2 _ r.property
  let P := path hd hp.1
  let Q := path hd hq.1
  have he : dist P Q ≤ (1/2 : ℝ) * dist P Q := by
    apply (ContinuousMap.dist_le (by positivity)).mpr
    intro r
    unfold P Q
    rw [eq p hp r, eq q hq r, dist_add_left]
    exact (estimates h D (hD.trans h1) K _ L (growth hK hL) hL P Q
      (fun s => bp s s.property) (fun s => bq s s.property) r).2.trans
        (mul_le_mul_of_nonneg_right hf.le dist_nonneg)
  have e : P = Q := dist_le_zero.mp (by linarith)
  exact DFunLike.congr_fun e ⟨d,right_mem_Icc.mpr hd⟩

theorem unique (h : Data S R F c γ) {x : X} {u v : ℝ → X} {a : ℝ}
    (ha : 0 ≤ a) (hu : Mild S R F x u (Icc 0 a)) (hv : Mild S R F x v (Icc 0 a)) :
    EqOn u v (Icc 0 a) := by
  let K := max ‖path ha hu.1‖ ‖path ha hv.1‖
  obtain ⟨δ,hδ,hs⟩ := small_unique h K ((norm_nonneg _).trans (le_max_left _ _))
  have hc : IsClosed ({r | u r = v r} ∩ Icc 0 a) := by
    rw [inter_comm]
    exact isClosed_Icc.isClosed_eq hu.1 hv.1
  apply hc.Icc_subset_of_forall_exists_gt ((hu.zero ha).trans (hv.zero ha).symm)
  rintro r ⟨(e : u r = v r),hr,hr'⟩ y (hy : r < y)
  let d := min δ (min (a-r) (y-r))
  have hd : 0 < d := lt_min hδ (lt_min (sub_pos.mpr hr') (sub_pos.mpr hy))
  have da : r+d ≤ a := by linarith [show d ≤ a-r from (min_le_right _ _).trans (min_le_left _ _)]
  have dy : r+d ≤ y := by linarith [show d ≤ y-r from (min_le_right _ _).trans (min_le_right _ _)]
  have hm (s : ℝ) (hs : s ∈ Icc 0 d) : r+s ∈ Icc 0 a :=
    ⟨add_nonneg hr hs.1, by linarith [hs.2]⟩
  have hvr := restart h hr hd.le (hv.mono (Icc_subset_Icc_right da))
  rw [← e] at hvr
  refine ⟨r+d, hs d hd.le (min_le_left _ _) (u r) _ _
    (restart h hr hd.le (hu.mono (Icc_subset_Icc_right da))) hvr ?_ ?_, by linarith, dy⟩
  · exact fun s h' => ((path ha hu.1).norm_coe_le_norm ⟨r+s,hm s h'⟩).trans (le_max_left _ _)
  · exact fun s h' => ((path ha hv.1).norm_coe_le_norm ⟨r+s,hm s h'⟩).trans (le_max_right _ _)

theorem uniform_local (h : Data S R F c γ) (K : ℝ) (hK : 0 ≤ K) :
    ∃ d : ℝ, 0 < d ∧ ∀ z : X, ‖z‖ ≤ K → ∃ v, Mild S R F z v (Icc 0 d) := by
  obtain ⟨_,T,hT,_,_,_,_,hex⟩ := local_fixed_point h K hK
  refine ⟨T,hT,fun z hz => ?_⟩
  obtain ⟨v,⟨_,hv⟩,_⟩ := hex z hz
  refine ⟨extendPath v, (v.continuous.comp continuous_projIcc).continuousOn, fun t ht => ?_⟩
  change v (projIcc 0 T.val T.2 t) = _
  rw [projIcc_of_mem T.2 ht]
  exact hv ⟨t,ht⟩


private lemma lifetime_of_extend (D : Set ℝ) (hz : 0 ∈ D)
    (hn : D ⊆ Ici 0) (hd : ∀ t ∈ D, Icc 0 t ⊆ D)
    (he : ∀ t ∈ D, ∃ s ∈ D, t < s) : Lifetime D := by
  by_cases hb : BddAbove D
  · obtain ⟨r,hr,hr'⟩ := he 0 hz
    refine Or.inr ⟨sSup D,hr'.trans_le (le_csSup hb hr),Set.Subset.antisymm ?_ ?_⟩
    · intro t ht
      obtain ⟨s,hs,hs'⟩ := he t ht
      exact ⟨hn ht, hs'.trans_le (le_csSup hb hs)⟩
    · intro t ht
      obtain ⟨s,hs,hs'⟩ := exists_lt_of_lt_csSup ⟨0,hz⟩ ht.2
      exact hd s hs ⟨ht.1,hs'.le⟩
  · refine Or.inl (Set.Subset.antisymm hn ?_)
    intro t ht
    obtain ⟨s,hs,hs'⟩ := not_bddAbove_iff.mp hb t
    exact hd s hs ⟨ht,hs'.le⟩

theorem maximal (h : Data S R F c γ) (x : X) :
    ∃ (D : Set ℝ) (u : ℝ → X), Lifetime D ∧ Mild S R F x u D ∧
    (∀ (E : Set ℝ) (v : ℝ → X), Lifetime E → Mild S R F x v E → E ⊆ D ∧ EqOn v u E) ∧
    ∀ T : ℝ, 0 < T → D = Ico 0 T → Tendsto (fun t => ‖u t‖) (𝓝[<] T) atTop := by
  classical
  let D := {t : ℝ | 0 ≤ t ∧ ∃ w, Mild S R F x w (Icc 0 t)}
  have hn : D ⊆ Ici 0 := fun _ ht => ht.1
  have hd (t : ℝ) (ht : t ∈ D) : Icc 0 t ⊆ D := by
    obtain ⟨w,hw⟩ := ht.2
    exact fun s hs => ⟨hs.1,w,hw.mono (Icc_subset_Icc_right hs.2)⟩
  have hz : 0 ∈ D := by
    obtain ⟨d,hδ,he⟩ := uniform_local h ‖x‖ (norm_nonneg _)
    exact hd d ⟨hδ.le,he x le_rfl⟩ (left_mem_Icc.mpr hδ.le)
  have ex (t : ℝ) (ht : t ∈ D) : ∃ w, Mild S R F x w (Icc 0 t) := ht.2
  choose! w hw using ex
  let u := fun t => w t t
  have agree (t : ℝ) (ht : t ∈ D) : EqOn u (w t) (Icc 0 t) := by
    intro s hs
    exact unique h hs.1 (hw s (hd t ht hs)) ((hw t ht).mono
      (Icc_subset_Icc_right hs.2)) (right_mem_Icc.mpr hs.1)
  have hu (t : ℝ) (ht : t ∈ D) : Mild S R F x u (Icc 0 t) :=
    (hw t ht).transfer (agree t ht)
  have extend (t : ℝ) (ht : t ∈ D) (d : ℝ) (hd' : 0 < d)
      (hv : ∃ v, Mild S R F (u t) v (Icc 0 d)) : t+d ∈ D := by
    obtain ⟨v,hv⟩ := hv
    exact ⟨add_nonneg ht.1 hd'.le,_,glue h ht.1 hd'.le (hu t ht) hv⟩
  have he (t : ℝ) (ht : t ∈ D) : ∃ s ∈ D, t < s := by
    obtain ⟨d,hδ,hv⟩ := uniform_local h ‖u t‖ (norm_nonneg _)
    exact ⟨t+d,extend t ht d hδ (hv _ le_rfl),by linarith⟩
  refine ⟨D,u,lifetime_of_extend D hz hn hd he,⟨?_,fun t ht =>
    (hu t ht).2 t (right_mem_Icc.mpr ht.1)⟩,?_,?_⟩
  · intro t ht
    obtain ⟨s,hs,hts⟩ := he t ht
    apply ((hu s hs).1 t ⟨ht.1,hts.le⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds hts)] with r hr hrs
    exact ⟨hr.1,le_of_lt hrs⟩
  · intro E v hE hv
    have restrict (t : ℝ) (ht : t ∈ E) : 0 ≤ t ∧ Mild S R F x v (Icc 0 t) := by
      rcases hE with rfl|⟨T,_,rfl⟩
      · exact ⟨ht,hv.mono Icc_subset_Ici_self⟩
      · exact ⟨ht.1,hv.mono (fun s hs => ⟨hs.1,hs.2.trans_lt ht.2⟩)⟩
    have sub : E ⊆ D := fun t ht => ⟨(restrict t ht).1,v,(restrict t ht).2⟩
    refine ⟨sub,fun t ht => ?_⟩
    obtain ⟨ht0,hv'⟩ := restrict t ht
    exact unique h ht0 hv' (hu t (sub ht)) (right_mem_Icc.mpr ht0)
  · intro T hT hD
    apply tendsto_atTop.2
    intro K
    obtain ⟨d,hδ,hv⟩ := uniform_local h (max K 0) (le_max_right _ _)
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (lt_mem_nhds hT), eventually_nhdsWithin_of_eventually_nhds
      (lt_mem_nhds (show T-d < T by linarith))] with t ht ht0 htd
    have htD : t ∈ D := hD.symm ▸ (show t ∈ Ico 0 T from ⟨ht0.le,ht⟩)
    by_contra! hk
    have hmore := extend t htD d hδ (hv _ (hk.le.trans (le_max_left _ _)))
    rw [hD] at hmore
    linarith [hmore.2]

end FourVolumes.EQ01.Continuation
