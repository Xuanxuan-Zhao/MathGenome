import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.C01_10
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.PeanoBox
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.C01_01
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.Deriv.Comp
open Set Filter Metric
open scoped Topology
namespace FourVolumes.EQ02.Escape
universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set (ℝ × E)} {f : ℝ → E → E} {I : Set ℝ} {x : ℝ → E} {b : ℝ}

private theorem tailInterval (hi : SolutionInterval I) (hb : IsLUB I b) :
    ∃ a ∈ I, a < b ∧ Ioo a b ⊆ I := by
  obtain ⟨a, ha, c, hc, hac⟩ := hi.2.exists_lt
  refine ⟨a, ha, hac.trans_le (hb.1 hc), fun t ht => ?_⟩
  obtain ⟨s, hs, hts⟩ := hb.exists_between ht.2
  exact hi.1.out ha hs ⟨ht.1.le, hts.1.le⟩

theorem boundedExample : Types.boundedExample := by
  unfold Types.boundedExample
  intro U f
  have h : ClassicalSolution U f (Ioo (-1) 1) id :=
    ⟨⟨ordConnected_Ioo, ⟨0, by norm_num, 1/2, by norm_num, by norm_num⟩⟩,
      fun t ht => abs_lt.mpr ht, continuousOn_id, continuousOn_const,
      fun t _ => (hasDerivAt_id t).hasDerivWithinAt⟩
  have hz : (0 : ℝ) ∈ Ioo (-1) 1 := by norm_num
  refine ⟨isOpen_lt continuous_snd.abs continuous_const, continuousOn_const,
    ⟨h, hz, rfl⟩, ⟨h, ?_⟩, isLUB_Ioo (by norm_num), nhdsWithin_le_nhds⟩
  intro J z hj he t ht
  have eq := (hj.rebase (he.1 hz)).2.2.2.2.2 t ht
  have ez : z t = t := by simpa [he.2 hz, f] using eq
  have hm : |z t| < 1 := hj.2.1 t ht
  rw [ez] at hm
  exact abs_lt.mp hm

theorem reverseTime (h : ClassicalSolution U f I x) :
    ClassicalSolution ((fun p : ℝ × E => (-p.1, p.2)) ⁻¹' U)
      (fun t y => -f (-t) y) ((fun t => -t) ⁻¹' I) (fun t => x (-t)) := by
  have m : MapsTo (fun t : ℝ => -t) ((fun t => -t) ⁻¹' I) I := fun _ ht => ht
  obtain ⟨a, ha, c, hc, hn⟩ := h.1.2
  refine ⟨⟨⟨fun {s} hs {t} ht r hr => h.1.1.out (m ht) (m hs)
    ⟨neg_le_neg hr.2, neg_le_neg hr.1⟩⟩,
    -a, by simpa, -c, by simpa, neg_injective.ne hn⟩,
    fun t ht => h.2.1 _ (m ht), h.2.2.1.comp continuous_neg.continuousOn m,
    (h.2.2.2.1.comp continuous_neg.continuousOn m).neg, fun t ht => ?_⟩
  simpa only [neg_smul, one_smul, Function.comp_def] using
    (h.2.2.2.2 _ (m ht)).scomp t (hasDerivAt_id' t).neg.hasDerivWithinAt m


private theorem limitOfReturns (ho : IsOpen U) (hf : ContinuousOn (Function.uncurry f) U)
    (h : ClassicalSolution U f I x) (hb : IsLUB I b)
    {y : E} (hy : (b,y) ∈ U) {v : ℕ → ℝ} (hv : ∀ n, v n < b)
    (hl : Tendsto (fun n => (v n, x (v n))) atTop (𝓝 (b,y))) :
    Tendsto x (𝓝[<] b) (𝓝 y) := by
  obtain ⟨a, _, hab, ha⟩ := tailInterval h.1 hb
  let M := ‖f b y‖ + 1
  have hm : 0 < M := by unfold M; positivity
  have hc := (hf (b,y) hy).continuousAt (ho.mem_nhds hy)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    (hc.norm.eventually (gt_mem_nhds (show ‖Function.uncurry f (b,y)‖ < M from
      lt_add_one _)))
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have ht : Tendsto v atTop (𝓝 b) := hl.fst_nhds
  have hd : Tendsto (fun n => ‖x (v n) - y‖ + M * (b - v n)) atTop (𝓝 0) := by
    simpa using ((hl.snd_nhds.sub (tendsto_const_nhds (x := y))).norm.add
      ((tendsto_const_nhds (x := M)).mul ((tendsto_const_nhds (x := b)).sub ht)))
  obtain ⟨n, hn, hn', hn''⟩ := ((ht.eventually (lt_mem_nhds hab)).and
    ((ht.eventually (lt_mem_nhds (show b-r < b by linarith))).and
    (hd.eventually (gt_mem_nhds (lt_min hr he))))).exists
  let B := fun t => ‖x (v n) - y‖ + M * (t - v n)
  have small : ∀ t ≤ b, B t < min r ε := fun t ht' =>
    lt_of_le_of_lt (by unfold B; gcongr) hn''
  filter_upwards [Ioo_mem_nhdsLT (hv n)] with t ht
  have sub : Icc (v n) t ⊆ I := fun s hs =>
    ha ⟨hn.trans_le hs.1, hs.2.trans_lt ht.2⟩
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ?_ ((small t ht.2.le).trans_le (min_le_right _ _))
  apply image_norm_le_of_norm_deriv_right_lt_deriv_boundary
    (f := fun s => x s - y) (f' := fun s => f s (x s)) (B := B) (B' := fun _ => M)
    ((h.2.2.1.mono sub).sub continuousOn_const) _ _ _ _ (right_mem_Icc.mpr ht.1.le)
  · intro s hs
    exact ((h.2.2.2.2 s (sub (Ico_subset_Icc_self hs))).sub_const y).mono_of_mem_nhdsWithin
      (mem_of_superset (Icc_mem_nhdsGE hs.2) fun _ hr' => sub ⟨hs.1.trans hr'.1, hr'.2⟩)
  · simp [B]
  · intro s
    simpa [B] using (((hasDerivAt_id' s).sub_const (v n)).const_mul M).const_add ‖x (v n) - y‖
  · intro s hs eq
    apply hball (a := (s,x s))
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    change dist s b < r ∧ dist (x s) y < r
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr (hs.2.trans ht.2)), dist_eq_norm, eq]
    exact ⟨by linarith [hs.1], (small s (hs.2.trans ht.2).le).trans_le (min_le_left _ _)⟩

private theorem includeEnd (hf : ContinuousOn (Function.uncurry f) U)
    (h : ClassicalSolution U f I x) (hb : IsLUB I b)
    {y : E} (hy : (b,y) ∈ U) (hl : Tendsto x (𝓝[<] b) (𝓝 y)) :
    ∃ z, ClassicalSolution U f (insert b I) z ∧ EqOn z x I := by
  by_cases hm : b ∈ I
  · rw [insert_eq_of_mem hm]
    exact ⟨x, h, fun _ _ => rfl⟩
  obtain ⟨a, _, hab, ha⟩ := tailInterval h.1 hb
  let z := Function.update x b y
  have ez : z b = y := by simp [z]
  have eq : EqOn z x I := fun t ht => Function.update_of_ne (ne_of_mem_of_not_mem ht hm) _ _
  have sub : I ⊆ Iio b := fun t ht =>
    (hb.1 ht).lt_of_ne (ne_of_mem_of_not_mem ht hm)
  have di : ∀ t ∈ I, HasDerivWithinAt z (f t (z t)) I t := by
    intro t ht
    rw [eq ht]
    exact (h.2.2.2.2 t ht).congr eq (eq ht)
  have gi : GraphIn U (insert b I) z := by
    rintro t (rfl | ht)
    · rwa [ez]
    · rw [eq ht]
      exact h.2.1 t ht
  have hi : I ∈ 𝓝[<] b := mem_of_superset (Ioo_mem_nhdsLT hab) ha
  have cb : ContinuousWithinAt z I b := by
    unfold ContinuousWithinAt
    rw [ez]
    exact (hl.mono_left (nhdsWithin_mono b sub)).congr'
      (eventually_mem_nhdsWithin.mono fun _ ht => (eq ht).symm)
  have ci : ContinuousOn z (insert b I) := by
    rintro t (rfl | ht)
    · exact cb.insert
    · unfold ContinuousWithinAt
      rw [nhdsWithin_insert_of_ne (ne_of_mem_of_not_mem ht hm)]
      exact (di _ ht).continuousWithinAt
  have cf : ContinuousOn (fun t => f t (z t)) (insert b I) :=
    hf.comp (continuousOn_id.prodMk ci) (fun _ ht => gi _ ht)
  have bound : insert b I ⊆ Iic b := insert_subset (le_refl b) hb.1
  refine ⟨z, ⟨⟨ordConnected_of_Ioo ?_, h.1.2.mono (subset_insert _ _)⟩, gi, ci, cf, ?_⟩, eq⟩
  · intro s hs t ht _ r hr
    have hs' : s ∈ I := (mem_insert_iff.mp hs).resolve_left
      (hr.1.trans_le (hr.2.le.trans (bound ht))).ne
    obtain ⟨w, hw, hrw, _⟩ := hb.exists_between (hr.2.trans_le (bound ht))
    exact mem_insert_of_mem _ (h.1.1.out hs' hw ⟨hr.1.le, hrw.le⟩)
  rintro t (rfl | ht)
  · apply HasDerivWithinAt.mono _ bound
    apply hasDerivWithinAt_Iic_of_tendsto_deriv (fun t ht => (di t ht).differentiableWithinAt) cb hi
    have l := (cf t (mem_insert _ _)).mono_of_mem_nhdsWithin
      (mem_of_superset hi (subset_insert t I))
    apply Tendsto.congr' _ (show Tendsto (fun t => f t (z t)) (𝓝[<] t) _ from l)
    filter_upwards [Ioo_mem_nhdsLT hab] with t ht
    exact ((di t (ha ht)).hasDerivAt (mem_of_superset (isOpen_Ioo.mem_nhds ht) ha)).deriv.symm
  · apply (di t ht).mono_of_mem_nhdsWithin
    rw [nhdsWithin_insert_of_ne (ne_of_mem_of_not_mem ht hm)]
    exact self_mem_nhdsWithin

private theorem extendReturns (ho : IsOpen U) (hf : ContinuousOn (Function.uncurry f) U)
    (h : ClassicalSolution U f I x) (hb : IsLUB I b)
    {y : E} (hy : (b,y) ∈ U) {v : ℕ → ℝ} (hv : ∀ n, v n < b)
    (hl : Tendsto (fun n => (v n, x (v n))) atTop (𝓝 (b,y))) :
    AcrossRight U f I x b := by
  obtain ⟨z, hz, eq⟩ := includeEnd hf h hb hy (limitOfReturns ho hf h hb hy hv hl)
  obtain ⟨d, hd, w, hw, _, ew⟩ := peano_local
    (ho.interior_eq.symm ▸ hz.2.1 b (mem_insert _ _) : (b,z b) ∈ interior U) hf
  have lt : b < b+d := by linarith
  have hw' := hw.restrict (J := Icc b (b+d))
    ⟨ordConnected_Icc, ⟨b, left_mem_Icc.mpr lt.le, b+d, right_mem_Icc.mpr lt.le, lt.ne⟩⟩
    (Icc_subset_Icc (by linarith) le_rfl)
  have bound : insert b I ⊆ Iic b := insert_subset (le_refl b) hb.1
  obtain ⟨u, hu, eu, _⟩ := hz.glue hw' ⟨b, mem_insert _ _, left_mem_Icc.mpr lt.le⟩
    (fun t ht => by rw [le_antisymm (show t ≤ b from bound ht.1) ht.2.1]; exact ew.symm)
  exact ⟨_, u, hu, ⟨fun _ ht => Or.inl (mem_insert_of_mem _ ht),
    fun _ ht => (eu (mem_insert_of_mem _ ht)).trans (eq ht)⟩,
    b+d, Or.inr (right_mem_Icc.mpr lt.le), lt⟩

theorem testRight (ho : IsOpen U) (hf : ContinuousOn (Function.uncurry f) U)
    (h : ClassicalSolution U f I x) (hb : IsLUB I b) :
    AcrossRight U f I x b ↔
      ∃ (y : E) (t : ℕ → ℝ), (b,y) ∈ U ∧ StrictMono t ∧ (∀ n, t n ∈ I ∧ t n < b) ∧
        Tendsto (fun n => (t n, x (t n))) atTop (𝓝 (b,y)) := by
  constructor
  · rintro ⟨J,z,hj,he,c,hc,hbc⟩
    obtain ⟨a,hm,hab,ha⟩ := tailInterval h.1 hb
    have hbj := hj.1.1.out (he.1 hm) hc (show b ∈ Icc a c from ⟨hab.le,hbc.le⟩)
    obtain ⟨t,ht,ht',hl⟩ := exists_seq_strictMono_tendsto' hab
    refine ⟨z b,t,hj.2.1 _ hbj,ht,fun n => ⟨ha (ht' n),(ht' n).2⟩,hl.prodMk_nhds ?_⟩
    have tj : Tendsto t atTop (𝓝[J] b) :=
      tendsto_nhdsWithin_iff.mpr ⟨hl, Eventually.of_forall fun n => he.1 (ha (ht' n))⟩
    exact ((hj.2.2.1 b hbj).tendsto.comp tj).congr fun n => he.2 (ha (ht' n))
  · rintro ⟨y,v,hy,_,hv,hl⟩
    exact extendReturns ho hf h hb hy (fun n => (hv n).2) hl

theorem escapeRight (ho : IsOpen U) (hf : ContinuousOn (Function.uncurry f) U)
    (h : ClassicalSolution U f I x) (hb : IsLUB I b) (hn : ¬ AcrossRight U f I x b)
    (K : Set (ℝ × E)) (hk : IsCompact K) (hs : K ⊆ U) :
    ∀ᶠ t in 𝓝[<] b, (t,x t) ∉ K := by
  by_contra bad
  have hr : ∃ᶠ t in 𝓝[<] b, (t,x t) ∈ K := bad
  obtain ⟨v,hv,hk'⟩ := exists_seq_forall_of_frequently (hr.and_eventually self_mem_nhdsWithin)
  obtain ⟨⟨c,y⟩,hy,w,hw,hl⟩ := hk.tendsto_subseq
    (x := fun n => (v n,x (v n))) (fun n => (hk' n).1)
  have eq : c = b := tendsto_nhds_unique hl.fst_nhds
    ((hv.mono_right nhdsWithin_le_nhds).comp hw.tendsto_atTop)
  subst c
  exact hn (extendReturns ho hf h hb (hs hy) (v := v ∘ w) (fun n => (hk' (w n)).2) hl)

private def flipTime (p : ℝ × E) := (-p.1,p.2)
omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem flipCont : Continuous (flipTime (E := E)) :=
  continuous_fst.neg.prodMk continuous_snd

private theorem reverseField (hf : ContinuousOn (Function.uncurry f) U) :
    ContinuousOn (Function.uncurry (fun t y => -f (-t) y)) (flipTime ⁻¹' U) :=
  (hf.comp flipCont.continuousOn (fun _ ht => ht)).neg

private theorem acrossFlip :
    AcrossRight (flipTime ⁻¹' U) (fun t y => -f (-t) y)
      ((fun t => -t) ⁻¹' I) (fun t => x (-t)) (-b) ↔ AcrossLeft U f I x b := by
  constructor
  · rintro ⟨J,z,hz,he,t,ht,lt⟩
    refine ⟨(fun t => -t) ⁻¹' J, fun t => z (-t), ?_, ⟨?_, ?_⟩, -t, by simpa, by linarith⟩
    · simpa [flipTime, preimage_preimage, Function.comp_def] using reverseTime hz
    · intro s hs
      exact he.1 (show -s ∈ (fun t => -t) ⁻¹' I by simpa)
    · intro s hs
      simpa using he.2 (x := -s) (by simpa)
  · rintro ⟨J,z,hz,he,t,ht,lt⟩
    exact ⟨_,_,reverseTime hz,⟨fun _ hs => he.1 hs, fun _ hs => he.2 hs⟩,
      -t, by simpa, neg_lt_neg lt⟩

theorem testLeft (ho : IsOpen U) (hf : ContinuousOn (Function.uncurry f) U)
    (h : ClassicalSolution U f I x) (hb : IsGLB I b) :
    AcrossLeft U f I x b ↔
      ∃ (y : E) (t : ℕ → ℝ), (b,y) ∈ U ∧ StrictAnti t ∧ (∀ n, t n ∈ I ∧ t n > b) ∧
        Tendsto (fun n => (t n, x (t n))) atTop (𝓝 (b,y)) := by
  rw [← acrossFlip, testRight (ho.preimage flipCont) (reverseField hf) (reverseTime h) hb.neg]
  constructor
  · rintro ⟨y,t,hy,ht,hm,hl⟩
    refine ⟨y,fun n => -t n, by simpa [flipTime] using hy,
      fun _ _ h' => neg_lt_neg (ht h'), fun n => ⟨(hm n).1, by linarith [(hm n).2]⟩, ?_⟩
    simpa [flipTime, Function.comp_def] using (flipCont.tendsto _).comp hl
  · rintro ⟨y,t,hy,ht,hm,hl⟩
    refine ⟨y,fun n => -t n, by simpa [flipTime] using hy,
      fun _ _ h' => neg_lt_neg (ht h'), fun n => ⟨by simpa using (hm n).1, neg_lt_neg (hm n).2⟩, ?_⟩
    simpa [flipTime, Function.comp_def] using (flipCont.tendsto _).comp hl

theorem escapeLeft (ho : IsOpen U) (hf : ContinuousOn (Function.uncurry f) U)
    (h : ClassicalSolution U f I x) (hb : IsGLB I b) (hn : ¬ AcrossLeft U f I x b)
    (K : Set (ℝ × E)) (hk : IsCompact K) (hs : K ⊆ U) :
    ∀ᶠ t in 𝓝[>] b, (t,x t) ∉ K := by
  have sub : flipTime '' K ⊆ flipTime ⁻¹' U := by
    rintro p ⟨q,hq,rfl⟩
    simpa [flipTime] using hs hq
  have he := escapeRight (ho.preimage flipCont) (reverseField hf) (reverseTime h)
    hb.neg (mt acrossFlip.mp hn) _ (hk.image flipCont) sub
  filter_upwards [tendsto_neg_nhdsGT.eventually he] with t ht
  intro hm
  apply ht
  exact ⟨(t,x t),hm,by simp [flipTime]⟩

private theorem diverge {l : Filter ℝ} (hl : l ≤ 𝓝 b)
    (h : ∀ K : Set (ℝ × E), IsCompact K → K ⊆ univ → ∀ᶠ t in l, (t,x t) ∉ K) :
    Tendsto (fun t => ‖x t‖) l atTop := by
  letI := FiniteDimensional.proper ℝ E
  refine tendsto_atTop.2 fun r => ?_
  have ht : Icc (b-1) (b+1) ∈ l := hl (Icc_mem_nhds (by linarith) (by linarith))
  filter_upwards [ht, h (Icc (b-1) (b+1) ×ˢ closedBall (0 : E) r) (isCompact_Icc.prod (isCompact_closedBall (0 : E) r))
    (subset_univ _)] with t hm hn
  by_contra! bad
  exact hn ⟨hm, by simpa [mem_closedBall] using bad.le⟩

theorem divergeRight (hf : ContinuousOn (Function.uncurry f) univ)
    (h : ClassicalSolution univ f I x) (hb : IsLUB I b) (hn : ¬ AcrossRight univ f I x b) :
    Tendsto (fun t => ‖x t‖) (𝓝[<] b) atTop :=
  diverge (b := b) nhdsWithin_le_nhds (escapeRight isOpen_univ hf h hb hn)

theorem divergeLeft (hf : ContinuousOn (Function.uncurry f) univ)
    (h : ClassicalSolution univ f I x) (hb : IsGLB I b) (hn : ¬ AcrossLeft univ f I x b) :
    Tendsto (fun t => ‖x t‖) (𝓝[>] b) atTop :=
  diverge (b := b) nhdsWithin_le_nhds (escapeLeft isOpen_univ hf h hb hn)

theorem maximalNoRight (h : MaximalClassicalSolution U f I x) (hb : IsLUB I b) :
    ¬ AcrossRight U f I x b := by
  rintro ⟨J,z,hj,he,t,ht,lt⟩
  exact lt.not_ge (hb.1 (h.2 J z hj he ht))

theorem maximalNoLeft (h : MaximalClassicalSolution U f I x) (hb : IsGLB I b) :
    ¬ AcrossLeft U f I x b := by
  rintro ⟨J,z,hj,he,t,ht,lt⟩
  exact lt.not_ge (hb.1 (h.2 J z hj he ht))

end FourVolumes.EQ02.Escape
