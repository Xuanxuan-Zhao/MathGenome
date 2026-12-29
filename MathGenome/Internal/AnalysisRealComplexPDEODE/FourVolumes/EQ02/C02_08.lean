import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.C02_08
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.StoppedLimit
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.C01_10
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.C01_09
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Calculus.MeanValue

open Set Filter Topology MeasureTheory Metric
namespace FourVolumes.EQ02
noncomputable section
variable {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {U : Set ((ℝ × E) × P)} {f : ℝ → E → P → E}
    {I : Set ℝ} {x : ℝ → E} {s a b ρ M : ℝ} {ξ : E} {p : P}
private theorem compactLevel {d : ℝ → ℝ} (h : a ≤ b) (hc : ContinuousOn d (Icc a b)) (r : ℝ) :
    IsCompact (Icc a b ∩ d ⁻¹' {r}) := by
  have c : Continuous (fun t => d (projIcc a b h t)) :=
    hc.comp_continuous (continuous_subtype_val.comp (LipschitzWith.projIcc h).continuous)
      (fun t => (projIcc a b h t).property)
  convert (isCompact_Icc (a := a) (b := b)).inter_right ((isClosed_singleton (x := r)).preimage c) using 1
  ext t
  by_cases ht : t ∈ Icc a b
  · simp [ht,projIcc_of_mem h ht]
  simp [ht]

private theorem stopTimes {D : Set (ℝ × E)} {g : ℝ → E → E} {J : Set ℝ} {y : ℝ → E}
    (ho : IsOpen D) (hg : ContinuousOn (Function.uncurry g) D)
    (hy : MaximalClassicalSolution D g J y) (hs : s ∈ J)
    (ht : s ∈ Icc a b) (hx : ContinuousOn x (Icc a b))
    (hi : dist (y s) (x s) < ρ)
    (K : Set (ℝ × E)) (hk : IsCompact K) (hd : K ⊆ D)
    (tube : ∀ t ∈ Icc a b, ∀ z, dist z (x t) ≤ ρ → (t,z) ∈ K) :
    ∃ l r : Icc a b, l.val ≤ s ∧ s ≤ r.val ∧ Icc l.val r.val ⊆ J ∧
      (∀ t ∈ Icc l.val r.val, dist (y t) (x t) ≤ ρ) ∧
      (a < l.val → dist (y l) (x l) = ρ) ∧ (r.val < b → dist (y r) (x r) = ρ) := by
  let d := fun t => dist (y t) (x t)
  have oc := hy.1.1.1
  have oj := hy.isOpen ho hg
  have left : ∃ u ∈ J, u ∈ Icc a s ∧ (u = a ∨ ρ ≤ d u) := by
    by_cases ha : a ∈ J
    · exact ⟨a,ha,⟨le_rfl,ht.1⟩,.inl rfl⟩
    have lb : a ∈ lowerBounds J := fun t h => le_of_not_gt fun e =>
      ha (oc.out h hs ⟨e.le,ht.1⟩)
    have h := isGLB_csInf (show J.Nonempty from ⟨s,hs⟩) ⟨a,lb⟩
    obtain ⟨w,hw,hws⟩ := ((show ∀ᶠ t in 𝓝[<] s, t ∈ J from mem_nhdsWithin_of_mem_nhds (oj.mem_nhds hs)).and eventually_mem_nhdsWithin).exists
    have ls := lt_of_le_of_lt (h.1 hw) hws
    have ev := Escape.escapeLeft ho hg hy.1 h (Escape.maximalNoLeft hy h) K hk hd
    obtain ⟨t,he,h1,h2⟩ := (ev.and ((eventually_mem_nhdsWithin).and
      (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds ls : ∀ᶠ t in 𝓝 (sInf J), t < s)))).exists
    have h3 : sInf J < t := h1
    obtain ⟨z,hz,hzt⟩ := h.exists_between h3
    have at' := (h.2 lb).trans h3.le
    exact ⟨t,oc.out hz hs ⟨hzt.2.le,h2.le⟩,⟨at',h2.le⟩,.inr
      (le_of_not_gt fun e => he (tube t ⟨at',h2.le.trans ht.2⟩ _ e.le))⟩
  have right : ∃ v ∈ J, v ∈ Icc s b ∧ (v = b ∨ ρ ≤ d v) := by
    by_cases hb : b ∈ J
    · exact ⟨b,hb,⟨ht.2,le_rfl⟩,.inl rfl⟩
    have ub : b ∈ upperBounds J := fun t h => le_of_not_gt fun e =>
      hb (oc.out hs h ⟨ht.2,e.le⟩)
    have h := isLUB_csSup (show J.Nonempty from ⟨s,hs⟩) ⟨b,ub⟩
    obtain ⟨w,hw,hsw⟩ := ((show ∀ᶠ t in 𝓝[>] s, t ∈ J from mem_nhdsWithin_of_mem_nhds (oj.mem_nhds hs)).and eventually_mem_nhdsWithin).exists
    have ls := lt_of_lt_of_le hsw (h.1 hw)
    have ev := Escape.escapeRight ho hg hy.1 h (Escape.maximalNoRight hy h) K hk hd
    obtain ⟨t,he,h1,h2⟩ := (ev.and ((eventually_mem_nhdsWithin).and
      (eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds ls : ∀ᶠ t in 𝓝 (sSup J), s < t)))).exists
    have h3 : t < sSup J := h1
    obtain ⟨z,hz,hzt⟩ := h.exists_between h3
    have tb := h3.le.trans (h.2 ub)
    exact ⟨t,oc.out hs hz ⟨h2.le,hzt.1.le⟩,⟨h2.le,tb⟩,.inr
      (le_of_not_gt fun e => he (tube t ⟨ht.1.trans h2.le,tb⟩ _ e.le))⟩
  obtain ⟨u,hu,hus,eu⟩ := left
  obtain ⟨v,hv,hsv,ev⟩ := right
  have sub := oc.out hu hv
  have dc : ContinuousOn d (Icc u v) :=
    continuous_dist.comp_continuousOn <| (hy.1.2.2.1.mono sub).prodMk (hx.mono (Icc_subset_Icc hus.1 hsv.2))
  have cl := dc.mono (Icc_subset_Icc (le_refl u) hsv.1)
  have cr := dc.mono (Icc_subset_Icc hus.2 (le_refl v))
  have di : d s < ρ := hi
  have LL : IsCompact (insert u (Icc u s ∩ d ⁻¹' {ρ})) :=
    (compactLevel hus.2 cl ρ).insert _
  have RR : IsCompact (insert v (Icc s v ∩ d ⁻¹' {ρ})) :=
    (compactLevel hsv.1 cr ρ).insert _
  obtain ⟨l,hl⟩ := LL.exists_isGreatest (by exact ⟨u,Or.inl rfl⟩)
  obtain ⟨r,hr⟩ := RR.exists_isLeast (by exact ⟨v,Or.inl rfl⟩)
  have ls : l ∈ Icc u s := hl.1.elim (fun e => e.symm ▸ left_mem_Icc.mpr hus.2) And.left
  have sr : r ∈ Icc s v := hr.1.elim (fun e => e.symm ▸ right_mem_Icc.mpr hsv.1) And.left
  have el : l = a ∨ d l = ρ := by
    rcases hl.1 with e|e
    · rcases eu with e'|e'
      · exact .inl (e.trans e')
      obtain ⟨t,ht',et⟩ := intermediate_value_Icc' hus.2 cl (show ρ ∈ Icc (d s) (d u) from ⟨di.le,e'⟩)
      exact .inr ((le_antisymm (hl.2 (Or.inr ⟨ht',et⟩)) (e.le.trans ht'.1)) ▸ et)
    exact .inr e.2
  have er : r = b ∨ d r = ρ := by
    rcases hr.1 with e|e
    · rcases ev with e'|e'
      · exact .inl (e.trans e')
      obtain ⟨t,ht',et⟩ := intermediate_value_Icc hsv.1 cr (show ρ ∈ Icc (d s) (d v) from ⟨di.le,e'⟩)
      exact .inr ((le_antisymm (ht'.2.trans e.ge) (hr.2 (Or.inr ⟨ht',et⟩))) ▸ et)
    exact .inr e.2
  refine ⟨⟨l,hus.1.trans ls.1,ls.2.trans ht.2⟩,⟨r,ht.1.trans sr.1,sr.2.trans hsv.2⟩,
    ls.2,sr.1,(Icc_subset_Icc ls.1 sr.2).trans sub,?_,
    fun h => el.resolve_left h.ne',fun h => er.resolve_left h.ne⟩
  intro t ht'
  change t ∈ Icc l r at ht'
  change d t ≤ ρ
  by_contra! bad
  rcases le_total t s with h|h
  · have ut := ls.1.trans ht'.1
    obtain ⟨w,hw,ew⟩ := intermediate_value_Icc' h (cl.mono (Icc_subset_Icc ut le_rfl))
      (show ρ ∈ Icc (d s) (d t) from ⟨di.le,bad.le⟩)
    have eq := le_antisymm (hl.2 (Or.inr ⟨⟨ut.trans hw.1,hw.2⟩,ew⟩)) (ht'.1.trans hw.1)
    exact bad.ne (ew.symm.trans (congrArg d (le_antisymm (eq.le.trans ht'.1) hw.1)))
  · have tv := ht'.2.trans sr.2
    obtain ⟨w,hw,ew⟩ := intermediate_value_Icc h (cr.mono (Icc_subset_Icc le_rfl tv))
      (show ρ ∈ Icc (d s) (d t) from ⟨di.le,bad.le⟩)
    have rw' := hr.2 (Or.inr ⟨⟨hw.1,hw.2.trans tv⟩,ew⟩)
    exact bad.ne (ew.symm.trans (congrArg d (le_antisymm hw.2 (ht'.2.trans rw'))))

private theorem limitDerivative {T : Set ((ℝ × E) × P)} (hT : IsCompact T)
    (hf : ContinuousOn (fun z : (ℝ × E) × P => f z.1.1 z.1.2 z.2) T)
    {q : ℕ → P} (hq : Tendsto q atTop (𝓝 p)) {y : ℕ → ℝ → E} {z : ℝ → E}
    (hu : TendstoUniformlyOn y z atTop (Ioo a b))
    (he : ∀ᶠ n in atTop, ∀ t ∈ Ioo a b, ((t,y n t),q n) ∈ T ∧
      HasDerivAt (y n) (f t (y n t) (q n)) t)
    (hs : s ∈ Ioo a b) :
    ((s,z s),p) ∈ T ∧ HasDerivAt z (f s (z s) p) s := by
  have mem (t) (ht : t ∈ Ioo a b) : ((t,z t),p) ∈ T :=
    hT.isClosed.mem_of_tendsto
      ((tendsto_const_nhds.prodMk_nhds (hu.tendsto_at ht)).prodMk_nhds hq)
      (he.mono fun n hn => (hn t ht).1)
  refine ⟨mem s hs, hasDerivAt_of_tendstoUniformlyOn (f := y)
    (f' := fun n t => f t (y n t) (q n)) (g' := fun t => f t (z t) p)
    isOpen_Ioo ?_ (he.mono fun n hn t ht => (hn t ht).2) (fun _ ht => hu.tendsto_at ht) hs⟩
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp
    (hT.uniformContinuousOn_of_continuous hf) ε hε
  filter_upwards [he,Metric.tendstoUniformlyOn_iff.mp hu δ hδ,
    Metric.tendsto_nhds.mp hq δ hδ] with n hn hyn hqn t ht
  apply hd _ (mem t ht) _ (hn t ht).1
  simpa [Prod.dist_eq,max_lt_iff,hδ,dist_comm p] using
    (show max (max (dist t t) (dist (z t) (y n t))) (dist p (q n)) < δ from
      max_lt (max_lt (by simpa using hδ) (hyn t ht)) (by rwa [dist_comm]))

private theorem onSegment
    (ho : IsOpen U) (hf : ContinuousOn (fun z : (ℝ × E) × P => f z.1.1 z.1.2 z.2) U)
    (hx : ContinuousOn x (Icc a b)) (sub : Icc a b ⊆ I)
    (hs : s ∈ Ioo a b) (ex : x s = ξ)
    (uniq : ∀ J y, ClassicalIVP (DomainSlice U p) (FieldSlice f p) J y s ξ →
      EqOn y x (J ∩ I))
    {T : Set ((ℝ × E) × P)} (hT : IsCompact T) (hTU : T ⊆ U) (hp : 0 < ρ)
    (tube : ∀ t ∈ Icc a b, ∀ z, dist z (x t) ≤ ρ → ∀ q, dist q p ≤ ρ → ((t,z),q) ∈ T)
    (S : ℕ → Icc a b) (q : ℕ → P) (J : ℕ → Set ℝ) (y : ℕ → ℝ → E)
    (hS : Tendsto (fun j => (S j).val) atTop (𝓝 s))
    (hq : Tendsto q atTop (𝓝 p)) (hv : Tendsto (fun j => y j (S j)) atTop (𝓝 ξ))
    (hy : ∀ j, MaximalClassicalSolution (DomainSlice U (q j)) (FieldSlice f (q j)) (J j) (y j) ∧
      (S j).val ∈ J j ∧ dist (y j (S j)) (x (S j)) < ρ ∧ dist (q j) p ≤ ρ) :
    (∀ᶠ j in atTop, Icc a b ⊆ J j) ∧ TendstoUniformlyOn y x atTop (Icc a b) := by
  have op (j) : IsOpen (DomainSlice U (q j)) :=
    ho.preimage (continuous_id.prodMk continuous_const)
  have cf (j) : ContinuousOn (Function.uncurry (FieldSlice f (q j))) (DomainSlice U (q j)) :=
    hf.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ h => h)
  have oj (j) := (hy j).1.isOpen (op j) (cf j)
  have stops (j : ℕ) : ∃ l r : Icc a b, l.val ≤ (S j).val ∧ (S j).val ≤ r.val ∧ Icc l.val r.val ⊆ J j ∧
      (∀ t ∈ Icc l.val r.val, dist (y j t) (x t) ≤ ρ) ∧
      (a < l.val → dist (y j l) (x l) = ρ) ∧ (r.val < b → dist (y j r) (x r) = ρ) := by
    let K := T ∩ Prod.snd ⁻¹' {q j}
    have hk : IsCompact K := hT.inter_right (isClosed_singleton.preimage continuous_snd)
    have kd : Prod.fst '' K ⊆ DomainSlice U (q j) := by
      rintro _ ⟨⟨w,r⟩,⟨hw,hr⟩,rfl⟩
      change r = q j at hr
      subst r
      exact hTU hw
    exact stopTimes (op j) (cf j) (hy j).1 (hy j).2.1 (S j).property hx (hy j).2.2.1
      _ (hk.image continuous_fst) kd fun t ht z hz =>
        ⟨((t,z),q j),⟨tube t ht z hz _ (hy j).2.2.2,rfl⟩,rfl⟩
  choose L R hL hR dom near wallL wallR using stops
  have lr (j) := (hL j).trans (hR j)
  let Y := fun j (t : Icc a b) => y j (projIcc (L j).val (R j).val (lr j) t.val)
  have agree (j) (t : Icc a b) (ht : t ∈ Icc (L j) (R j)) : Y j t = y j t := by
    unfold Y
    rw [projIcc_of_mem (lr j) (show t.val ∈ Icc (L j).val (R j).val from ht)]
  have graph (j) (t) (ht : t ∈ Icc (L j).val (R j).val) : ((t,y j t),q j) ∈ T :=
    tube t ⟨(L j).property.1.trans ht.1,ht.2.trans (R j).property.2⟩ _
      (near j t ht) _ (hy j).2.2.2
  obtain ⟨B,hB⟩ := hT.exists_bound_of_continuousOn (hf.mono hTU)
  let m := max B 0
  have hm : 0 ≤ m := le_max_right _ _
  have inc (j) (u v : Icc a b) (huv : u ≤ v) :
      dist (Y j u) (Y j v) ≤ ∫ _t in u.val..v.val, m := by
    let c := projIcc (L j).val (R j).val (lr j)
    have der (t) (ht : t ∈ Icc (L j).val (R j).val) :
        HasDerivWithinAt (y j) (f t (y j t) (q j)) (Icc (L j).val (R j).val) t :=
      ((hy j).1.1.2.2.2.2 t (dom j ht)).mono (dom j)
    have bound (t) (ht : t ∈ Icc (L j).val (R j).val) : ‖f t (y j t) (q j)‖ ≤ m :=
      (hB _ (graph j t ht)).trans (le_max_left _ _)
    have e := (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le der bound
      (c v).property (c u).property
    rw [dist_eq_norm,intervalIntegral.integral_const,smul_eq_mul,mul_comm]
    refine e.trans (mul_le_mul_of_nonneg_left ?_ hm)
    have w : dist (c u) (c v) ≤ 1 * dist u.val v.val :=
      (LipschitzWith.projIcc (lr j)).dist_le_mul _ _
    rwa [one_mul,Subtype.dist_eq,dist_eq_norm,Real.dist_eq,abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (show u.val ≤ v.val from huv))] at w
  let s₀ : Icc a b := ⟨s,hs.1.le,hs.2.le⟩
  have init : Tendsto (fun j => Y j (S j)) atTop (𝓝 (x s₀)) := by
    change Tendsto _ _ (𝓝 (x s))
    rw [ex]
    exact hv.congr (fun j => (agree j _ ⟨hL j,hR j⟩).symm)
  have ts : Tendsto S atTop (𝓝 s₀) := tendsto_subtype_rng.mpr hS
  have compact := (Stopped.stoppedLimit s₀ (fun t => x t) ρ L S R Y (fun _ => m)
    hs.1 hs.2 (continuousOn_iff_continuous_domRestrict.mp hx) hp
    (fun j => ⟨hL j,hR j⟩) ts init
    (fun j t ht => by rw [agree j t ht]; exact near j t ht)
    (fun j t ht => by
      unfold Y
      rw [projIcc_of_le_left (lr j) (show t.val ≤ (L j).val from ht),
          projIcc_of_le_left (lr j) le_rfl])
    (fun j t ht => by
      unfold Y
      rw [projIcc_of_right_le (lr j) (show (R j).val ≤ t.val from ht),
          projIcc_of_right_le (lr j) le_rfl])
    (integrableOn_const (isCompact_Icc.measure_lt_top.ne)) (Eventually.of_forall fun _ => hm) inc).2
    (fun j h => by rw [agree j _ ⟨le_rfl,lr j⟩]; exact wallL j h)
    (fun j h => by rw [agree j _ ⟨lr j,le_rfl⟩]; exact wallR j h)
  obtain ⟨full,conv⟩ := compact.2 (by
    intro g l r z hj hls hsr
    obtain ⟨hg,hl,hr,hz,hu⟩ := hj
    let Z := fun t => z (projIcc a b (hs.1.trans hs.2).le t)
    have ez (t : Icc a b) : Z t = z t := by
      unfold Z
      rw [projIcc_of_mem _ t.property]
    have cz : Continuous Z := hz.comp (LipschitzWith.projIcc _).continuous
    have zs : Z s = ξ := by
      rw [show Z s = z s₀ from ez s₀]
      exact tendsto_nhds_unique (hu.tendsto_comp hz.continuousAt (ts.comp hg.tendsto_atTop))
        (init.comp hg.tendsto_atTop) |>.trans ex
    have sol (t) (ht : t ∈ Ioo l.val r.val) :
        ((t,Z t),p) ∈ T ∧ HasDerivAt Z (f t (Z t) p) t := by
      obtain ⟨c,hc,ct⟩ := exists_between ht.1
      obtain ⟨d,td,hd⟩ := exists_between ht.2
      have ev : ∀ᶠ n in atTop, (L (g n)).val < c ∧ d < (R (g n)).val :=
        ((tendsto_subtype_rng.mp hl).eventually (gt_mem_nhds hc)).and
          ((tendsto_subtype_rng.mp hr).eventually (lt_mem_nhds hd))
      apply limitDerivative (f := f) (y := y ∘ g) hT (hf.mono hTU)
        (hq.comp hg.tendsto_atTop) _ _ (show t ∈ Ioo c d from ⟨ct,td⟩)
      · apply Metric.tendstoUniformlyOn_iff.mpr
        intro ε hε
        filter_upwards [ev,Metric.tendstoUniformly_iff.mp hu ε hε] with n hn hn' w hw
        let W : Icc a b := ⟨w,l.property.1.trans (hc.trans hw.1).le,
          (hw.2.trans hd).le.trans r.property.2⟩
        have e := hn' W
        change dist (z W) (Y (g n) W) < ε at e
        rw [← ez W,agree _ _ ⟨(hn.1.trans hw.1).le,(hw.2.trans hn.2).le⟩] at e
        exact e
      · filter_upwards [ev] with n hn w hw
        have hw' : w ∈ Icc (L (g n)).val (R (g n)).val :=
          ⟨(hn.1.trans hw.1).le,(hw.2.trans hn.2).le⟩
        have hwJ := dom (g n) hw'
        exact ⟨graph _ w hw',((hy (g n)).1.1.2.2.2.2 w hwJ).hasDerivAt
          ((oj _).mem_nhds hwJ)⟩
    have sm : s ∈ Ioo l.val r.val := ⟨hls,hsr⟩
    have ivp : ClassicalIVP (DomainSlice U p) (FieldSlice f p) (Ioo l.val r.val) Z s ξ := by
      obtain ⟨w,hw,ws⟩ := exists_between sm.1
      refine ⟨⟨⟨ordConnected_Ioo,⟨w,⟨hw,ws.trans sm.2⟩,s,sm,ws.ne⟩⟩,
        fun t ht => hTU (sol t ht).1,cz.continuousOn,?_,
        fun t ht => (sol t ht).2.hasDerivWithinAt⟩,sm,zs⟩
      exact hf.comp ((continuous_id.prodMk cz).prodMk continuous_const).continuousOn
        (fun t ht => hTU (sol t ht).1)
    intro t ht
    rw [← ez t]
    exact uniq _ _ ivp ⟨ht,sub t.property⟩)
  have covers (j) (e : (L j).val = a ∧ (R j).val = b) (t : Icc a b) :
      t ∈ Icc (L j) (R j) := by
    change t.val ∈ Icc (L j).val (R j).val
    rw [e.1,e.2]
    exact t.property
  constructor
  · filter_upwards [full] with j hj
    exact fun t ht => dom j (covers j ⟨hj.1,hj.2.1⟩ ⟨t,ht⟩)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [full,Metric.tendstoUniformly_iff.mp conv ε hε] with j hj he t ht
  have e := he ⟨t,ht⟩
  rw [agree _ _ (covers j ⟨hj.1,hj.2.1⟩ ⟨t,ht⟩)] at e
  exact e

theorem referenceDependence : referenceDependenceType := by
  intro E P _ _ _ _ _ _ U f I x s ξ p ho hf oi hx uniq S v q hS hv hq J y hy K hk hki
  have si := hx.2.1
  have ks : insert s K ⊆ I := insert_subset si hki
  obtain ⟨u,hu⟩ := (hk.insert s).exists_isLeast (by exact ⟨s,Or.inl rfl⟩)
  obtain ⟨w,hw⟩ := (hk.insert s).exists_isGreatest (by exact ⟨s,Or.inl rfl⟩)
  obtain ⟨a,ha,au⟩ := ((show ∀ᶠ t in 𝓝[<] u, t ∈ I from
    mem_nhdsWithin_of_mem_nhds (oi.mem_nhds (ks hu.1))).and eventually_mem_nhdsWithin).exists
  obtain ⟨b,hb,wb⟩ := ((show ∀ᶠ t in 𝓝[>] w, t ∈ I from
    mem_nhdsWithin_of_mem_nhds (oi.mem_nhds (ks hw.1))).and eventually_mem_nhdsWithin).exists
  have inner (t) (ht : t ∈ insert s K) : t ∈ Ioo a b :=
    ⟨lt_of_lt_of_le au (hu.2 ht),lt_of_le_of_lt (hw.2 ht) wb⟩
  have hs := inner s (Or.inl rfl)
  have sub := hx.1.1.1.out ha hb
  have cx := hx.1.2.2.1.mono sub
  let G := fun t => ((t,x t),p)
  have cg : ContinuousOn G (Icc a b) := (continuousOn_id.prodMk cx).prodMk continuousOn_const
  have kg := isCompact_Icc.image_of_continuousOn cg
  have gu : G '' Icc a b ⊆ U := image_subset_iff.mpr fun t ht => hx.1.2.1 t (sub ht)
  obtain ⟨ρ,hρ,hTU⟩ := kg.exists_cthickening_subset_open ho gu
  have tube (t) (ht : t ∈ Icc a b) (z) (hz : dist z (x t) ≤ ρ)
      (r) (hr : dist r p ≤ ρ) : ((t,z),r) ∈ cthickening ρ (G '' Icc a b) := by
    apply mem_cthickening_of_dist_le _ _ _ _ (mem_image_of_mem G ht)
    simp [G,Prod.dist_eq,max_le_iff,hρ.le,hz,hr]
  have ts := (hx.1.2.2.1.continuousAt (oi.mem_nhds si)).tendsto.comp hS
  have gap : Tendsto (fun n => dist (v n) (x (S n))) atTop (𝓝 0) := by
    simpa [Function.comp_def,hx.2.2] using hv.dist ts
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((hS.eventually (Ioo_mem_nhds hs.1 hs.2)).and
    ((gap.eventually (gt_mem_nhds hρ)).and (Metric.tendsto_nhds.mp hq ρ hρ)))
  let A : ℕ → Icc a b := fun j => ⟨S (j+N),Ioo_subset_Icc_self (hN _ (Nat.le_add_left N j)).1⟩
  have data (j) : MaximalClassicalSolution (DomainSlice U (q (j+N)))
      (FieldSlice f (q (j+N))) (J (j+N)) (y (j+N)) ∧
      (A j).val ∈ J (j+N) ∧ dist (y (j+N) (A j)) (x (A j)) < ρ ∧ dist (q (j+N)) p ≤ ρ := by
    have e := hN _ (Nat.le_add_left N j)
    refine ⟨(hy _).1,(hy _).2.1,?_,e.2.2.le⟩
    change dist (y (j+N) (S (j+N))) _ < ρ
    rw [(hy _).2.2]
    exact e.2.1
  have vals : Tendsto (fun j => y (j+N) (A j)) atTop (𝓝 ξ) :=
    (hv.comp (tendsto_add_atTop_nat N)).congr fun j => (hy (j+N)).2.2.symm
  obtain ⟨cover,cv⟩ := onSegment ho hf cx sub hs hx.2.2 uniq kg.cthickening hTU hρ tube A
    (fun j => q (j+N)) (fun j => J (j+N)) (fun j => y (j+N))
    (hS.comp (tendsto_add_atTop_nat N)) (hq.comp (tendsto_add_atTop_nat N)) vals data
  have kc : K ⊆ Icc a b := fun t ht => Ioo_subset_Icc_self (inner t (Or.inr ht))
  constructor
  · obtain ⟨n,hn⟩ := eventually_atTop.1 cover
    refine eventually_atTop.2 ⟨n+N,fun j hj => ?_⟩
    have h : n ≤ j-N := by omega
    simpa [Nat.sub_add_cancel (show N ≤ j by omega)] using kc.trans (hn _ h)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  obtain ⟨n,hn⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.mp cv ε hε)
  refine eventually_atTop.2 ⟨n+N,fun j hj t ht => ?_⟩
  simpa [Nat.sub_add_cancel (show N ≤ j by omega)] using hn (j-N) (by omega) t (kc ht)

end
end FourVolumes.EQ02
