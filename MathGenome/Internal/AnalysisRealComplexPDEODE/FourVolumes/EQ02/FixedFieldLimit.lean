import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.FixedFieldLimit
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.StartControl
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.StoppedLimit
import Batteries.Tactic.OpenPrivate

open Set Filter Topology MeasureTheory Metric
open scoped Interval
namespace FourVolumes.EQ02.FixedFieldLimit
universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {U : Set (ℝ × E)} {f : ℝ → E → E} {I K : Set ℝ} {x y : ℝ → E} {a b s c d ρ : ℝ}
open private firstExit from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.ACEscape
set_option maxHeartbeats 800000

private lemma stop (hf : LocalCaratheodory U f) (hy : MaximalACSolution U f K y)
    (hs : s ∈ K) (near : dist (y s) (x s) < ρ)
    (hx : ContinuousOn x (Icc c d)) (sub : ∀ q ∈ Icc c d, ∀ z ∈ closedBall (x q) ρ, (q,z) ∈ U)
    (hs' : s ∈ Icc c d) (t : ℝ) (ht : t ∈ Icc c d) :
    ∃ p ∈ uIcc s t, (∀ q ∈ uIcc s p, q ∈ K ∧ dist (y q) (x q) ≤ ρ) ∧
      (p ≠ t → dist (y p) (x p) = ρ) := by
  have seg := ordConnected_Icc.uIcc_subset hs' ht
  by_cases bad : ∃ q ∈ uIcc s t, q ∈ K ∧ ρ ≤ dist (y q) (x q)
  · obtain ⟨q,hq,hk,hb⟩ := bad
    have sq := ordConnected_uIcc.uIcc_subset (left_mem_uIcc (a := s) (b := t)) hq
    have sk := hy.1.1.1.uIcc_subset hs hk
    have cy := (ACPrimitive.continuous_of_local_ac hy.1.1.1 hy.1.2.2.1).mono sk
    have cx := hx.mono (sq.trans seg)
    obtain ⟨p,hp,far,before⟩ := firstExit (z := (0:E)) (r := ρ) (cy.sub cx)
      (by simpa [dist_eq_norm] using hb)
    simp only [dist_zero_right, Pi.sub_apply, ← dist_eq_norm] at far before
    have sp : uIcc s p ⊆ uIcc s q := ordConnected_uIcc.uIcc_subset left_mem_uIcc hp
    obtain ⟨w,hw,he⟩ := isPreconnected_uIcc.intermediate_value left_mem_uIcc right_mem_uIcc
      (((cy.sub cx).norm).mono sp) (show ρ ∈ Icc ‖(y - x) s‖ ‖(y - x) p‖ from by simpa [dist_eq_norm] using And.intro near.le far)
    change ‖y w - x w‖ = ρ at he
    rw [← dist_eq_norm] at he
    have eq : dist (y p) (x p) = ρ := by
      by_cases e : w = p
      · subst w; exact he
      · exact False.elim ((before w hw e).ne he)
    refine ⟨p,sq hp,fun w hw => ⟨sk (sp hw),?_⟩,fun _ => eq⟩
    by_cases e : w = p
    · subst w; exact eq.le
    exact (before w hw e).le
  push Not at bad
  suffices h : t ∈ K from ⟨t,right_mem_uIcc,fun q hq =>
    ⟨hy.1.1.1.uIcc_subset hs h hq,(bad q hq (hy.1.1.1.uIcc_subset hs h hq)).le⟩,fun e => (e rfl).elim⟩
  let := FiniteDimensional.proper ℝ E
  let A := Icc c d ×ˢ closedBall (0:E) ρ
  let g : ℝ × E → ℝ × E := fun z => (z.1,x z.1 + z.2)
  have cg : ContinuousOn g A := continuousOn_fst.prodMk
    ((hx.comp continuousOn_fst (fun _ h => h.1)).add continuousOn_snd)
  have gu : g '' A ⊆ U := by
    rintro _ ⟨⟨q,z⟩,⟨hq,hz⟩,rfl⟩
    exact sub q hq _ (by simpa [mem_closedBall,dist_eq_norm] using hz)
  have noEnd (p : ℝ) (hp : p ∈ closure K) (hb : p ∈ upperBounds K ∨ p ∈ lowerBounds K)
      (h : ∀ᶠ q in 𝓝[K] p, q ∈ uIcc s t) : False := by
    have := mem_closure_iff_nhdsWithin_neBot.mp hp
    have he := ACMaximal.escape hf hy p hb _
      ((isCompact_Icc.prod (isCompact_closedBall _ _)).image_of_continuousOn cg) gu
    obtain ⟨q,hq,hk,hq'⟩ := (he.and ((eventually_mem_set.mpr self_mem_nhdsWithin).and h)).exists
    exact hq ⟨(q,y q - x q),⟨seg hq',by simpa [mem_closedBall,dist_eq_norm] using (bad q hq' hk).le⟩,
      by simp [g]⟩
  obtain ⟨l,r,⟨hl,hr⟩,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp ((ACMaximal.isOpen_interval hf hy).mem_nhds hs)
  obtain ⟨v,hv,hv'⟩ := exists_between hr
  obtain ⟨w,hw,hw'⟩ := exists_between hl
  by_contra hn
  rcases le_total s t with h|h
  · have ub : t ∈ upperBounds K := fun _ hq => le_of_not_gt fun e => hn (hy.1.1.1.out hs hq ⟨h,e.le⟩)
    have bd : BddAbove K := ⟨t,ub⟩
    apply noEnd _ (csSup_mem_closure ⟨s,hs⟩ bd) (.inl fun _ hq => le_csSup bd hq)
    have lt := hv.trans_le (le_csSup bd (hsub ⟨hl.trans hv,hv'⟩))
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds lt)] with q hq hq'
    exact mem_uIcc.mpr (.inl ⟨le_of_lt hq',ub hq⟩)
  · have lb : t ∈ lowerBounds K := fun _ hq => le_of_not_gt fun e => hn (hy.1.1.1.out hq hs ⟨e.le,h⟩)
    have bd : BddBelow K := ⟨t,lb⟩
    apply noEnd _ (csInf_mem_closure ⟨s,hs⟩ bd) (.inr fun _ hq => csInf_le bd hq)
    have lt := (csInf_le bd (hsub ⟨hw,hw'.trans hr⟩)).trans_lt hw'
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds lt)] with q hq hq'
    exact mem_uIcc.mpr (.inr ⟨lb hq,le_of_lt hq'⟩)

private lemma pass (hf : LocalCaratheodory U f) {t : ℝ} {z : ℝ → E}
    (cz : ContinuousOn z (uIcc s t)) (gz : GraphIn U (uIcc s t) z)
    (Y : ℕ → ℝ → E) (K' : ℕ → Set ℝ) (sol : ∀ n, ACSolution U f (K' n) (Y n))
    (sub : ∀ᶠ n in atTop, uIcc s t ⊆ K' n)
    (un : TendstoUniformlyOn Y z atTop (uIcc s t)) :
    z t = z s + ∫ q in s..t, f q (z q) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 sub
  let W := fun n => Y (n+N)
  have hn : Tendsto (fun n : ℕ => n+N) atTop atTop := tendsto_atTop_mono
    (fun n => Nat.le_add_right n N) tendsto_id
  have hw n := hN (n+N) (Nat.le_add_left _ _)
  have h := D02_02.compactGraph (J := uIcc s t) isCompact_uIcc (subset_univ _) hf.2
  have cw : ∀ n, ContinuousOn (W n) (uIcc s t) := fun n =>
    (ACPrimitive.continuous_of_local_ac (sol _).1.1 (sol _).2.2.1).mono (hw n)
  have gw : ∀ n, GraphIn U (uIcc s t) (W n) := fun n q hq => (sol _).2.1 q (hw n hq)
  have uw : TendstoUniformlyOn W z atTop (uIcc s t) := fun u hu => hn.eventually (un u hu)
  obtain ⟨iz,lim⟩ := h z cz gz
  have ilim : Tendsto (fun n => ∫ q in s..t, f q (W n q)) atTop (𝓝 (∫ q in s..t, f q (z q))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) (lim W cw gw uw)
    rw [← intervalIntegral.integral_sub (intervalIntegrable_iff.mpr ((h _ (cw n) (gw n)).1.mono_set uIoc_subset_uIcc))
      (intervalIntegrable_iff.mpr (iz.mono_set uIoc_subset_uIcc)), uIcc, integral_Icc_eq_integral_Ioc]
    exact intervalIntegral.norm_integral_le_integral_norm_uIoc
  apply tendsto_nhds_unique (uw.tendsto_at right_mem_uIcc)
  apply ((uw.tendsto_at left_mem_uIcc).add ilim).congr'
  exact Eventually.of_forall fun n =>
    ((ACPrimitive.rebase (sol _) s (hw n left_mem_uIcc)).2.2.2.2.2 t (hw n right_mem_uIcc)).symm

private lemma identify (hf : LocalCaratheodory U f) (hx : ACSolution U f I x)
    (hi : Icc c d ⊆ I) (hs : s ∈ Icc c d) (uniq : UniqueAt U f s (x s))
    (sub : ∀ q ∈ Icc c d, ∀ z ∈ closedBall (x q) ρ, (q,z) ∈ U)
    (Y : ℕ → ℝ → E) (D : ℕ → Set ℝ) (sol : ∀ n, ACSolution U f (D n) (Y n))
    (start : Tendsto (fun n => Y n s) atTop (𝓝 (x s)))
    (L R : ℕ → Icc c d) (W : ℕ → Icc c d → E)
    (ok : ∀ n (q : Icc c d), q ∈ Icc (L n) (R n) →
      q.val ∈ D n ∧ dist (Y n q) (x q) ≤ ρ ∧ W n q = Y n q)
    (g : ℕ → ℕ) (l r : Icc c d) (z : Icc c d → E) (joint : Stopped.Joint L R W g l r z)
    (hl : l.val < s) (hr : s < r.val) : EqOn z (fun q => x q) (Ioo l r) := by
  let Z := z ∘ projIcc c d (hs.1.trans hs.2)
  have cz : Continuous Z := joint.2.2.2.1.comp continuous_projIcc
  have ze (q : Icc c d) : Z q = z q := by simp [Z]
  have inner : Ioo l.val r.val ⊆ Icc c d := fun q hq =>
    ⟨l.property.1.trans hq.1.le,hq.2.le.trans r.property.2⟩
  have si : s ∈ Ioo l.val r.val := ⟨hl,hr⟩
  have ev (t : ℝ) (ht : t ∈ Ioo l.val r.val) :
      ∀ᶠ n in atTop, ∀ q ∈ uIcc s t, q ∈ D (g n) ∧ dist (Y (g n) q) (x q) ≤ ρ ∧
      ∀ hq : q ∈ Icc c d, W (g n) ⟨q,hq⟩ = Y (g n) q := by
    filter_upwards [(tendsto_subtype_rng.mp joint.2.1).eventually
      (gt_mem_nhds (lt_min hl ht.1)), (tendsto_subtype_rng.mp joint.2.2.1).eventually
      (lt_mem_nhds (max_lt hr ht.2))] with n hn hn' q hq
    have h := ok (g n) ⟨q,inner (ordConnected_Ioo.uIcc_subset si ht hq)⟩
      ⟨show (L (g n)).val ≤ q from hn.le.trans hq.1,show q ≤ (R (g n)).val from hq.2.trans hn'.le⟩
    exact ⟨h.1,h.2.1,fun _ => h.2.2⟩
  have un (t : ℝ) (ht : t ∈ Ioo l.val r.val) :
      TendstoUniformlyOn (Y ∘ g) Z atTop (uIcc s t) := by
    intro u hu
    filter_upwards [ev t ht,joint.2.2.2.2 u hu] with n hn hn' q hq
    have h := inner (ordConnected_Ioo.uIcc_subset si ht hq)
    have e := hn' ⟨q,h⟩
    rw [Function.comp_apply,(hn q hq).2.2 h,← ze] at e
    exact e
  have gz : GraphIn U (Ioo l.val r.val) Z := by
    intro t ht
    apply sub t (inner ht)
    exact le_of_tendsto (((un t ht).tendsto_at right_mem_uIcc).dist
      (tendsto_const_nhds (x := x t))) ((ev t ht).mono fun n hn => (hn t right_mem_uIcc).2.1)
  have eq : Z s = x s := tendsto_nhds_unique ((un s si).tendsto_at right_mem_uIcc)
    (start.comp joint.1.tendsto_atTop)
  have pr := (ACPrimitive.iff_integral (ξ := Z s) hf ordConnected_Ioo gz si).mpr
    ⟨cz.continuousOn,fun t ht => pass hf cz.continuousOn
      (fun q hq => gz q (ordConnected_Ioo.uIcc_subset si ht hq)) (Y ∘ g) (D ∘ g)
      (fun n => sol _) ((ev t ht).mono fun n hn q hq => (hn q hq).1) (un t ht)⟩
  obtain ⟨v,hv,hv2⟩ := exists_between hr
  have az : ACSolution U f (Ioo l.val r.val) Z :=
    ⟨⟨ordConnected_Ioo,⟨s,si,v,⟨hl.trans hv,hv2⟩,hv.ne⟩⟩,gz,pr.1,pr.2.1⟩
  intro q hq
  rw [← ze]
  exact uniq _ _ _ _ ⟨az,si,eq⟩ ⟨hx,hi hs,rfl⟩ ⟨hq,hi (inner hq)⟩

private lemma increment {m : ℝ → ℝ} (hm : IntegrableOn m (Icc c d)) (hp : ∀ t, 0 ≤ m t)
    (hb : ∀ᵐ t ∂volume.restrict (Icc c d), ∀ z ∈ closedBall (x t) ρ, ‖f t z‖ ≤ m t)
    (hy : ACSolution U f K y) (hab : a ≤ b)
    (ok : ∀ t ∈ Icc a b, t ∈ K ∧ dist (y t) (x t) ≤ ρ)
    (v w : Icc c d) (h : v ≤ w) :
    dist (y (projIcc a b hab v)) (y (projIcc a b hab w)) ≤ ∫ t in v.val..w.val, m t := by
  let p := projIcc a b hab v
  let q := projIcc a b hab w
  have pq : p.val ≤ q.val := monotone_projIcc hab (show v.val ≤ w.val from h)
  have inc : Ι p.val q.val ⊆ Ioc v.val w.val := by
    rw [uIoc_of_le pq]
    intro t ht
    change max a (min b v.val) < t ∧ t ≤ max a (min b w.val) at ht
    change v.val < t ∧ t ≤ w.val
    grind
  have sub : Ioc v.val w.val ⊆ Icc c d := Ioc_subset_Icc_self.trans
    (ordConnected_Icc.out v.property w.property)
  obtain ⟨hi,eq⟩ := ACPrimitive.primitive_of_local_ac hy.1.1 hy.2.2.1 hy.2.2.2
    _ (ok _ p.property).1 _ (ok _ q.property).1
  change dist (y p.val) (y q.val) ≤ _
  rw [dist_comm, dist_eq_norm, eq, add_sub_cancel_left,intervalIntegral.integral_of_le (show v.val ≤ w.val from h)]
  refine intervalIntegral.norm_integral_le_integral_norm_uIoc.trans
    ((setIntegral_mono_ae_restrict (intervalIntegrable_iff.mp hi).norm
      (hm.mono_set (inc.trans sub)) ?_).trans
      (setIntegral_mono_set (hm.mono_set sub) (Eventually.of_forall hp) (Eventually.of_forall fun _ => @inc _)))
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (inc.trans sub) hb,
    ae_restrict_mem measurableSet_uIoc] with t ht ht'
  exact ht _ (ok t (ordConnected_Icc.uIcc_subset p.property q.property (uIoc_subset_uIcc ht'))).2

private lemma sequenceLimit (hf : LocalCaratheodory U f) (hx : ACSolution U f I x)
    (hi : Icc c d ⊆ I) (hs : s ∈ Ioo c d) (uniq : UniqueAt U f s (x s))
    (hr : 0 < ρ) (sub : ∀ q ∈ Icc c d, ∀ z ∈ closedBall (x q) ρ, (q,z) ∈ U)
    {m : ℝ → ℝ} (hm : IntegrableOn m (Icc c d)) (hp : ∀ t, 0 ≤ m t)
    (hb : ∀ᵐ t ∂volume.restrict (Icc c d), ∀ z ∈ closedBall (x t) ρ, ‖f t z‖ ≤ m t)
    (Y : ℕ → ℝ → E) (D : ℕ → Set ℝ) (sol : ∀ n, MaximalACSolution U f (D n) (Y n))
    (near : ∀ n, s ∈ D n ∧ dist (Y n s) (x s) < ρ)
    (start : Tendsto (fun n => Y n s) atTop (𝓝 (x s))) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n in atTop, Icc c d ⊆ D n ∧ ∀ t ∈ Icc c d, dist (Y n t) (x t) < ε := by
  let := FiniteDimensional.proper ℝ E
  have sc := Ioo_subset_Icc_self hs
  have cd := sc.1.trans sc.2
  have cx := (ACPrimitive.continuous_of_local_ac hx.1.1 hx.2.2.1).mono hi
  have stops n := stop hf (sol n) (near n).1 (near n).2 cx sub sc
  choose l hl ol wl using fun n => stops n c (left_mem_Icc.mpr cd)
  choose r hr' orr wr using fun n => stops n d (right_mem_Icc.mpr cd)
  simp only [uIcc_of_ge sc.1] at hl
  simp only [uIcc_of_le sc.2] at hr'
  let L : ℕ → Icc c d := fun n => ⟨l n,(hl n).1,(hl n).2.trans sc.2⟩
  let R : ℕ → Icc c d := fun n => ⟨r n,sc.1.trans (hr' n).1,(hr' n).2⟩
  have lr n := (hl n).2.trans (hr' n).1
  let W : ℕ → Icc c d → E := fun n q => Y n (projIcc _ _ (lr n) q)
  have good n (t : ℝ) (ht : t ∈ Icc (l n) (r n)) : t ∈ D n ∧ dist (Y n t) (x t) ≤ ρ := by
    rcases le_total t s with h|h
    · exact ol n t (mem_uIcc.mpr (.inr ⟨ht.1,h⟩))
    exact orr n t (mem_uIcc.mpr (.inl ⟨h,ht.2⟩))
  have eq n (q : Icc c d) (hq : q ∈ Icc (L n) (R n)) : W n q = Y n q := by
    unfold W
    rw [projIcc_of_mem _ (show q.val ∈ Icc (l n) (r n) from hq)]
  let S : Icc c d := ⟨s,sc⟩
  have ord n : L n ≤ S ∧ S ≤ R n := ⟨(hl n).2,(hr' n).1⟩
  have res := (Stopped.stoppedLimit S (fun q => x q) ρ L (fun _ => S) R W m hs.1 hs.2
    cx.domRestrict hr ord tendsto_const_nhds
    (start.congr' (Eventually.of_forall fun n => (eq n S (ord n)).symm))
    (fun n q hq => by rw [eq n q hq]; exact (good n q hq).2)
    (fun n q hq => by
      unfold W
      rw [projIcc_of_le_left _ (show q.val ≤ l n from hq),projIcc_of_le_left _ (show (L n).val ≤ l n from le_rfl)])
    (fun n q hq => by
      unfold W
      rw [projIcc_of_right_le _ (show r n ≤ q.val from hq),projIcc_of_right_le _ (show r n ≤ (R n).val from le_rfl)])
    hm (Eventually.of_forall hp) (fun n => increment hm hp hb (sol n).1 (lr n) (good n))).2
    (fun n h => by rw [eq n _ (left_mem_Icc.mpr (show L n ≤ R n from lr n))]; exact wl n h.ne')
    (fun n h => by rw [eq n _ (right_mem_Icc.mpr (show L n ≤ R n from lr n))]; exact wr n h.ne)
  obtain ⟨ends,un⟩ := res.2 (identify hf hx hi sc uniq sub Y D (fun n => (sol n).1) start L R W
    (fun n q hq => ⟨(good n q hq).1,(good n q hq).2,eq n q hq⟩))
  filter_upwards [ends,Metric.tendstoUniformly_iff.mp un ε he] with n hn hn'
  have allq (t : ℝ) (ht : t ∈ Icc c d) : (⟨t,ht⟩ : Icc c d) ∈ Icc (L n) (R n) :=
    ⟨hn.1.trans_le ht.1,ht.2.trans_eq hn.2.1.symm⟩
  refine ⟨fun t ht => (good n t (allq t ht)).1,fun t ht => ?_⟩
  have h := hn' ⟨t,ht⟩
  rw [eq n _ (allq t ht),dist_comm] at h
  exact h

theorem convergence : convergenceType.{u} := by
  intro E _ _ _ U f I x a b s hf ho hx hi hs uniq τ ξ ht hz ε he
  obtain ⟨⟨c,d,ρ,ca,bd,inc,hr,sub,m,hm,hp,hb⟩,arr⟩ := StartControl.fixed ho hx hi hs hf
  have reach := arr τ ξ ht hz
  by_contra fail
  have bad := (not_eventually.mp fail).and_eventually (reach ρ hr)
  obtain ⟨g,hg,allbad⟩ := extraction_of_frequently_atTop bad
  have counter (n : ℕ) : ∃ D Y, MaximalACSolution U f D Y ∧ BasedAt D Y (τ (g n)) (ξ (g n)) ∧
      ¬ (Icc a b ⊆ D ∧ ∀ t ∈ Icc a b, dist (Y t) (x t) < ε) := by
    by_contra! none
    exact (allbad n).1 ⟨(allbad n).2.1,none⟩
  choose D Y sol base misses using counter
  have near n := (allbad n).2.2 _ _ (sol n) (base n)
  have start : Tendsto (fun n => Y n s) atTop (𝓝 (x s)) := by
    refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
    filter_upwards [hg.tendsto_atTop.eventually (reach δ hδ)] with n hn
    exact (hn.2 _ _ (sol n) (base n)).2
  have sc : s ∈ Ioo c d := ⟨ca.trans_le hs.1,hs.2.trans_lt bd⟩
  have ev := sequenceLimit hf hx inc sc uniq hr (sub 0) hm hp
    (hb.mono fun _ h => h 0) Y D sol near start ε he
  obtain ⟨n,hn,good⟩ := ev.exists
  have sub' : Icc a b ⊆ Icc c d := Icc_subset_Icc ca.le bd.le
  exact misses n ⟨sub'.trans hn,fun t h => good t (sub' h)⟩

open private enlarge from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.StartControl

theorem lifetimes : lifetimesType.{u} := by
  intro E _ _ _ U f hf uniq
  have op : IsOpen (domain U f) := by
    rw [← isClosed_compl_iff, ← isSeqClosed_iff_isClosed]
    intro w p hw lim
    rintro ⟨K,y,hy,base,obs⟩
    have ho := ACMaximal.isOpen_interval hf hy
    have seg := hy.1.1.1.uIcc_subset base.1 obs
    obtain ⟨a,b,ha,hb,hi⟩ := enlarge (show min p.2.1 p.1 ≤ max p.2.1 p.1 from min_le_max)
      (mem_nhdsSet_iff_forall.mpr fun t ht => ho.mem_nhds (seg ht))
    have hs : p.2.1 ∈ Icc a b := ⟨ha.le.trans (min_le_left _ _),(le_max_left _ _).trans hb.le⟩
    have ht : Icc a b ∈ 𝓝 p.1 :=
      Icc_mem_nhds (ha.trans_le (min_le_right _ _)) ((le_max_right _ _).trans_lt hb)
    have hu := uniq _ (hy.1.2.1 _ base.1)
    have hz : Tendsto (fun n => (w n).2.2) atTop (𝓝 (y p.2.1)) := by
      rw [base.2]; exact lim.snd_nhds.snd_nhds
    have ev := convergence hf ho hy.1 hi hs hu (fun n => (w n).2.1) _ lim.snd_nhds.fst_nhds hz 1 one_pos
    obtain ⟨n,⟨⟨D,Y,sol,init⟩,good⟩,hn⟩ := (ev.and (lim.fst_nhds.eventually (eventually_mem_set.mpr ht))).exists
    exact hw n ⟨D,Y,sol,init,(good D Y sol init).1 hn⟩
  have slice (p : ℝ × E) (t : ℝ) (ht : (t,p) ∈ domain U f) :
      ∀ᶠ q in 𝓝[U] p, (t,q) ∈ domain U f :=
    ((continuous_const.prodMk continuous_id).continuousWithinAt).eventually (op.eventually_mem ht)
  refine ⟨op,?_,?_⟩
  · intro p _ z hz
    obtain ⟨t,ht⟩ := lt_iSup_iff.mp hz
    obtain ⟨h,hz'⟩ := lt_iSup_iff.mp ht
    filter_upwards [slice p t h] with q hq
    exact lt_iSup_iff.mpr ⟨t,lt_iSup_iff.mpr ⟨hq,hz'⟩⟩
  · intro p _ z hz
    obtain ⟨t,ht⟩ := iInf_lt_iff.mp hz
    obtain ⟨h,hz'⟩ := iInf_lt_iff.mp ht
    filter_upwards [slice p t h] with q hq
    exact iInf_lt_iff.mpr ⟨t,iInf_lt_iff.mpr ⟨hq,hz'⟩⟩

end FourVolumes.EQ02.FixedFieldLimit
