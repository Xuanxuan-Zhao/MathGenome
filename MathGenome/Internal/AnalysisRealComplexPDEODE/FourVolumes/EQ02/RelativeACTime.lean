import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.RelativeACTime
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.D02_04
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.D02_05
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.D02_01
open Set MeasureTheory Filter Metric
open scoped Topology
namespace FourVolumes.EQ02.RelativeACTime
universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {T W : Set ℝ} {s : ℝ}

private lemma inside {P : ℝ → Prop} (hT : MeasurableSet T)
    (h : ∀ᵐ t ∂volume.restrict (T ∩ W), P t) :
    ∀ᵐ t ∂volume.restrict W, t ∈ T → P t := by
  rwa [← ae_restrict_iff' hT, Measure.restrict_restrict hT]

private lemma weight {m : ℝ → ℝ} (hT : MeasurableSet T)
    (i : IntegrableOn m (T ∩ W)) (n : ∀ᵐ t ∂volume.restrict (T ∩ W), 0 ≤ m t) :
    IntegrableOn (T.indicator m) W ∧ (∀ᵐ t ∂volume.restrict W, 0 ≤ T.indicator m t) := by
  constructor
  · unfold IntegrableOn
    rw [integrable_indicator_iff hT, IntegrableOn, Measure.restrict_restrict hT]
    exact i
  filter_upwards [inside hT n] with t ht
  by_cases h : t ∈ T
  · simpa [h] using ht h
  · simp [h]

theorem envelope : Spec.envelope.{u} := by
  intro E _ _ _ T W B f m hT hm hc hi hn hb
  obtain ⟨i,n⟩ := weight hT hi hn
  have b : AEForAllStates W B (fun t x => ‖T.indicator f t x‖ ≤ T.indicator m t) := by
    filter_upwards [inside hT (D02_01.commonBound hc hb)] with t ht
    by_cases h : t ∈ T
    · simpa [h] using ht h
    · simp [h]
  refine ⟨⟨?_,?_,_,i,n,b⟩,i,n,b⟩
  · intro x hx
    let := borel E
    have e : (fun t => T.indicator f t x) = T.indicator (fun t => f t x) := by
      funext t
      by_cases h : t ∈ T <;> simp [h]
    rw [e, TimeAEMeasurable, aemeasurable_indicator_iff hT, Measure.restrict_restrict hT]
    exact hm x hx
  filter_upwards [inside hT hc] with t ht
  by_cases h : t ∈ T
  · simpa [h] using ht h
  · rw [indicator_of_notMem h]
    exact continuousOn_const

theorem rate : Spec.rate.{u} := by
  intro E _ _ _ T W B f l hT hc hi hn hb
  obtain ⟨i,n⟩ := weight hT hi hn
  refine ⟨i,n,?_⟩
  filter_upwards [inside hT (D02_01.commonLipschitz hc hb)] with t ht
  by_cases h : t ∈ T
  · simpa [h] using ht h
  · simp [h]


private lemma neighborhood (hT : SolutionInterval T) (hs : s ∈ T)
    (hW : W ∈ 𝓝 s) (o : OrdConnected W) : SolutionInterval (T ∩ W) := by
  obtain ⟨p,q,⟨hl,hr⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hW
  obtain ⟨x,hx,ne⟩ := hT.2.exists_ne s
  refine ⟨hT.1.inter o,s,⟨hs,mem_of_mem_nhds hW⟩,?_⟩
  rcases ne.lt_or_gt with h|h
  · obtain ⟨y,hy,ys⟩ := exists_between (max_lt h hl)
    exact ⟨y,⟨hT.1.out hx hs ⟨(le_max_left _ _).trans hy.le,ys.le⟩,
      sub ⟨(le_max_right _ _).trans_lt hy,ys.trans hr⟩⟩,ys.ne'⟩
  · obtain ⟨y,sy,hy⟩ := exists_between (lt_min h hr)
    exact ⟨y,⟨hT.1.out hs hx ⟨sy.le,hy.le.trans (min_le_left _ _)⟩,
      sub ⟨hl.trans sy,hy.trans_le (min_le_right _ _)⟩⟩,sy.ne⟩

variable {B C : Set E} {f : ℝ → E → E} {R : Prop}
omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma shrink (h : CaratheodoryOn W B f)
    (l : R → IntegrableStateLipschitzOn W B f) (t : T ⊆ W) (c : C ⊆ B) :
    CaratheodoryOn T C f ∧ (R → IntegrableStateLipschitzOn T C f) := by
  obtain ⟨hm,hc,m,i,n,b⟩ := h
  refine ⟨⟨fun x hx => AEMeasurable.mono_measure (hm x (c hx)) (Measure.restrict_mono_set _ t),
    ?_,m,i.mono_set t,ae_restrict_of_ae_restrict_of_subset t n,?_⟩,?_⟩
  · filter_upwards [ae_restrict_of_ae_restrict_of_subset t hc] with z hz using hz.mono c
  · filter_upwards [ae_restrict_of_ae_restrict_of_subset t b] with z hz x hx using hz x (c hx)
  intro r
  obtain ⟨k,ik,nk,bk⟩ := l r
  refine ⟨k,ik.mono_set t,ae_restrict_of_ae_restrict_of_subset t nk,?_⟩
  filter_upwards [ae_restrict_of_ae_restrict_of_subset t bk] with z hz p hp
  exact hz p ⟨c hp.1,c hp.2⟩

private lemma localize {V : Set (ℝ × E)} (op : IsOpen V) (sub : V ⊆ W ×ˢ B)
    (h : CaratheodoryOn W B f) (l : R → IntegrableStateLipschitzOn W B f) :
    LocalCaratheodory V f ∧ (R → LocalCaratheodoryLipschitz V f) := by
  have aux : LocallyOnCylinders univ V (fun I D =>
      CaratheodoryOn I D f ∧ (R → IntegrableStateLipschitzOn I D f)) := by
    intro z hz
    obtain ⟨r,hr,inc⟩ := nhds_basis_closedBall.mem_iff.mp (op.mem_nhds hz)
    have box : Icc (z.1-r) (z.1+r) ×ˢ closedBall z.2 r ⊆ V := by
      rw [← Real.closedBall_eq_Icc]
      intro p hp
      apply inc
      rw [mem_closedBall,Prod.dist_eq]
      exact max_le hp.1 hp.2
    have hn := Icc_mem_nhds (sub_lt_self z.1 hr) (lt_add_of_pos_right z.1 hr)
    refine ⟨_,_,r,hr,subset_univ _,by rwa [nhdsWithin_univ],box,shrink h l ?_ ?_⟩
    · exact fun t ht => (sub (box (a := (t,z.2)) ⟨ht,mem_closedBall_self hr.le⟩)).1
    · exact fun x hx => (sub (box (a := (z.1,x)) ⟨mem_of_mem_nhds hn,hx⟩)).2
  refine ⟨⟨op,?_⟩,fun r => ⟨op,?_⟩⟩
  · intro z hz
    obtain ⟨a,b,d,hd,p,q,k,g,-⟩ := aux z hz
    exact ⟨a,b,d,hd,p,q,k,g⟩
  intro z hz
  obtain ⟨a,b,d,hd,p,q,k,g,j⟩ := aux z hz
  exact ⟨a,b,d,hd,p,q,k,g,j r⟩

theorem cylinder : Spec.cylinder.{u} := by
  intro E _ _ _ T U f s ξ R h l z
  have hs : s ∈ T := (h.2.1.1 z).1
  have aux : LocallyOnCylinders T U (fun J B =>
      CaratheodoryOn J B f ∧ (R → IntegrableStateLipschitzOn J B f)) := by
    intro p hp
    by_cases r : R
    · obtain ⟨a,b,d,hd,i,n,j,c,k⟩ := (l r).2.2 p hp
      exact ⟨a,b,d,hd,i,n,j,c,fun _ => k⟩
    obtain ⟨a,b,d,hd,i,n,j,c⟩ := h.2.2 p hp
    exact ⟨a,b,d,hd,i,n,j,c,fun r' => (r r').elim⟩
  obtain ⟨p,q,b,hb,inc,hn,hU,hc,hl⟩ := aux (s,ξ) z
  obtain ⟨d,hd,sub⟩ := Metric.mem_nhdsWithin_iff.mp hn
  obtain ⟨a,ha,ad⟩ := exists_between hd
  let W := Icc (s-a) (s+a)
  have nw : W ∈ 𝓝 s := Icc_mem_nhds (sub_lt_self _ ha) (lt_add_of_pos_right _ ha)
  have sj : T ∩ W ⊆ Icc p q := by
    rintro t ⟨ht,ht'⟩
    apply sub
    exact ⟨closedBall_subset_ball ad (by rw [Real.closedBall_eq_Icc]; exact ht'),ht⟩
  have cl : IsClosed (T ∩ W) := by
    rw [show T ∩ W = Icc p q ∩ W from
      Subset.antisymm (subset_inter sj inter_subset_right) (fun _ ht => ⟨inc ht.1,ht.2⟩)]
    exact isClosed_Icc.inter isClosed_Icc
  obtain ⟨c,k⟩ := shrink hc hl sj (Subset.refl _)
  have me := h.1.1.measurableSet
  have cw : CaratheodoryOn W (closedBall ξ b) (T.indicator f) := by
    obtain ⟨hm,ct,m,i,n,g⟩ := c
    exact (envelope me hm ct i n (fun x hx => g.mono fun _ ht => ht x hx)).1
  have kw : R → IntegrableStateLipschitzOn W (closedBall ξ b) (T.indicator f) := by
    intro r
    obtain ⟨m,i,n,g⟩ := k r
    exact ⟨T.indicator m,rate me c.2.1 i n
      (fun x hx y hy => g.mono fun _ ht => ht (x,y) ⟨hx,hy⟩)⟩
  obtain ⟨cv,kv⟩ := localize (isOpen_Ioo.prod isOpen_ball)
    (prod_mono Ioo_subset_Icc_self ball_subset_closedBall) cw kw
  exact ⟨a,b,ha,hb,cl,neighborhood h.1 hs nw ordConnected_Icc,
    inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds nw),
    (prod_mono sj (Subset.refl _)).trans hU,c,cw,cv,fun r => ⟨k r,kw r,kv r⟩⟩

theorem restrictSolution : Spec.restrictSolution.{u} := by
  intro E _ _ _ T K U V f s ξ x hT hs hn sub hx
  have hi : ACSolution U f (T ∩ K) x := by
    refine ⟨neighborhood hT hs hn hx.1.1.1,fun t ht =>
      sub ⟨⟨ht.1,mem_univ _⟩,hx.1.2.1 t ht.2⟩,
      fun a b h => hx.1.2.2.1 a b (h.trans inter_subset_right),?_⟩
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
      (inter_subset_right (s := T)) hx.1.2.2.2, ae_restrict_mem
        (hT.1.inter hx.1.1.1).measurableSet] with t hd ht
    rwa [indicator_of_mem ht.1] at hd
  have hsk : s ∈ T ∩ K := ⟨hs,hx.2.1⟩
  exact ⟨inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds hn),⟨hi,hsk,hx.2.2⟩,
    ACPrimitive.rebase hi s hsk,hx.2.2⟩

theorem existence : Spec.existence.{u} := by
  intro E _ _ _ T U f s ξ h hz
  obtain ⟨a,b,ha,hb,_,_,_,sub,_,_,cv,_⟩ := cylinder False h (fun r => r.elim) hz
  obtain ⟨p,q,hp,hq,x,hx⟩ := D02_04.localExistence cv s ξ
    ⟨⟨sub_lt_self _ ha,lt_add_of_pos_right _ ha⟩,mem_ball_self hb⟩
  obtain ⟨hn,sol,prim⟩ := restrictSolution h.1 (show s ∈ T from (h.2.1.1 hz).1)
    (Icc_mem_nhds hp hq) (U := U) (fun z hz =>
      sub ⟨⟨hz.1.1,Ioo_subset_Icc_self hz.2.1⟩,ball_subset_closedBall hz.2.2⟩) hx
  exact ⟨_,hn,inter_subset_left,x,sol,prim⟩

private lemma liftSolution {U V : Set (ℝ × E)} {K : Set ℝ} {x : ℝ → E}
    (hx : ACSolution U f K x) (inc : K ⊆ T) (g : GraphIn V K x) :
    ACSolution V (T.indicator f) K x := by
  refine ⟨hx.1,g,hx.2.2.1,?_⟩
  filter_upwards [hx.2.2.2,ae_restrict_mem hx.1.1.measurableSet] with t ht hk
  rwa [indicator_of_mem (inc hk)]

private lemma otherSide {K : Set ℝ} (endpt : IsLeast T s ∨ IsGreatest T s)
    (hn : W ∈ 𝓝 s) (sub : K ⊆ T) (h : SolutionInterval K) (hs : s ∈ K) :
    ∃ H : Set ℝ, SolutionInterval H ∧ H ⊆ W ∧ H ∩ T = {s} ∧ K ∪ H ∈ 𝓝 s := by
  obtain ⟨a,b,_,n,i⟩ := exists_Icc_mem_subset_of_mem_nhds hn
  obtain ⟨ha,hb⟩ := Icc_mem_nhds_iff.mp n
  obtain ⟨x,hx,ne⟩ := h.2.exists_ne s
  rcases endpt with e|e
  · have lt := lt_of_le_of_ne (e.2 (sub hx)) ne.symm
    refine ⟨Icc a s,⟨ordConnected_Icc,a,left_mem_Icc.mpr ha.le,s,
      right_mem_Icc.mpr ha.le,ha.ne⟩,(Icc_subset_Icc le_rfl hb.le).trans i,
      Subset.antisymm (fun t ht => le_antisymm ht.1.2 (e.2 ht.2))
        (singleton_subset_iff.mpr ⟨right_mem_Icc.mpr ha.le,e.1⟩),?_⟩
    apply mem_of_superset (Icc_mem_nhds ha lt)
    intro t ht
    rcases le_total t s with l|l
    · exact Or.inr ⟨ht.1,l⟩
    exact Or.inl (h.1.out hs hx ⟨l,ht.2⟩)
  have lt := lt_of_le_of_ne (e.2 (sub hx)) ne
  refine ⟨Icc s b,⟨ordConnected_Icc,s,left_mem_Icc.mpr hb.le,b,
    right_mem_Icc.mpr hb.le,hb.ne⟩,(Icc_subset_Icc ha.le le_rfl).trans i,
    Subset.antisymm (fun t ht => le_antisymm (e.2 ht.2) ht.1.1)
      (singleton_subset_iff.mpr ⟨left_mem_Icc.mpr hb.le,e.1⟩),?_⟩
  apply mem_of_superset (Icc_mem_nhds lt hb)
  intro t ht
  rcases le_total t s with l|l
  · exact Or.inl (h.1.out hx hs ⟨ht.1,l⟩)
  exact Or.inr ⟨l,ht.2⟩

theorem extendSolution : Spec.extendSolution.{u} := by
  intro E _ _ _ T K U f s ξ x W B e hn sub g hx
  obtain ⟨H,hH,w,meet,n⟩ := otherSide e hn sub hx.1.1 hx.2.1
  have sh : s ∈ H ∩ T := meet.symm ▸ mem_singleton s
  have v : ξ ∈ B := hx.2.2 ▸ (show x s ∈ B from (g s hx.2.1).2)
  have c : ACSolution (W ×ˢ B) (T.indicator f) H (fun _ => ξ) := by
    refine ⟨hH,fun t ht => ⟨w ht,v⟩,fun _ _ _ =>
      contDiffOn_const.absolutelyContinuousOnInterval,?_⟩
    filter_upwards [ae_restrict_mem hH.1.measurableSet,
      (volume.restrict H).ae_ne s] with t ht ne
    have out : t ∉ T := fun h => ne (show t ∈ ({s} : Set ℝ) from meet ▸
      (show t ∈ H ∩ T from ⟨ht,h⟩))
    rw [indicator_of_notMem out]
    exact hasDerivAt_const t ξ
  have m : K ∩ H = {s} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨hx.2.1,sh.1⟩)
    intro t ht
    rw [← meet]
    exact ⟨ht.2,sub ht.1⟩
  obtain ⟨z,hz,hc,sol,p⟩ := ACPrimitive.join (liftSolution hx.1 sub g) c m hx.2.2
  exact ⟨H,meet,n,z,hz,hc,⟨sol,Or.inl hx.2.1,(hz hx.2.1).trans hx.2.2⟩,p⟩

theorem residual : Spec.residual.{u} := by
  intro E _ _ _ U I J B f s t x y l h i n b hx si sj mx my ay
  exact D02_05.cylinder h i n (D02_01.commonLipschitz h.2.1 b) sj mx my
    (hx.2.2.1 s t si) ay (ae_restrict_of_ae_restrict_of_subset si hx.2.2.2)

/-- All open patches use the very same time indicator, so their union
supplies a single domain for the open-domain uniqueness theorem. -/
theorem uniqueness : Spec.uniqueness.{u} := by
  intro E _ _ _ T U f I J x y s h hx hy hs eq
  let V := {z : ℝ × E | ∃ D, LocalCaratheodoryLipschitz D (T.indicator f) ∧ z ∈ D}
  have cv : LocalCaratheodoryLipschitz V (T.indicator f) := by
    constructor
    · apply isOpen_iff_mem_nhds.mpr
      rintro z ⟨D,hD,hz⟩
      exact mem_of_superset (hD.1.mem_nhds hz) (fun _ ht => ⟨D,hD,ht⟩)
    rintro z ⟨D,hD,hz⟩
    obtain ⟨a,b,r,hr,t,n,box,c⟩ := hD.2 z hz
    exact ⟨a,b,r,hr,t,n,fun _ ht => ⟨D,hD,box ht⟩,c⟩
  have basic : RelativeCaratheodory T U f := by
    refine ⟨h.1,h.2.1,?_⟩
    intro z hz
    obtain ⟨a,b,r,hr,t,n,box,c,-⟩ := h.2.2 z hz
    exact ⟨a,b,r,hr,t,n,box,c⟩
  have inc : U ⊆ V := by
    rintro ⟨t,u⟩ ht
    obtain ⟨a,b,ha,hb,_,_,_,_,_,_,_,k⟩ := cylinder True basic (fun _ => h) ht
    exact ⟨_,(k trivial).2.2,⟨sub_lt_self _ ha,lt_add_of_pos_right _ ha⟩,mem_ball_self hb⟩
  have lift {K : Set ℝ} {w : ℝ → E} (g : ACSolution U f K w) :
      ACSolution V (T.indicator f) K w :=
    liftSolution g (fun t ht => (h.2.1.1 (g.2.1 t ht)).1) (fun t ht => inc (g.2.1 t ht))
  exact D02_05.uniqueness cv (lift hx) (lift hy) hs eq

end FourVolumes.EQ02.RelativeACTime
