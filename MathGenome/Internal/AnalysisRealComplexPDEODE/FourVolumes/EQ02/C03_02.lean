import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.C03_02
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.StateError
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.C03_01
import Mathlib.Analysis.Calculus.Deriv.Mul

noncomputable section
open Set Filter D13Unified
open scoped Topology
namespace FourVolumes.EQ02
open FirstVariation
universe u v
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Type v} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (F : ParameterODE E P) (D : (ℝ × E) × P → E →L[ℝ] E)
    (hc : ContinuousOn D F.domain)
    (hd : ∀ z ∈ F.domain, HasFDerivAt (fun y => F.eval z.1.1 y z.2) (D z) z.1.2)
    (hl : LocalStateLipschitz F.domain F.eval)

private abbrev Op (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] E

include hc hd hl in
set_option maxHeartbeats 1000000 in
private theorem identify {s a b : ℝ} {ξ : E} {p : P} (hs : ((s,ξ),p) ∈ F.domain)
    (hab : a < b) (hj : s ∈ Icc a b) (sub : Icc a b ⊆ lifespan F s ξ p)
    (A Y : C(Icc a b, Op E))
    (ha : ∀ t : Icc a b, A t = D ((t.val,F.solutionCurve s ξ p t),p))
    (hy : Solves (ContinuousLinearMap.compL ℝ E E E) A 0 ⟨s,hj⟩
      (ContinuousLinearMap.id ℝ E) Y) (t : Icc a b) :
    HasFDerivAt (timeMap F t s p) (Y t) ξ := by
  obtain ⟨K,r,L,_,_,hr,hL,bound,_,tube,near,_,err⟩ := stateError F D hc hd s ξ p hs a b hab hj sub
  obtain ⟨hi,y,ey,dy⟩ := hy
  let x := F.solutionCurve s ξ p
  let B := fun u => D ((u,x u),p)
  have cb : ContinuousOn B (Icc a b) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact A.continuous.congr ha
  let f := fun u z => B u z
  have sol := (C02_07.openDomain F hl).2.2.2.2
  have base := sol s ξ p hs
  let W := ∫ v in (0 : ℝ)..|t.val-s|, Real.exp (L*v)
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε he
  have hp : 0 < |W| + 1 := by positivity
  have tend : Tendsto (fun h : E => ((s,ξ+h),p)) (𝓝 0) (𝓝 ((s,ξ),p)) := by
    simpa [ContinuousAt] using (show Continuous (fun h : E => ((s,ξ+h),p)) by fun_prop).continuousAt
      (x := 0)
  filter_upwards [tend.eventually near, err _ (div_pos he hp)] with h hh rem
  have pert := sol s (ξ+h) p hh.1
  let z := F.solutionCurve s (ξ+h) p
  let Δ := fun u => z u - x u
  let w := fun u => y u h
  have cw : ContinuousOn w (Icc a b) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact (Y.continuous.clm_apply (continuous_const (y := h))).congr
      (fun i => congrArg (fun M : Op E => M h) (ey i).symm)
  have sw : ClassicalSolution univ f (Icc a b) w := by
    refine ⟨⟨ordConnected_Icc,a,left_mem_Icc.mpr hab.le,b,right_mem_Icc.mpr hab.le,hab.ne⟩,
      fun _ _ => trivial,cw,cb.clm_apply cw,?_⟩
    intro u hu
    let i : Icc a b := ⟨u,hu⟩
    have d := (dy i).clm_apply (hasDerivWithinAt_const i.val (Icc a b) h)
    rw [add_zero, map_zero, add_zero] at d
    change HasDerivWithinAt w (A i (Y i h)) (Icc a b) i.val at d
    rw [ha, ← ey] at d
    exact d
  have dΔ (u) (hu : u ∈ Icc a b) :
      HasDerivAt Δ (F.eval u (z u) p - F.eval u (x u) p) u :=
    ((pert.1.1.2.2.2.2 u (hh.2.1 hu)).hasDerivAt
      ((F.maximalInterval s (ξ+h) p).isOpen.mem_nhds (hh.2.1 hu))).sub
      ((base.1.1.2.2.2.2 u (sub hu)).hasDerivAt
        ((F.maximalInterval s ξ p).isOpen.mem_nhds (sub hu)))
  have cd : ContinuousOn (deriv Δ) (Icc a b) :=
    ((pert.1.1.2.2.2.1.mono hh.2.1).sub (base.1.1.2.2.2.1.mono sub)).congr
      (fun u hu => (dΔ u hu).deriv)
  have est := (residualEstimate (y := Δ) isCompact_Icc sw (fun _ _ => trivial) cd
    (fun u hu => (dΔ u hu).differentiableAt.hasDerivAt.hasDerivWithinAt)
    hL (mul_nonneg (div_pos he hp).le (norm_nonneg h)) (by
      intro u hu
      unfold f
      rw [← map_sub]
      exact ((B u).le_opNorm _).trans (mul_le_mul_of_nonneg_right
        (bound _ (tube u hu (Metric.mem_closedBall_self hr.le))) (norm_nonneg _)))
    rem s hj t t.property).1
  have init : w s = Δ s := by
    have ys : y s = ContinuousLinearMap.id ℝ E := (ey ⟨s,hj⟩).trans hi
    have zs : z s = ξ+h := pert.2.1.2
    have xs : x s = ξ := base.2.1.2
    simp [w,Δ,ys,zs,xs]
  rw [init,sub_self,norm_zero,mul_zero,zero_add,norm_sub_rev] at est
  change ‖solutionValue F t s (ξ+h) p - solutionValue F t s ξ p - Y t h‖ ≤ ε * ‖h‖
  rw [(Canonical.parameter_eval F s (ξ+h) p t ⟨hh.1,hh.2.1 t.property⟩).1,
    (Canonical.parameter_eval F s ξ p t ⟨hs,sub t.property⟩).1, ← ey]
  refine est.trans ?_
  calc
    _ ≤ ε / (|W|+1) * ‖h‖ * (|W|+1) := mul_le_mul_of_nonneg_left
      ((le_abs_self W).trans (le_add_of_nonneg_right zero_le_one)) (by positivity)
    _ = _ := by rw [mul_right_comm, div_mul_cancel₀ _ hp.ne']


private theorem family {Q : Type*} [MetricSpace Q] {a b : ℝ}
    (A : Q → C(Icc a b, Op E)) (s : Q → Icc a b)
    (ca : Continuous A) (cs : Continuous s) :
    ∃ Y : Q → C(Icc a b, Op E), Continuous Y ∧ ∀ q,
      Solves (ContinuousLinearMap.compL ℝ E E E) (A q) 0 (s q)
        (ContinuousLinearMap.id ℝ E) (Y q) := by
  have aux (q : Q) := C03_01.operators (U := E) (V := E) a b (A q) 0 (s q)
    (ContinuousLinearMap.id ℝ E)
  choose Y hy using fun q => (aux q).1.exists
  refine ⟨Y, continuous_iff_seqContinuous.mpr ?_, hy⟩
  intro u q hu
  exact (((aux q).2 _ (hy q)).2 (A ∘ u) (fun _ => 0) (Y ∘ u) (s ∘ u)
    (fun _ => ContinuousLinearMap.id ℝ E) (fun i => hy (u i))
    (ca.continuousAt.tendsto.comp hu) tendsto_const_nhds
    (cs.continuousAt.tendsto.comp hu) tendsto_const_nhds).1

private def variation (z : ℝ × ((ℝ × E) × P)) :=
  fderiv ℝ (timeMap F z.1 z.2.1.1 z.2.2) z.2.1.2

include hc hd hl in
set_option maxHeartbeats 1500000 in
private theorem atPoint {s t : ℝ} {ξ : E} {p : P} (hs : ((s,ξ),p) ∈ F.domain)
    (ht : t ∈ lifespan F s ξ p) :
    ContinuousAt (variation F) (t,((s,ξ),p)) ∧
    variation F (s,((s,ξ),p)) = ContinuousLinearMap.id ℝ E ∧
    HasFDerivAt (timeMap F t s p) (variation F (t,((s,ξ),p))) ξ ∧
    HasDerivAt (fun r => variation F (r,((s,ξ),p)))
      ((D ((t,F.solutionCurve s ξ p t),p)).comp (variation F (t,((s,ξ),p)))) t := by
  obtain ⟨_,hm,_,_,sol⟩ := C02_07.openDomain F hl
  have base := sol s ξ p hs
  have hsi := base.2.1.1
  have ho : IsOpen (lifespan F s ξ p) := (F.maximalInterval s ξ p).isOpen
  obtain ⟨l,_,⟨hlm,hmr⟩,low⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (ho.mem_nhds (show min s t ∈ lifespan F s ξ p by rcases min_choice s t with h|h <;> simp [h,hsi,ht]))
  obtain ⟨_,r,⟨hlM,hMr⟩,high⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (ho.mem_nhds (show max s t ∈ lifespan F s ξ p by rcases max_choice s t with h|h <;> simp [h,hsi,ht]))
  obtain ⟨a,la,am⟩ := exists_between hlm
  obtain ⟨b,Mb,br⟩ := exists_between hMr
  have sub : Icc a b ⊆ lifespan F s ξ p :=
    base.1.1.1.1.out (low ⟨la,am.trans hmr⟩) (high ⟨hlM.trans Mb,br⟩)
  have as' := am.trans_le (min_le_left _ _)
  have sb := (le_max_left _ _).trans_lt Mb
  have hab := as'.trans sb
  have sj : s ∈ Icc a b := ⟨as'.le,sb.le⟩
  have tj : Icc a b ∈ 𝓝 t :=
    Icc_mem_nhds (am.trans_le (min_le_right _ _)) ((le_max_right _ _).trans_lt Mb)
  let U := {q : (ℝ × E) × P | q ∈ F.domain ∧ q.1.1 ∈ Icc a b ∧
    Icc a b ⊆ lifespan F q.1.1 q.1.2 q.2}
  let q₀ : U := ⟨((s,ξ),p),hs,sj,sub⟩
  have near : U ∈ 𝓝 ((s,ξ),p) := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,h,_,_⟩ := stateError F D hc hd s ξ p hs a b hab sj sub
    have hn : ∀ᶠ q : (ℝ × E) × P in 𝓝 ((s,ξ),p), q.1.1 ∈ Icc a b :=
      (continuous_fst.fst.tendsto _).eventually (Icc_mem_nhds as' sb)
    filter_upwards [h,hn] with q hq hq'
    exact ⟨hq.1,hq',hq.2.1⟩
  let σ : U → Icc a b := fun q => ⟨q.val.1.1,q.property.2.1⟩
  let g : U × Icc a b → solutionDomain F := fun z =>
    ⟨(z.2.val,z.1.val),z.1.property.1,z.1.property.2.2 z.2.property⟩
  have cg : Continuous g := by unfold g; fun_prop
  let G := fun z : U × Icc a b => ((z.2.val,solutionMap F (g z)),z.1.val.2)
  have cG : Continuous G :=
    ((continuous_snd.subtype_val).prodMk (hm.comp cg)).prodMk continuous_fst.subtype_val.snd
  have mem (z : U × Icc a b) : G z ∈ F.domain := by
    unfold G
    rw [(Canonical.parameter_eval F _ _ _ _ (g z).property).2.1]
    exact (sol _ _ _ z.1.property.1).1.1.2.1 _ (z.1.property.2.2 z.2.property)
  have cD : Continuous (fun z => D (G z)) :=
    continuous_iff_continuousAt.mpr fun z =>
      (hc.continuousAt (F.isOpen_domain.mem_nhds (mem z))).comp cG.continuousAt
  let A : U → C(Icc a b, Op E) := fun q =>
    ⟨fun i => D (G (q,i)), cD.comp (continuous_const.prodMk continuous_id)⟩
  have ca : Continuous A := ContinuousMap.continuous_of_continuous_uncurry A cD
  obtain ⟨Y,cy,hy⟩ := family A σ ca (by unfold σ; fun_prop)
  have diff (q : U) (i : Icc a b) :
      HasFDerivAt (timeMap F i q.val.1.1 q.val.2) (Y q i) q.val.1.2 := by
    refine identify F D hc hd hl q.property.1 hab q.property.2.1 q.property.2.2
      (A q) (Y q) ?_ (hy q) i
    intro j
    change D ((j.val,solutionMap F (g (q,j))),q.val.2) = _
    rw [(Canonical.parameter_eval F _ _ _ _ (g (q,j)).property).2.1]
  have eq (q : U) (i : Icc a b) : variation F (i.val,q.val) = Y q i := (diff q i).fderiv
  let i : Icc a b := ⟨t,mem_of_mem_nhds tj⟩
  refine ⟨?_, (eq q₀ (σ q₀)).trans (hy q₀).1, ?_, ?_⟩
  · have con : ContinuousOn (variation F) (Icc a b ×ˢ U) := by
      apply continuousOn_iff_continuous_domRestrict.mpr
      let j : ↥(Icc a b ×ˢ U) → Icc a b := fun z => ⟨z.val.1,z.property.1⟩
      let k : ↥(Icc a b ×ˢ U) → U := fun z => ⟨z.val.2,z.property.2⟩
      have cj : Continuous j := by unfold j; fun_prop
      have ck : Continuous k := by unfold k; fun_prop
      exact ((cy.comp ck).eval cj).congr (fun z => (eq (k z) (j z)).symm)
    exact con.continuousAt (prod_mem_nhds tj near)
  · exact (diff q₀ i).differentiableAt.hasFDerivAt
  · obtain ⟨_,y,ey,dy⟩ := hy q₀
    have d := (dy i).hasDerivAt tj
    rw [add_zero] at d
    have ai : A q₀ i = D ((t,F.solutionCurve s ξ p t),p) := by
      change D ((t,solutionMap F (g (q₀,i))),p) = _
      rw [(Canonical.parameter_eval F s ξ p t (g (q₀,i)).property).2.1]
    change HasDerivAt y ((A q₀ i).comp (Y q₀ i)) t at d
    rw [ai, ← eq] at d
    apply d.congr_of_eventuallyEq
    filter_upwards [tj] with u hu
    exact (eq q₀ ⟨u,hu⟩).trans (ey _).symm

theorem stateVariation : Specs.FourVolumes.EQ02.stateVariationType.{u,v} := by
  intro E _ _ _ P _ _ _ F D hc hd Y
  have cf : ContinuousOn (fun z : (ℝ × E) × P => F.eval z.1.1 z.1.2 z.2) F.domain := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact F.continuous_field.congr fun z => (Canonical.parameter_eval_mem F _ _ _ z.property).symm
  have hl := C01_05.derivativeBound _ _ F.isOpen_domain cf D hc hd
  constructor
  · rintro ⟨t,⟨⟨s,ξ⟩,p⟩⟩ ⟨hs,ht⟩
    exact (atPoint F D hc hd hl (s := s) (ξ := ξ) (p := p) (t := t) hs ht).1.continuousWithinAt
  intro s ξ p hs
  have sj := ((C02_07.openDomain F hl).2.2.2.2 s ξ p hs).2.1.1
  exact ⟨(atPoint F D hc hd hl hs sj).2.1,fun t ht => (atPoint F D hc hd hl hs ht).2.2⟩

end FourVolumes.EQ02
