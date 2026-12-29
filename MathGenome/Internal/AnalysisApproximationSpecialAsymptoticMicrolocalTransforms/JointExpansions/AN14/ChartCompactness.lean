import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.ChartCompactness
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FunProp
open Set Filter Topology
namespace JointExpansions.AN14.Painleve.ChartRow

private theorem late {r : ChartRow} {p : Parameters} {l b : ℝ}
    {a : ℂ} {γ : ℝ → ℂ} {G : ℝ → ℂ → ℂ} (hl : l < b)
    (hc : GermChain (fun y x => MeromorphicSolutionAt r.energy.equation p x y) (Ioo l b) γ G)
    (ht : Tendsto γ (𝓝[<] b) (𝓝 a)) (hn : ¬ (∀ᶠ t in 𝓝[<] b, γ t = a)) :
    ∃ᶠ t in 𝓝[<] b, ∃ y, r.AtOrdinary p γ G t y := by
  intro h
  obtain ⟨c, hcb, hs⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
    (inter_mem (Ioo_mem_nhdsLT hl) h)
  have localEq : ∀ t ∈ Ioo c b, ∀ᶠ v in 𝓝[Ioo c b] t, γ t = γ v := by
    intro t ht'
    have sub : Ioo c b ⊆ Ioo l b := fun v hv => (hs hv).1
    obtain ⟨⟨_, hm, he⟩, hg⟩ := hc.2 t (sub ht')
    have hr : ∀ᶠ z in 𝓝[≠] γ t, RegularAt r.energy.equation p z (G t) := by
      filter_upwards [hm.eventually_analyticAt,
        eventually_nhdsWithin_of_eventually_nhds
          (eventually_nhdsWithin_iff.mp he).eventually_nhds,
        self_mem_nhdsWithin] with z hz ho hz'
      exact ⟨hz, ho.mp ((isOpen_compl_singleton.eventually_mem hz').mono
        (fun _ hw h' => h' hw))⟩
    filter_upwards [self_mem_nhdsWithin, hg.filter_mono (nhdsWithin_mono t sub),
      ((hc.1 t (sub ht')).eventually (eventually_nhdsWithin_iff.mp hr)).filter_mono
        (nhdsWithin_mono t sub)] with v hv eq reg
    by_contra ne
    exact (hs hv).2 ⟨G t, reg (Ne.symm ne), eq⟩
  obtain ⟨t, htc, htb⟩ := exists_between (show c < b from hcb)
  have eq : ∀ᶠ v in 𝓝[<] b, γ v = γ t := by
    filter_upwards [Ioo_mem_nhdsLT hcb] with v hv
    exact isPreconnected_Ioo.induction₂ (fun x y => γ x = γ y) localEq
      (fun _ _ _ _ _ _ => Eq.trans) (fun _ _ _ _ => Eq.symm) hv ⟨htc, htb⟩
  have e := tendsto_nhds_unique ht ((tendsto_const_nhds (x := γ t)).congr' (eq.mono fun _ h => h.symm))
  exact hn (e.symm ▸ eq)

private theorem quadratic {M N C d : ℕ → ℂ} {m n c : ℂ}
    (hm : Tendsto M atTop (𝓝 m)) (hn : Tendsto N atTop (𝓝 n))
    (hc : Tendsto C atTop (𝓝 c)) (h : m ≠ 0)
    (he : ∀ᶠ i in atTop, M i * d i ^ 2 + N i * d i + C i = 0) :
    ∃ z : ℂ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (d ∘ φ) atTop (𝓝 z) := by
  by_cases hb : ∃ B : ℝ, ∃ᶠ i in atTop, ‖d i‖ ≤ B
  · obtain ⟨B, hb⟩ := hb
    obtain ⟨z, _, hφ⟩ := (isCompact_closedBall (0 : ℂ) B).tendsto_subseq' (x := d)
      (by simpa [Metric.mem_closedBall] using hb)
    exact ⟨z, hφ⟩
  have hd : Tendsto d atTop (Bornology.cobounded ℂ) := by
    apply tendsto_norm_atTop_iff_cobounded.mp
    exact tendsto_atTop.2 fun B =>
      (not_frequently.mp (fun hh => hb ⟨B, hh⟩)).mono fun _ h' => le_of_not_ge h'
  have hi := tendsto_inv₀_cobounded.comp hd
  have hl := (hm.add (hn.mul hi)).add (hc.mul (hi.pow 2))
  have hz : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 (m + n*0 + c*0^2)) := by
    apply hl.congr'
    filter_upwards [he, (tendsto_inv₀_cobounded'.comp hd).eventually self_mem_nhdsWithin]
      with i ei di
    have hdi : d i ≠ 0 := fun e => (show (d i)⁻¹ ≠ 0 from di) (by rw [e, inv_zero])
    change M i + N i * (d i)⁻¹ + C i * (d i)⁻¹ ^ 2 = 0
    field_simp
    linear_combination ei
  exact (h (by simpa using tendsto_nhds_unique hz tendsto_const_nhds)).elim

private theorem contF (r : ChartRow) (p : Parameters) (s a : ℂ)
    (ha : a ∈ base r.energy.equation) :
    ContinuousAt (fun w : ℂ × ℂ => r.F p s w.1 w.2) (a,0) := by
  cases r <;> simp only [energy, EnergyRow.equation, base, mem_ofPred_eq, F] at *
  all_goals try fun_prop (disch := assumption)
  all_goals by_cases hd : p.δ = 0 <;> try simp [hd]
  all_goals fun_prop (disch := simp [*])

private theorem simple {m n c x y z : ℂ} (hm : m ≠ 0) (hne : x ≠ y)
    (hx : m*x^2+n*x+c = 0) (hy : m*y^2+n*y+c = 0) (hz : m*z^2+n*z+c = 0) :
    (z = x ∨ z = y) ∧ m*(z+z)+n ≠ 0 := by
  have h : m*(x+y)+n = 0 := by
    apply (mul_eq_zero.mp (show (x-y)*(m*(x+y)+n) = 0 by linear_combination hx - hy)).resolve_left
    exact sub_ne_zero.mpr hne
  have e : z = x ∨ z = y := by
    have t : m*((z-x)*(z-y)) = 0 := by linear_combination hz - hx - (z-x)*h
    simpa [sub_eq_zero] using (mul_eq_zero.mp t).resolve_left hm
  refine ⟨e, fun he => ?_⟩
  apply mul_ne_zero hm (sub_ne_zero.mpr hne)
  rcases e with rfl | rfl
  · linear_combination he - h
  · linear_combination h - he

private theorem velocityLimit {r : ChartRow} {p : Parameters} {a z e : ℂ}
    {x u d E : ℕ → ℂ} (ha : a ∈ base r.energy.equation)
    (h : r.energyAt p a) (hx : Tendsto x atTop (𝓝 a)) (hu : Tendsto u atTop (𝓝 0))
    (hd : Tendsto d atTop (𝓝 z)) (he : Tendsto E atTop (𝓝 e))
    (hne : ∀ i, u i ≠ 0)
    (hid : ∀ i, r.scaledEnergy p (x i) (u i) (d i) = u i ^ r.k * E i) :
    ∃ (s v₀ : ℂ) (v : ℕ → ℂ), r.sign p s ∧ Tendsto v atTop (𝓝 v₀) ∧
      ∀ i, r.velocity p s (x i) (u i) (v i) = d i := by
  rcases Nat.eq_zero_or_pos r.k with hk | hk
  · refine ⟨0,z,d,?_,hd,?_⟩
    · cases r <;> simp [k, sign] at hk ⊢
    · intro i
      cases r <;> simp [velocity, k, F] at hk ⊢
  obtain ⟨M,N,C,hm,hn,hc,hm0,hpoly,hroots⟩ := h
  let w := fun i => (x i, u i)
  have hw : Tendsto w atTop (𝓝 (a,0)) := hx.prodMk_nhds hu
  have tm := hm.continuousAt.tendsto.comp hw
  have tn := hn.continuousAt.tendsto.comp hw
  have tc := hc.continuousAt.tendsto.comp hw
  have root : ∀ {D T : ℕ → ℂ} {b t : ℂ}, Tendsto D atTop (𝓝 b) →
      Tendsto T atTop (𝓝 t) →
      (∀ᶠ i in atTop, r.scaledEnergy p (x i) (u i) (D i) = u i ^ r.k * T i) →
      M (a,0)*b^2 + N (a,0)*b + C (a,0) = 0 := by
    intro D T b t hb ht heq
    have hzero := (hu.pow r.k).mul ht
    rw [zero_pow hk.ne', zero_mul] at hzero
    apply tendsto_nhds_unique (((tm.mul (hb.pow 2)).add (tn.mul hb)).add tc)
    apply hzero.congr'
    filter_upwards [heq, hw.eventually hpoly] with i hi hp
    exact hi.symm.trans (hp (hne i) (D i))
  obtain ⟨⟨s,hs,hs',hsep⟩,hh⟩ := hroots hk
  have rf : ∀ j, r.sign p j →
      M (a,0)*(r.F p j a 0)^2 + N (a,0)*r.F p j a 0 + C (a,0) = 0 := by
    intro j hj
    obtain ⟨H,hH,hj'⟩ := hh j hj
    refine root ((contF r p j a ha).tendsto.comp hw) (hH.continuousAt.tendsto.comp hw) ?_
    filter_upwards [hw.eventually hj'] with i hi using hi (hne i)
  obtain ⟨ez,hnz⟩ := simple hm0 hsep (rf s hs) (rf (-s) hs')
    (root hd he (Eventually.of_forall hid))
  obtain ⟨j,hj,ej⟩ : ∃ j, r.sign p j ∧ z = r.F p j a 0 :=
    ez.elim (fun e => ⟨s,hs,e⟩) (fun e => ⟨-s,hs',e⟩)
  obtain ⟨H,hH,hj'⟩ := hh j hj
  let f := (fun w : ℂ × ℂ => r.F p j w.1 w.2) ∘ w
  have tf := (contF r p j a ha).tendsto.comp hw
  change Tendsto f atTop (𝓝 (r.F p j a 0)) at tf
  rw [← ej] at tf
  have tq := (tm.mul (hd.add tf)).add tn
  refine ⟨j, (e-H (a,0))/(M (a,0)*(z+z)+N (a,0)), fun i => (d i-f i)/u i^r.k,
    hj, ?_, ?_⟩
  · apply ((he.sub (hH.continuousAt.tendsto.comp hw)).div tq hnz).congr'
    filter_upwards [hw.eventually hpoly, hw.eventually hj', tq.eventually (isOpen_compl_singleton.mem_nhds hnz)]
      with i hp hi hq
    change M (w i)*(d i+f i)+N (w i) ≠ 0 at hq
    change (E i-H (w i))/(M (w i)*(d i+f i)+N (w i)) = _
    apply (div_eq_div_iff hq (pow_ne_zero _ (hne i))).2
    have e1 : M (w i)*d i^2 + N (w i)*d i + C (w i) = u i^r.k * E i :=
      (hp (hne i) _).symm.trans (hid i)
    have e2 : M (w i)*f i^2 + N (w i)*f i + C (w i) = u i^r.k * H (w i) :=
      (hp (hne i) _).symm.trans (hi (hne i))
    linear_combination e2 - e1
  · intro i
    change f i + u i^r.k * ((d i-f i)/u i^r.k) = d i
    rw [mul_div_cancel₀ _ (pow_ne_zero _ (hne i)), add_sub_cancel]

private theorem extract {r : ChartRow} {p : Parameters} {a : ℂ}
    {x u d E : ℕ → ℂ} (ha : a ∈ base r.energy.equation)
    (h : r.energyAt p a) (hx : Tendsto x atTop (𝓝 a)) (hu : Tendsto u atTop (𝓝 0))
    (hb : ∃ B : ℝ, ∀ i, ‖E i‖ ≤ B) (hne : ∀ i, u i ≠ 0)
    (hid : ∀ i, r.scaledEnergy p (x i) (u i) (d i) = u i ^ r.k * E i) :
    ∃ (φ : ℕ → ℕ) (s v₀ : ℂ) (v : ℕ → ℂ), Tendsto φ atTop atTop ∧
      r.sign p s ∧ Tendsto v atTop (𝓝 v₀) ∧
      ∀ i, r.velocity p s (x (φ i)) (u (φ i)) (v i) = d (φ i) := by
  obtain ⟨B,hB⟩ := hb
  obtain ⟨e,_,ψ,hψ,he⟩ := (isCompact_closedBall (0 : ℂ) B).tendsto_subseq (x := E)
    (by simpa [Metric.mem_closedBall] using hB)
  have ht := hψ.tendsto_atTop
  obtain ⟨M,N,C,hm,hn,hc,hm0,hpoly,_⟩ := id h
  have hw := (hx.prodMk_nhds hu).comp ht
  obtain ⟨z,φ,hφ,hd⟩ := quadratic (d := d ∘ ψ)
    (hm.continuousAt.tendsto.comp hw) (hn.continuousAt.tendsto.comp hw)
    ((hc.continuousAt.tendsto.comp hw).sub (((hu.comp ht).pow r.k).mul he)) hm0 (by
      filter_upwards [hw.eventually hpoly] with i hi
      rw [← add_sub_assoc, sub_eq_zero]
      exact (hi (hne _) _).symm.trans (hid _))
  have ht' := ht.comp hφ.tendsto_atTop
  obtain ⟨s,v₀,v,hs,hv,hv'⟩ := velocityLimit ha h (hx.comp ht') (hu.comp ht') hd
    (he.comp hφ.tendsto_atTop) (fun _ => hne _) (fun _ => hid _)
  exact ⟨_,s,v₀,v,ht',hs,hv,hv'⟩

theorem compactness : Spec.compactness := by
  intro r p l b a γ G hl ha hc ht hn hap hb he hlift
  obtain ⟨B,hB⟩ := hb
  let P := fun q : ℝ × ℂ => ∃ y, q.1 ∈ Ioo l b ∧ r.AtOrdinary p γ G q.1 y ∧
    r.Lift (γ q.1) (y (γ q.1)) q.2 ∧
    ‖r.energy.E p (γ q.1) (y (γ q.1)) (deriv y (γ q.1))‖ ≤ B
  have freq : ∃ᶠ q in (𝓝[<] b) ×ˢ (𝓝 (0 : ℂ)), P q := by
    intro hno
    obtain ⟨T,hT,U,hU,hbad⟩ := mem_prod_iff.mp hno
    have hloc := hlift U hU
    rw [nhds_prod_eq] at hloc
    obtain ⟨X,hX,W,hW,hloc'⟩ := mem_prod_iff.mp hloc
    obtain ⟨t,⟨y,hy⟩,htT,htl,htX,htW,htB⟩ := ((late hl hc ht hn).and_eventually
      (inter_mem hT (inter_mem (Ioo_mem_nhdsLT hl)
        (inter_mem (ht hX) (inter_mem (hap W hW) hB))))).exists
    obtain ⟨w,hw,hw0,ey⟩ := htW y hy
    have hli := hloc' (show (γ t,w) ∈ X ×ˢ W from ⟨htX,hw⟩)
    simp only [mem_ofPred_eq] at hli
    cases ev : r.value <;> simp only [ev] at ey hli <;> rw [← ey] at hli
    all_goals obtain ⟨g,hg,hgu,hgi⟩ := hli hw0 hy.1.2.self_of_nhds.1
    all_goals obtain ⟨hr,hy'⟩ := hgi.self_of_nhds
    all_goals have reg := hr.2.1
    all_goals rw [hy'] at reg
    all_goals
      exact hbad (show (t,g (γ t,y (γ t))) ∈ T ×ˢ U from ⟨htT,hgu⟩)
        ⟨y,htl,hy,⟨hr,hy',g,hg,rfl,hgi⟩,htB y hy reg⟩
  obtain ⟨q,hq,hP⟩ := exists_seq_forall_of_frequently freq
  let t := Prod.fst ∘ q
  let u := Prod.snd ∘ q
  let x := γ ∘ t
  have htime : Tendsto t atTop (𝓝[<] b) := tendsto_fst.comp hq
  have hu : Tendsto u atTop (𝓝 0) := tendsto_snd.comp hq
  choose y hy using hP
  let d := fun i => (deriv (y i) (x i) - deriv (fun z => r.Y z (u i)) (x i)) /
    deriv (r.Y (x i)) (u i)
  let E := fun i => r.energy.E p (x i) (y i (x i)) (deriv (y i) (x i))
  have hz : ∀ i, r.Z (x i) (u i) (d i) = deriv (y i) (x i) := by
    intro i
    unfold Z d
    rw [mul_div_cancel₀ _ (show deriv (r.Y (x i)) (u i) ≠ 0 from (hy i).2.2.1.1.2.2), add_sub_cancel]
  obtain ⟨φ,s,v₀,v,hφ,hs,hv,hvel⟩ := extract (E := E) (d := d) ha he
    (ht.comp htime) hu ⟨B,fun i => (hy i).2.2.2⟩ (fun i => (hy i).2.2.1.1.1) (by
      intro i
      change u i ^ r.k * r.energy.E p (x i) (r.Y (x i) (u i)) (r.Z (x i) (u i) (d i)) = _
      rw [hz, show r.Y (x i) (u i) = y i (x i) from (hy i).2.2.1.2.1])
  refine ⟨s,v₀,t ∘ φ,u ∘ φ,v,y ∘ φ,hs,htime.comp hφ,hu.comp hφ,hv,fun i =>
    ⟨(hy (φ i)).1,(hy (φ i)).2.1,(hy (φ i)).2.2.1,?_⟩⟩
  change r.Z (x (φ i)) (u (φ i)) (r.velocity p s (x (φ i)) (u (φ i)) (v i)) = _
  rw [show r.velocity p s (x (φ i)) (u (φ i)) (v i) = d (φ i) from hvel i]
  exact hz _

end JointExpansions.AN14.Painleve.ChartRow
