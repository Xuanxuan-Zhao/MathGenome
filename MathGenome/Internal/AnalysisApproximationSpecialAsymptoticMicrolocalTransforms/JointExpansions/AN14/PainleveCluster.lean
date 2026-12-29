import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.PainleveCluster
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.D02_ENERGY
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.D02_COMPACT_DATA
import Batteries.Tactic.OpenPrivate

open Filter Topology Set Metric
open D13Unified.Ch06.HolomorphicDependence D13Unified.Ch06.HolomorphicLimits
noncomputable section
namespace JointExpansions.AN14.Painleve.EnergyRow
open private baseOpen regOpen localize from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.D02_ENERGY
set_option maxHeartbeats 1500000
variable {e : EnergyRow} {p : Parameters} {a c : ℂ} {l b : ℝ} {γ : ℝ → ℂ}
    {Y : ℝ → ℂ → ℂ}
open private removable from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.D02_ENERGY
open private moveCenter from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.GermChains

private def hit (y : ℝ → Option ℂ) (b : ℝ) (c : ℂ) :=
  ∀ δ : ℝ, 0 < δ → ∃ᶠ t in 𝓝[<] b, ∃ w, y t = some w ∧ ‖w-c‖ < δ

private lemma avoidCompact {K : Set ℂ} (hk : IsCompact K) {y : ℝ → Option ℂ}
    (h : ∀ c ∈ K, ¬ hit y b c) :
    ∀ᶠ t in 𝓝[<] b, ∀ w, y t = some w → w ∉ K := by
  by_contra hn
  push Not at hn
  let F := 𝓝[<] b ⊓ 𝓟 {t | ∃ w, y t = some w ∧ w ∈ K}
  have : F.NeBot := frequently_iff_neBot.mp hn
  have good : ∀ᶠ t in F, ∃ w, y t = some w ∧ w ∈ K :=
    eventually_inf_principal.mpr (Eventually.of_forall fun _ h => h)
  obtain ⟨c,hc,hcl⟩ := hk.exists_mapClusterPt (f := F) (u := fun t => (y t).getD 0)
    (by apply tendsto_principal.mpr
        filter_upwards [good] with t ht
        obtain ⟨w,hw,hk⟩ := ht
        simpa [hw] using hk)
  apply h c hc
  intro δ pos
  refine Frequently.filter_mono ?_ (show F ≤ 𝓝[<] b from inf_le_left)
  apply ((mapClusterPt_iff_frequently.mp hcl _ (ball_mem_nhds c pos)).and_eventually good).mono
  rintro t ⟨ht,w,hw,_⟩
  exact ⟨w,hw,by simpa [hw,mem_ball,dist_eq_norm] using ht⟩

private lemma exceptionalLimit {q : Equation} (ha : a ∈ base q) (lb : l < b)
    (ch : MerChain (Ico l b) γ Y)
    (h : ¬ ∃ c, ordinary q a c ∧ hit (fun t => sphericalValue (Y t) (γ t)) b c) :
    ∃ v ∈ exceptional q a, approaches v (fun t => sphericalValue (Y t) (γ t)) b := by
  let y := fun t => sphericalValue (Y t) (γ t)
  by_cases ex : ∃ c, hit y b c
  case neg =>
    refine ⟨none,by cases q <;> simp [exceptional],?_⟩
    intro R
    filter_upwards [avoidCompact (isCompact_closedBall (0 : ℂ) R)
      (y := y) (b := b) (fun c _ hc => ex ⟨c,hc⟩)] with t ht w hw
    simpa [mem_closedBall] using ht w hw
  obtain ⟨c,hc⟩ := ex
  refine ⟨some c,by by_contra hn; exact h ⟨c,⟨ha,hn⟩,hc⟩,?_⟩
  intro ε pos
  let S := {w : ℂ | some w ∈ exceptional q a} \ {c}
  have fin : S.Finite := by
    apply Set.Finite.sdiff
    exact (show (exceptional q a).Finite by cases q <;> simp [exceptional]).preimage
      (Set.injOn_of_injective (Option.some_injective ℂ))
  obtain ⟨δ,hd,hs⟩ := Metric.mem_nhds_iff.mp (inter_mem
    (fin.isClosed.isOpen_compl.mem_nhds (show c ∉ S from fun e => e.2 rfl))
    (ball_mem_nhds c pos))
  let R := δ/2
  have hr : 0 < R := half_pos hd
  have av : ∀ᶠ t in 𝓝[<] b, ∀ w, y t = some w → w ∉ sphere c R := by
    apply avoidCompact (isCompact_sphere c R)
    intro w hw hw'
    have d := mem_sphere.mp hw
    have ws := (hs (mem_ball.mpr (d.trans_lt (half_lt_self hd)))).1
    exact h ⟨w,⟨ha,fun ew => ws ⟨ew,dist_pos.mp (d.symm ▸ hr : 0 < dist w c)⟩⟩,hw'⟩
  obtain ⟨d,db,sub⟩ := mem_nhdsLT_iff_exists_Ico_subset.mp
    (inter_mem (Ico_mem_nhdsLT lb) av)
  let P := fun t => ∃ w, y t = some w ∧ dist w c < R
  have localP (t) (ht : t ∈ Ico d b) :
      ∀ᶠ z in 𝓝[≠] (γ t), P t ↔ dist (Y t z) c < R := by
    have m := (ch.2 t (sub ht).1).1
    cases eq : y t with
    | none =>
      have lim := tendsto_norm_cobounded_atTop.comp ((tendsto_sub_const_cobounded c).comp
        ((sphericalPole m).mp eq))
      filter_upwards [lim.eventually (eventually_gt_atTop R)] with z hz
      change R < ‖Y t z - c‖ at hz
      simp [P,eq,dist_eq_norm,hz.not_gt]
    | some w =>
      have ne : dist w c ≠ R := (sub ht).2 w eq
      have lim := ((sphericalFinite m).mp eq).dist (tendsto_const_nhds (x := c))
      rcases ne.lt_or_gt with lt|gt
      · filter_upwards [lim.eventually (gt_mem_nhds lt)] with z hz
        exact iff_of_true ⟨w,eq,lt⟩ hz
      · filter_upwards [lim.eventually (lt_mem_nhds gt)] with z hz
        exact iff_of_false (by simp [P,eq,gt.not_gt]) (not_lt.mpr (le_of_lt hz))
  obtain ⟨u,⟨w,ew,hw⟩,hu⟩ := ((hc R hr).and_eventually
    (eventually_mem_set.mpr (Ico_mem_nhdsLT db))).exists
  filter_upwards [Ico_mem_nhdsLT db] with t ht
  have pe : P u ↔ P t := by
    refine isPreconnected_Ico.induction₂ (fun i j => P i ↔ P j) ?_
      (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) hu ht
    intro i hi
    have ci := restrictChain ch (show Ico d b ⊆ Ico l b from fun _ h => (sub h).1)
    filter_upwards [(ci.1 i hi).eventually (moveCenter (localP i hi)),
      (ci.2 i hi).2,self_mem_nhdsWithin] with j hj ej ij
    obtain ⟨z,hi',hj',ez⟩ := (hj.and ((localP j ij).and ej)).exists
    exact hi'.trans (by rw [ez]; exact hj'.symm)
  obtain ⟨v,ev,hv⟩ := pe.mp ⟨w,ew,by rwa [dist_eq_norm]⟩
  exact ⟨v,ev,by rw [← dist_eq_norm]; exact (hs (mem_ball.mpr
    (hv.trans (half_lt_self hd)))).2⟩

open private regularCoeffs from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.EnergyTransport

private def region (e : EnergyRow) : Set (FieldPoint 2 0) :=
  {q | e.regular (q 0) (q 1)}

private def ode (e : EnergyRow) (p : Parameters) (q : FieldPoint 2 0) : State 2 :=
  ![q 2, rhs e.equation p (q 0) (q 1) (q 2)]

private lemma regionOpen : IsOpen (region e) := by
  apply isOpen_iff_mem_nhds.mpr
  intro q h
  exact ((continuous_apply 0).prodMk (continuous_apply 1) :
    Continuous (fun z : FieldPoint 2 0 => (z 0,z 1))).continuousAt.eventually (regOpen h)

@[local fun_prop] private lemma projection (i : Fin 3) (z : FieldPoint 2 0) :
    AnalyticAt ℂ (fun q : FieldPoint 2 0 => q i) z :=
  (ContinuousLinearMap.proj (R := ℂ) i : FieldPoint 2 0 →L[ℂ] ℂ).analyticAt z

private lemma odeHol : CoordinateHolomorphicOn (region e) (ode e p) := by
  apply coordinateHolomorphicOn_of_analyticOnNhd regionOpen
  intro z hz
  have ev (i : Fin 3) : AnalyticAt ℂ (fun q : FieldPoint 2 0 => q i) z :=
    (ContinuousLinearMap.proj (R := ℂ) i : FieldPoint 2 0 →L[ℂ] ℂ).analyticAt z
  apply AnalyticAt.pi
  intro i
  fin_cases i
  · exact ev 2
  change AnalyticAt ℂ (fun q : FieldPoint 2 0 => rhs e.equation p (q 0) (q 1) (q 2)) z
  have h : ordinary e.equation (z 0) (z 1) := hz.2.1
  generalize e.equation = k at h ⊢
  cases k <;> simp [ordinary,base,exceptional,rhs,A,B,C] at h ⊢ <;>
    fun_prop (disch := simp [sub_eq_zero] <;> grind)


private lemma quadraticBound {K : Set (ℂ × ℂ)} (hk : IsCompact K)
    (reg : ∀ q ∈ K, e.regular q.1 q.2) (p : Parameters) (M : ℝ) :
    ∃ B : ℝ, ∀ x y z, (x,y) ∈ K → ‖e.E p x y z‖ ≤ M → ‖z‖ ≤ B := by
  let f := fun q : ℂ × ℂ => e.n q.1 q.2 / e.m q.1 q.2
  let g := fun q : (ℂ × ℂ) × ℂ => (q.2 - e.c p q.1.1 q.1.2) / e.m q.1.1 q.1.2
  have cf : ContinuousOn f K := by
    intro q h
    obtain ⟨nz,dm,dn,_⟩ := regularCoeffs p (reg q h)
    exact (dn.continuousAt.div dm.continuousAt nz).continuousWithinAt
  have cg : ContinuousOn g (K ×ˢ closedBall 0 M) := by
    intro q h
    obtain ⟨nz,dm,_,dc⟩ := regularCoeffs p (reg q.1 h.1)
    exact ((continuous_snd.continuousAt.sub (dc.continuousAt.comp (f := Prod.fst) (x := q) continuous_fst.continuousAt)).div
      (dm.continuousAt.comp (f := Prod.fst) (x := q) continuous_fst.continuousAt) nz).continuousWithinAt
  obtain ⟨D,hd⟩ := hk.exists_bound_of_continuousOn cf
  obtain ⟨H,hh⟩ := (hk.prod (isCompact_closedBall 0 M)).exists_bound_of_continuousOn cg
  refine ⟨max 1 (D + |H|),?_⟩
  intro x y z h he
  have nz := (regularCoeffs p (reg _ h)).1
  let q := ((x,y),e.E p x y z)
  have hq : ‖g q‖ ≤ H := hh q ⟨h,by simpa [q,mem_closedBall]⟩
  have eq : z^2 = g q - f (x,y) * z := by
    simp only [g,f,q,E]
    field_simp
    ring
  have bound := norm_sub_le (g q) (f (x,y) * z)
  rw [← eq,norm_pow,norm_mul] at bound
  by_cases hz : ‖z‖ ≤ 1
  · exact hz.trans (le_max_left _ _)
  have hz' : 1 < ‖z‖ := lt_of_not_ge hz
  apply le_max_of_le_right
  apply le_of_mul_le_mul_right _ (zero_lt_one.trans hz')
  nlinarith [mul_le_mul_of_nonneg_right (hd _ h) (norm_nonneg z),
    mul_le_mul_of_nonneg_left hz'.le (abs_nonneg H),le_abs_self H]

private def state (w : ℂ → ℂ) (x : ℂ) : State 2 := ![w x,deriv w x]

private lemma stateODE {w f : ℂ → ℂ} {x : ℂ}
    (sol : MeromorphicSolutionAt e.equation p x f)
    (aw : AnalyticAt ℂ w x) (ew : w =ᶠ[𝓝[≠] x] f) (reg : e.regular x (w x)) :
    ∀ᶠ z in 𝓝 x, fieldPoint z (state w z) (0 : State 0) ∈ region e ∧
      HasDerivAt (state w) (ode e p (fieldPoint z (state w z) 0)) z := by
  let Q := fun z => fieldPoint z (state w z) (0 : State 0)
  have aq : AnalyticAt ℂ Q x := by
    apply analyticAt_fieldPoint analyticAt_id _ analyticAt_const
    apply AnalyticAt.pi
    intro i
    fin_cases i
    · exact aw
    · exact aw.deriv
  have hx : Q x ∈ region e := reg
  have ct := (odeHol (p := p)).continuousOn.continuousAt (regionOpen.mem_nhds hx)
  have eq : (fun z => deriv (deriv w) z) =ᶠ[𝓝[≠] x] fun z => ode e p (Q z) 1 := by
    filter_upwards [sol.2.2,localize (q := fun z => w z = f z) ew] with z hz we
    change w =ᶠ[𝓝 z] f at we
    change deriv (deriv w) z = rhs e.equation p z (w z) (deriv w z)
    rw [we.deriv.deriv_eq,we.deriv_eq,we.eq_of_nhds,hz.2]
  have center : deriv (deriv w) x = ode e p (Q x) 1 :=
    tendsto_nhds_unique_of_eventuallyEq
      (aw.deriv.deriv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (((continuous_apply 1).continuousAt.tendsto.comp
        (ct.tendsto.comp aq.continuousAt.tendsto)).mono_left nhdsWithin_le_nhds) eq
  filter_upwards [aw.eventually_analyticAt,aq.continuousAt.eventually
    (regionOpen.eventually_mem hx),eventually_nhdsWithin_iff.mp eq] with z az rz ez
  refine ⟨rz, hasDerivAt_pi.mpr ?_⟩
  intro i
  fin_cases i
  · exact az.differentiableAt.hasDerivAt
  · change HasDerivAt (deriv w) (ode e p (Q z) 1) z
    have h : deriv (deriv w) z = ode e p (Q z) 1 := by
      by_cases e : z = x
      · subst z; exact center
      exact ez e
    rw [← h]
    exact az.deriv.differentiableAt.hasDerivAt

private lemma sharedRadius {K : Set (ℂ × ℂ)} (hk : IsCompact K)
    (reg : ∀ q ∈ K, e.regular q.1 q.2) (p : Parameters) (M : ℝ) :
    ∃ r : ℝ, 0 < r ∧ ∀ (x : ℂ) (f : ℂ → ℂ) (y : ℂ),
      MeromorphicSolutionAt e.equation p x f →
      sphericalValue f x = some y → (x,y) ∈ interior K →
      (∃ v, ‖v‖ ≤ M ∧ Tendsto (fun z => e.E p z (f z) (deriv f z)) (𝓝[≠] x) (𝓝 v)) →
      ∃ u : ℂ → ℂ, AnalyticOnNhd ℂ u (ball x r) ∧ u =ᶠ[𝓝[≠] x] f := by
  obtain ⟨B,hB⟩ := quadraticBound hk reg p (M+1)
  let pack := fun q : (ℂ × ℂ) × ℂ => (q.1.1, (![q.1.2,q.2] : State 2), (0 : State 0))
  have cp : Continuous pack := by
    refine continuous_fst.fst.prodMk (Continuous.prodMk (continuous_pi ?_) continuous_const)
    intro i
    fin_cases i
    · exact continuous_fst.snd
    · exact continuous_snd
  have inc : ∀ q ∈ pack '' (K ×ˢ closedBall 0 B),
      fieldPoint q.1 q.2.1 q.2.2 ∈ region e := by
    rintro q ⟨t,h,rfl⟩
    exact reg _ h.1
  obtain ⟨r,hr,N,_,sub,solve⟩ := compactData.1 regionOpen (odeHol (p := p))
    ((hk.prod (isCompact_closedBall 0 B)).image cp) inc regionOpen inc
  refine ⟨r,hr,?_⟩
  rintro x f y sol hy hxy ⟨v,hv,tv⟩
  obtain ⟨w,aw,wy,ew⟩ := removable sol.2.1 ((sphericalFinite sol.2.1).mp hy)
  subst y
  have bound : ‖deriv w x‖ ≤ B := by
    apply le_of_tendsto (aw.deriv.continuousAt.norm.tendsto.mono_left
      (nhdsWithin_le_nhds (s := {x}ᶜ)))
    have tm : ∀ᶠ z in 𝓝 x, (z,w z) ∈ K :=
      (continuousAt_id.prodMk_nhds aw.continuousAt).eventually (mem_interior_iff_mem_nhds.mp hxy)
    filter_upwards [tm.filter_mono nhdsWithin_le_nhds,localize (q := fun z => w z = f z) ew,
      tv.norm.eventually (gt_mem_nhds (show ‖v‖ < M+1 by linarith))] with z hz we he
    change w =ᶠ[𝓝 z] f at we
    apply hB _ _ _ hz
    rw [we.deriv_eq,we.eq_of_nhds]
    exact le_of_lt he
  have mem := interior_subset hxy
  obtain ⟨u,_,du,uniq⟩ := solve (pack ((x,w x),deriv w x))
    (sub (mem_image_of_mem _ ⟨mem,by simpa [mem_closedBall] using bound⟩))
  obtain ⟨δ,hd,hs⟩ := Metric.mem_nhds_iff.mp (stateODE sol aw ew (reg _ mem))
  have ee : state w =ᶠ[𝓝 x] u :=
    uniq (ball x δ) (state w) isOpen_ball (mem_ball_self hd) rfl (fun _ h => hs h)
  refine ⟨fun z => u z 0, DifferentiableOn.analyticOnNhd ?_ isOpen_ball, ?_⟩
  · exact fun z hz => (hasDerivAt_pi.mp (du z hz).2 0).differentiableAt.differentiableWithinAt
  filter_upwards [ee.filter_mono nhdsWithin_le_nhds,ew] with z ez hz
  rw [← ez]
  exact hz

theorem painleveCluster : Spec.painleveCluster := by
  intro e p a l b γ Y r lb ref ha lim bv ch y away
  have mer : MerChain (Ico l b) γ Y :=
    ⟨ch.1,fun t ht => ⟨(ch.2 t ht).1.2.1,(ch.2 t ht).2⟩⟩
  refine ⟨?_,exceptionalLimit ha.1 lb mer⟩
  rintro ⟨c,oc,cl⟩
  obtain ⟨ε,pos,avoid⟩ := away
  have reg : e.regular a c := by
    refine ⟨ha,oc,?_⟩
    rw [ref]
    intro eq
    obtain ⟨t,⟨w,hw,hw'⟩,ht⟩ := ((cl ε pos).and_eventually
      (eventually_mem_set.mpr (Ico_mem_nhdsLT lb))).exists
    exact hw'.not_ge (Option.some.inj eq ▸ avoid t ht w hw)
  obtain ⟨ρ,hρ,hK⟩ := nhds_basis_closedBall.mem_iff.mp (baseOpen ha)
  obtain ⟨d,db,inc⟩ := mem_nhdsLT_iff_exists_Ico_subset.mp
    (inter_mem (Ico_mem_nhdsLT lb) (lim (closedBall_mem_nhds a hρ)))
  have sub : Ico d b ⊆ Ico l b := fun _ h => (inc h).1
  have energy := energyBounds e p d b γ Y _ db (isCompact_closedBall a ρ)
    (fun _ h => hK h) (fun _ h => (inc h).2) (bv.mono sub) (restrictChain ch sub)
  simp only [ref] at energy
  obtain ⟨M,bound⟩ := energy ⟨ε,pos,fun t h => avoid t (sub h)⟩
  obtain ⟨δ,hd,hreg⟩ := nhds_basis_closedBall.mem_iff.mp (regOpen reg)
  obtain ⟨R,hr,sol⟩ := sharedRadius (isCompact_closedBall (a,c) δ)
    (e := e) (fun _ h => hreg h) p M
  obtain ⟨s,sb,tail⟩ := mem_nhdsLT_iff_exists_Ico_subset.mp
    (inter_mem (Ico_mem_nhdsLT db) (lim (ball_mem_nhds a (lt_min hd (half_pos hr)))))
  have small (t) (ht : t ∈ Ico s b) : dist (γ t) a < δ ∧ dist (γ t) a < R/2 :=
    lt_min_iff.mp (mem_ball.mp (tail ht).2)
  obtain ⟨t,⟨w,hw,hw'⟩,ht⟩ := ((cl δ hd).and_eventually
    (eventually_mem_set.mpr (Ico_mem_nhdsLT sb))).exists
  have inK : (γ t,w) ∈ interior (closedBall (a,c) δ) := by
    apply ball_subset_interior_closedBall
    rw [mem_ball,Prod.dist_eq]
    exact max_lt (small t ht).1 (by rwa [dist_eq_norm])
  obtain ⟨u,au,eu⟩ := sol _ _ _ (ch.2 t (sub (tail ht).1)).1 hw inK (bound t (tail ht).1)
  have disk : ball a (R/2) ⊆ ball (γ t) R := by
    intro z hz
    have hh := (small t ht).2
    rw [dist_comm] at hh
    exact mem_ball.mpr ((dist_triangle z a (γ t)).trans_lt
      ((add_lt_add (mem_ball.mp hz) hh).trans_eq (add_halves R)))
  have um (z) (hz : z ∈ ball a (R/2)) := (au z (disk hz)).meromorphicAt
  have dom : Ico s b ⊆ Ico l b := fun _ h => sub (tail h).1
  have uc : MerChain (Ico s b) γ (fun _ => u) :=
    ⟨ch.1.mono dom,fun i hi => ⟨um _ (small i hi).2,Eventually.of_forall fun _ => .rfl⟩⟩
  have eq := merIdentity isPreconnected_Ico uc (restrictChain mer dom) ht eu
  unfold ExtendsAcross
  rw [nhdsWithin_inter_of_mem (Ico_mem_nhdsLT lb)]
  refine ⟨inferInstance,lim,R/2,half_pos hr,u,um,?_⟩
  filter_upwards [Ico_mem_nhdsLT sb] with i hi using ⟨(small i hi).2,eq i hi⟩

end JointExpansions.AN14.Painleve.EnergyRow
