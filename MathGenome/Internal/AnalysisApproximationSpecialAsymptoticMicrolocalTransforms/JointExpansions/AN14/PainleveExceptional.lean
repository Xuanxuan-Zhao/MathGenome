import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.PainleveExceptional
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.D02_ENERGY
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.D02_CHARTS
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.PainleveTransfers
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Calculus.ContDiff.RCLike

noncomputable section
open Filter Set Topology Metric
namespace JointExpansions.AN14.Painleve
open Transfer
open private regularCoeffs along from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.EnergyTransport
open private geo nearBase from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.PainleveTransfers

variable {l b : ℝ} {a : ℂ} {γ : ℝ → ℂ} {G : ℝ → ℂ → ℂ} {p : Parameters}
open EnergyRow
open private localize baseOpen from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.D02_ENERGY
set_option maxHeartbeats 800000

private theorem chartLimit (r : ChartRow)
    (lim : approaches r.value (fun t => sphericalValue (G t) (γ t)) b) :
    r.Approaches p γ G b := by
  intro U hu
  obtain ⟨ε,he,hU⟩ := Metric.mem_nhds_iff.mp hu
  have val (t y) (hy : r.AtOrdinary p γ G t y) :
      sphericalValue (G t) (γ t) = some (y (γ t)) := by
    rw [← sphericalCongr hy.2]
    exact (sphericalFinite hy.1.1.meromorphicAt).mpr
      (hy.1.1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  cases hv : r.value with
  | none =>
    rw [hv] at lim
    filter_upwards [lim ε⁻¹] with t ht
    intro y hy
    have h := ht _ (val t y hy)
    have pos := (inv_pos.mpr he).trans h
    refine ⟨(y (γ t))⁻¹,hU ?_,inv_ne_zero (norm_pos_iff.mp pos),?_⟩
    · rw [mem_ball_zero_iff,norm_inv]
      exact (inv_lt_comm₀ pos he).mpr h
    · simp [hv]
  | some c =>
    rw [hv] at lim
    filter_upwards [lim ε he] with t ht
    intro y hy
    obtain ⟨w,hw,hw'⟩ := ht
    have eq := Option.some.inj ((val t y hy).symm.trans hw)
    have ex : some c ∈ exceptional r.energy.equation (γ t) := by
      cases r <;> simp [ChartRow.value] at hv <;>
        simp [ChartRow.energy,equation,exceptional,← hv]
    refine ⟨w-c,hU (mem_ball_zero_iff.mpr hw'),sub_ne_zero.mpr ?_,by simp [hv,eq]⟩
    intro h
    exact hy.1.2.self_of_nhds.1.2 (by rw [eq,h]; exact ex)

private theorem chartBound (r : ChartRow) {d : ℝ} (db : d < b)
    (bd : r.energy.energyBound p γ G (Ico d b)) : r.EnergyBound p γ G b := by
  obtain ⟨M,hM⟩ := bd
  refine ⟨M,?_⟩
  filter_upwards [Ico_mem_nhdsLT db] with t ht
  intro y hy reg
  obtain ⟨v,hv,tv⟩ := hM t ht
  obtain ⟨_,dm,dn,dc⟩ := regularCoeffs p reg
  have dy := hy.1.1.differentiableAt.hasDerivAt
  have dz := hy.1.1.deriv.continuousAt
  have cont : ContinuousAt (fun x => r.energy.E p x (y x) (deriv y x)) (γ t) :=
    ((((along dm dy).2.continuousAt.mul (dz.pow 2)).add
       ((along dn dy).2.continuousAt.mul dz)).add (along dc dy).2.continuousAt)
  have eq := tendsto_nhds_unique (cont.tendsto.mono_left nhdsWithin_le_nhds)
    (tv.congr' (show _ =ᶠ[𝓝[≠] (γ t)] (fun x => r.energy.E p x (y x) (deriv y x)) from by
      filter_upwards [localize hy.2] with x hx
      have e : y =ᶠ[𝓝 x] G t := hx
      simp only [e.eq_of_nhds,e.deriv_eq]))
  exact eq.symm ▸ hv

private theorem byChart (r : ChartRow) (adm : r.admissible p)
    (lb : l < b) (ha : a ∈ base r.energy.equation)
    (bv : BoundedVariationOn γ (Ioo l b))
    (ch : GermChain (fun y x => MeromorphicSolutionAt r.energy.equation p x y) (Ioo l b) γ G)
    (tg : Tendsto γ (𝓝[<] b) (𝓝 a))
    (lim : approaches r.value (fun t => sphericalValue (G t) (γ t)) b) :
    ExtendsAcross MeromorphicAt (Ioo l b) γ G b a := by
  refine ChartRow.chartContinuation r p l b a γ G adm lb ha ch tg (chartLimit r lim) ?_
  have ad : r.energy.admissibleBase a := by cases r <;> exact ⟨ha,trivial⟩
  obtain ⟨ρ,hρ,hK⟩ := nhds_basis_closedBall.mem_iff.mp (baseOpen ad)
  have away : ∀ᶠ t in 𝓝[<] b, r.energy.reference = some 0 →
      ∀ w, sphericalValue (G t) (γ t) = some w → (1:ℝ) ≤ ‖w-0‖ := by
    by_cases h : r.energy.reference = some 0
    · have ev : r.value = none := by cases r <;> simp_all [ChartRow.energy,reference,ChartRow.value]
      rw [ev] at lim
      filter_upwards [lim 1] with t ht using fun _ w hw => by simpa using (ht w hw).le
    · exact Eventually.of_forall fun _ e => (h e).elim
  obtain ⟨d,db,hd⟩ := mem_nhdsLT_iff_exists_Ico_subset.mp
    (inter_mem (Ioo_mem_nhdsLT lb) (inter_mem (tg (closedBall_mem_nhds a hρ)) away))
  have sub : Ico d b ⊆ Ioo l b := fun _ h => (hd h).1
  have eb := energyBounds r.energy p d b γ G _ db (isCompact_closedBall a ρ)
    (fun _ h => hK h) (fun _ h => (hd h).2.1) (bv.mono sub) (restrictChain ch sub)
  have aw : r.energy.reference = some 0 → ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Ico d b,
      ∀ w, sphericalValue (G t) (γ t) = some w → ε ≤ ‖w-0‖ :=
    fun h => ⟨1,one_pos,fun _ ht => (hd ht).2.2 h⟩
  cases r
  all_goals first
    | exact chartBound _ db (eb (aw rfl))
    | obtain ⟨s,hs,bd⟩ := eb lim; exact chartBound _ hs.2 bd

private theorem punct (r : Row) {x : ℂ} (h : x ∈ base (eqn r)) :
    Tendsto (X r) (𝓝[≠] x) (𝓝[≠] (X r x)) := by
  refine tendsto_nhdsWithin_iff.mpr
    ⟨(geo r x h).2.1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,?_⟩
  filter_upwards [self_mem_nhdsWithin, (nearBase r x h).filter_mono nhdsWithin_le_nhds]
    with z hz bz
  intro e
  exact hz ((geo r z bz).2.2.symm.trans ((congrArg (X r) e).trans (geo r x h).2.2))

private theorem punctBack (r : Row) {x : ℂ} (h : x ∈ base (eqn r)) :
    Tendsto (X r) (𝓝[≠] (X r x)) (𝓝[≠] x) := by
  simpa only [(geo r x h).2.2] using punct r (geo r x h).1

private theorem pullMer (r : Row) {x : ℂ} {f : ℂ → ℂ}
    (h : x ∈ base (eqn r)) (m : MeromorphicAt f (X r x)) :
    MeromorphicAt (pull r f) x := by
  have u := m.comp_analyticAt (geo r x h).2.1
  have i : MeromorphicAt (fun z : ℂ => z) x := analyticAt_id.meromorphicAt
  have c : MeromorphicAt (fun _ : ℂ => (1:ℂ)) x := analyticAt_const.meromorphicAt
  cases r <;> first | exact u.inv | exact c.sub u | exact i.sub ((i.sub c).mul u)

private theorem pullCongr (r : Row) {x : ℂ} {f g : ℂ → ℂ}
    (h : x ∈ base (eqn r)) (e : f =ᶠ[𝓝[≠] (X r x)] g) :
    pull r f =ᶠ[𝓝[≠] x] pull r g := by
  filter_upwards [(punct r h).eventually e] with z hz
  cases r <;> simp only [pull,hz]

private theorem pullSol (r : Row) {x : ℂ} {f : ℂ → ℂ}
    (s : MeromorphicSolutionAt (eqn r) p x f) :
    MeromorphicSolutionAt (eqn r) (params r p) (X r x) (pull r f) ∧
    pull r (pull r f) =ᶠ[𝓝[≠] x] f := by
  obtain ⟨hx,m,sol⟩ := s
  obtain ⟨bx,_,ix⟩ := geo r x hx
  have reg : ∀ᶠ z in 𝓝[≠] x, RegularAt (eqn r) p z f :=
    (m.eventually_analyticAt.and (localize sol))
  refine ⟨⟨bx,pullMer r bx (by rw [ix]; exact m),?_⟩,?_⟩
  · filter_upwards [(punctBack r hx).eventually reg,
      (nearBase r _ bx).filter_mono nhdsWithin_le_nhds] with z hz bz
    exact (germs r p z f hz bz).1.2.self_of_nhds
  · filter_upwards [reg] with z hz
    obtain ⟨bz,_,iz⟩ := geo r z hz.2.self_of_nhds.1.1
    have e := (germs r p _ f (by rw [iz]; exact hz) bz).2.2.1
    rw [iz] at e
    exact e.eq_of_nhds

private def sourceValue (r : Row) (x : ℂ) : Option ℂ :=
  match r with
  | .swap => some 1
  | .moving => some x
  | _ => none

private theorem limitZero (r : Row) (lb : l < b) (ha : a ∈ base (eqn r))
    (ch : GermChain (fun y x => MeromorphicSolutionAt (eqn r) p x y) (Ioo l b) γ G)
    (tg : Tendsto γ (𝓝[<] b) (𝓝 a))
    (lim : approaches (sourceValue r a) (fun t => sphericalValue (G t) (γ t)) b) :
    approaches (some 0) (fun t => sphericalValue (pull r (G t)) (X r (γ t))) b := by
  have mer : ∀ᶠ t in 𝓝[<] b, MeromorphicAt (G t) (γ t) ∧
      MeromorphicAt (pull r (G t)) (X r (γ t)) ∧
      Tendsto (X r) (𝓝[≠] (X r (γ t))) (𝓝[≠] (γ t)) := by
    filter_upwards [Ioo_mem_nhdsLT lb] with t ht
    have s := (ch.2 t ht).1
    exact ⟨s.2.1,(pullSol r s).1.2.1,punctBack r s.1⟩
  intro ε he
  simp only [sub_zero]
  cases hv : sourceValue r a with
  | none =>
    rw [hv] at lim
    have inv : ∀ f z, pull r f z = (f (X r z))⁻¹ := by
      cases r <;> simp [sourceValue] at hv <;> intros <;> rfl
    filter_upwards [mer,lim ε⁻¹] with t hm ht
    obtain ⟨m,n,tx⟩ := hm
    cases hy : sphericalValue (G t) (γ t) with
    | none =>
      refine ⟨0,(sphericalFinite n).mpr ?_,by simpa using he⟩
      simp_rw [funext (inv (G t))]
      exact tendsto_inv₀_cobounded.comp (((sphericalPole m).mp hy).comp tx)
    | some w =>
      have h := ht w hy
      have pos := (inv_pos.mpr he).trans h
      refine ⟨w⁻¹,(sphericalFinite n).mpr ?_,by rw [norm_inv]; exact (inv_lt_comm₀ pos he).mpr h⟩
      simp_rw [funext (inv (G t))]
      exact (((sphericalFinite m).mp hy).comp tx).inv₀ (norm_pos_iff.mp pos)
  | some c =>
    rw [hv] at lim
    let w := fun t => (sphericalValue (G t) (γ t)).getD 0
    have tw : Tendsto w (𝓝[<] b) (𝓝 c) := by
      apply Metric.tendsto_nhds.mpr
      intro d hd
      filter_upwards [lim d hd] with t ht
      obtain ⟨v,hv',h⟩ := ht
      simpa [w,hv',dist_eq_norm] using h
    have wy : ∀ᶠ t in 𝓝[<] b, Tendsto (G t ∘ X r) (𝓝[≠] (X r (γ t))) (𝓝 (w t)) := by
      filter_upwards [mer,lim 1 one_pos] with t hm ht
      obtain ⟨v,hv',_⟩ := ht
      apply Tendsto.comp _ hm.2.2
      exact (sphericalFinite hm.1).mp (by simp [w,hv'])
    have tx := (geo r a ha).2.1.continuousAt.tendsto.comp tg
    cases r <;> simp [sourceValue] at hv
    · subst c
      have h : Tendsto (fun t => 1 - w t) (𝓝[<] b) (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (1:ℂ))).sub tw
      filter_upwards [mer,wy, h.eventually (ball_mem_nhds _ he)] with t hm ht hb
      exact ⟨_,(sphericalFinite hm.2.1).mpr (tendsto_const_nhds.sub ht),
        mem_ball_zero_iff.mp hb⟩
    · subst c
      have e : X .moving a - (X .moving a - 1)*a = 0 := by
        have h : a ≠ 1 := ha.2
        have hn := sub_ne_zero.mpr h
        simp only [X]
        field_simp
        ring
      have h := tx.sub ((tx.sub (tendsto_const_nhds (x := (1:ℂ)))).mul tw)
      rw [e] at h
      filter_upwards [mer,wy,h.eventually (ball_mem_nhds _ he)] with t hm ht hb
      have i : Tendsto (fun z : ℂ => z) (𝓝[≠] (X .moving (γ t))) (𝓝 (X .moving (γ t))) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      exact ⟨_,(sphericalFinite hm.2.1).mpr (i.sub ((i.sub tendsto_const_nhds).mul ht)),
        mem_ball_zero_iff.mp hb⟩

private def Finish (q : Equation) (p : Parameters) (a : ℂ) (v : Option ℂ) : Prop :=
  ∀ {l b : ℝ} {γ : ℝ → ℂ} {G : ℝ → ℂ → ℂ}, l < b → a ∈ base q →
    BoundedVariationOn γ (Ioo l b) →
    GermChain (fun y x => MeromorphicSolutionAt q p x y) (Ioo l b) γ G →
    Tendsto γ (𝓝[<] b) (𝓝 a) →
    approaches v (fun t => sphericalValue (G t) (γ t)) b →
    ExtendsAcross MeromorphicAt (Ioo l b) γ G b a

private theorem direct (r : ChartRow) (h : r.admissible p) :
    Finish r.energy.equation p a r.value :=
  by intro l b γ G; exact byChart r h

private theorem transferZero (r : Row)
    (endpt : Finish (eqn r) (params r p) (X r a) (some 0)) :
    Finish (eqn r) p a (sourceValue r a) := by
  intro l b γ G lb ha bv ch tg lim
  obtain ⟨ba,an,_⟩ := geo r a ha
  obtain ⟨K,S,hs,lip⟩ := an.hasStrictFDerivAt.exists_lipschitzOnWith
  obtain ⟨d,db,hd⟩ := mem_nhdsLT_iff_exists_Ico_subset.mp
    (inter_mem (Ioo_mem_nhdsLT lb) (tg hs))
  have sub : Ioo d b ⊆ Ioo l b := fun _ h => (hd (Ioo_subset_Ico_self h)).1
  have maps : MapsTo γ (Ioo d b) S := fun _ h => (hd (Ioo_subset_Ico_self h)).2
  have len := lip.comp_boundedVariationOn maps (bv.mono sub)
  have tr : GermChain (fun y x => MeromorphicSolutionAt (eqn r) (params r p) x y)
      (Ioo d b) (X r ∘ γ) (fun t => pull r (G t)) := by
    have c := restrictChain ch sub
    refine ⟨lip.continuousOn.comp c.1 maps, fun t ht =>
      ⟨(pullSol r (c.2 t ht).1).1,?_⟩⟩
    filter_upwards [(c.2 t ht).2,self_mem_nhdsWithin] with u hu bu
    obtain ⟨bx,_,ix⟩ := geo r _ (c.2 u bu).1.1
    exact pullCongr r bx (by rw [Function.comp_apply,ix]; exact hu)
  have ext := endpt db ba len tr (an.continuousAt.tendsto.comp tg)
    (limitZero r lb ha ch tg lim)
  unfold ExtendsAcross at ext ⊢
  rw [inter_eq_self_of_subset_left (show Ioo d b ⊆ Iio b from fun _ h => h.2),
    nhdsWithin_Ioo_eq_nhdsLT db] at ext
  rw [inter_eq_self_of_subset_left (show Ioo l b ⊆ Iio b from fun _ h => h.2),
    nhdsWithin_Ioo_eq_nhdsLT lb]
  obtain ⟨_,_,ρ,hρ,f,m,agree⟩ := ext
  obtain ⟨δ,hδ,hU⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (nearBase r a ha) (an.continuousAt (ball_mem_nhds _ hρ)))
  refine ⟨inferInstance,tg,δ,hδ,pull r f,fun z hz =>
    pullMer r (hU hz).1 (m _ (hU hz).2),?_⟩
  filter_upwards [agree,tg (ball_mem_nhds _ hδ),Ioo_mem_nhdsLT lb] with t ht bt it
  exact ⟨bt,(pullCongr r (hU bt).1 ht.2).trans (pullSol r (ch.2 t it).1).2⟩

private theorem third (h : ¬ (p.β = 0 ∧ p.δ = 0)) : Finish .III p a (some 0) := by
  by_cases e : p.δ = 0
  · exact direct .III₀Sq ⟨e,fun k => h ⟨k,e⟩⟩
  · exact direct .III₀ e

private theorem fifth : Finish .V p a (some 0) := by
  by_cases e : p.β = 0
  · exact direct .V₀Sq e
  · exact direct .V₀ e

private theorem sixth : Finish .VI p a (some 0) := by
  by_cases e : p.β = 0
  · exact direct .VI₀Sq e
  · exact direct .VI₀ e

theorem exceptionalContinuation : Spec.exceptionalContinuation := by
  intro q p l b a γ G v iii vnd lb ha hv bv ch tg lim
  suffices h : Finish q p a v from h lb ha bv ch tg lim
  cases q <;> simp [exceptional] at hv
  · subst v
    exact direct .IInf trivial
  · subst v
    exact direct .IIInf trivial
  · obtain ⟨h,k⟩ := iii rfl
    rcases hv with rfl|rfl
    · apply transferZero .iii
      exact third (by simpa [params] using k)
    · exact third h
  · rcases hv with rfl|rfl
    · exact direct .IVInf trivial
    · by_cases e : p.β = 0
      · exact direct .IV₀Sq e
      · exact direct .IV₀ e
  · rcases hv with rfl|rfl|rfl
    · exact transferZero .v fifth
    · exact fifth
    · by_cases e : p.δ = 0
      · exact direct .V₁Sq ⟨e,fun k => vnd rfl ⟨k,e⟩⟩
      · exact direct .V₁ e
  · rcases hv with rfl|rfl|rfl|rfl
    · exact transferZero .recip sixth
    · exact sixth
    · exact transferZero .swap sixth
    · exact transferZero .moving sixth

end JointExpansions.AN14.Painleve
