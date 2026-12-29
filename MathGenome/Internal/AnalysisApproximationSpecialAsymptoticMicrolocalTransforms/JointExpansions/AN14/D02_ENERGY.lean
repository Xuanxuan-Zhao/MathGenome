import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.D02_ENERGY
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.EnergyTransport
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.EnergyI
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.EnergyII
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.EnergyIII
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.EnergyIV
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.EnergyV
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.EnergyVI
import Batteries.Tactic.OpenPrivate

open Filter Set Topology Metric
noncomputable section
namespace JointExpansions.AN14.Painleve.EnergyRow
open private moveCenter from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.GermChains


set_option maxHeartbeats 1200000
variable {e : EnergyRow} {p : Parameters} {a b : ℝ} {γ : ℝ → ℂ}
  {Y : ℝ → ℂ → ℂ} {K : Set ℂ} {u : ℂ → ℂ}

private theorem merE (e : EnergyRow) (p : Parameters) {x : ℂ} {f : ℂ → ℂ}
    (h : MeromorphicAt f x) :
    MeromorphicAt (fun z => e.E p z (f z) (deriv f z)) x := by
  have hd := h.deriv
  cases e <;> simp only [E,m,n,c,equation] <;> fun_prop

private theorem regOpen {x y : ℂ} (h : e.regular x y) :
    ∀ᶠ z : ℂ × ℂ in 𝓝 (x,y), e.regular z.1 z.2 := by
  have h₁ := (continuous_fst : Continuous (Prod.fst : ℂ × ℂ → ℂ)).continuousAt (x := (x,y))
  have h₂ := (continuous_snd : Continuous (Prod.snd : ℂ × ℂ → ℂ)).continuousAt (x := (x,y))
  cases e <;> simp [regular, admissibleBase, ordinary, base, exceptional, reference, equation] at h ⊢
  all_goals
    repeat' first
      | apply And.intro
      | exact h₁.eventually_ne (by dsimp; tauto)
      | exact h₂.eventually_ne (by dsimp; tauto)
      | exact ((h₂.sub h₁).eventually_ne (y := 0) (by dsimp; rw [sub_eq_zero]; tauto)).mono (fun _ h => sub_ne_zero.mp h)
      | tauto

private theorem baseOpen {x : ℂ} (h : e.admissibleBase x) :
    ∀ᶠ z in 𝓝 x, e.admissibleBase z := by
  cases e <;> simp [admissibleBase,base,equation] at h ⊢
  all_goals
    repeat' first | apply And.intro | exact eventually_ne_nhds (by tauto) | tauto

private def Data (e : EnergyRow) (p : Parameters) (u : ℂ → ℂ) (S : Set (ℂ × ℂ)) :=
  ∃ (P : ℂ → ℂ → ℂ) (F G H : ℂ × ℂ → ℂ),
    (∀ z ∈ S, AnalyticAt ℂ F z ∧ AnalyticAt ℂ G z ∧ AnalyticAt ℂ H z) ∧
    ∀ x y, e.regular x y → (x,u y) ∈ S →
      deriv (e.m x) y + 2 * A e.equation x y * e.m x y = 0 ∧
      e.PrimitiveAt p P x y ∧ P x y = F (x,u y) ∧
      e.L x y = G (x,u y) ∧ e.J p P x y = H (x,u y)

private def LiftAt (e : EnergyRow) (u f : ℂ → ℂ) (x : ℂ) (T : Set ℂ) :=
  ∃ w : ℂ → ℂ, AnalyticAt ℂ w x ∧ w x ∈ T ∧
    ∀ᶠ z in 𝓝[≠] x, w z = u (f z) ∧ some (f z) ≠ e.reference ∧ AnalyticAt ℂ u (f z)



private theorem localize {x : ℂ} {q : ℂ → Prop} (h : ∀ᶠ z in 𝓝[≠] x, q z) :
    ∀ᶠ z in 𝓝[≠] x, ∀ᶠ r in 𝓝 z, q r := by
  filter_upwards [(eventually_nhdsWithin_iff.mp h).eventually_nhds.filter_mono
    nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz hne
  filter_upwards [hz, isOpen_compl_singleton.mem_nhds hne] with w hw he using hw he

private theorem transport {S : Set (ℂ × ℂ)} {T : Set ℂ}
    (dat : Data e p u S) (op : IsOpen S) (hk : IsCompact K) (ht : IsCompact T)
    (sub : K ×ˢ T ⊆ S) (baseK : ∀ x ∈ K, e.admissibleBase x)
    (maps : MapsTo γ (Ico a b) K) (bv : BoundedVariationOn γ (Ico a b))
    (ch : GermChain (fun f x => MeromorphicSolutionAt e.equation p x f) (Ico a b) γ Y)
    (lift : ∀ t ∈ Ico a b, LiftAt e u (Y t) (γ t) T) :
    e.energyBound p γ Y (Ico a b) := by
  obtain ⟨P,F,G,H,an,eq⟩ := dat
  choose! W aw wt we using lift
  let Z := fun t z => (z,W t z)
  have az (t) (h : t ∈ Ico a b) : AnalyticAt ℂ (Z t) (γ t) :=
    analyticAt_id.prod (aw t h)
  have hz (t) (h : t ∈ Ico a b) : Z t (γ t) ∈ K ×ˢ T := ⟨maps h, wt t h⟩
  have hol (D : ℂ × ℂ → ℂ) (ad : ∀ z ∈ S, AnalyticAt ℂ D z) :
      HolChain (Ico a b) γ (fun t => D ∘ Z t) := by
    refine ⟨ch.1, fun t h => ⟨(ad _ (sub (hz t h))).comp (az t h), ?_⟩⟩
    filter_upwards [(ch.2 t h).2, (ch.1 t h).eventually (moveCenter (we t h)),
      self_mem_nhdsWithin] with r er wr hr
    filter_upwards [er, wr, we r hr] with z ez wz rz
    simp only [Function.comp_apply,Z,wz.1,rz.1,ez]
  have hf := hol F (fun z h => (an z h).1)
  have hg := hol G (fun z h => (an z h).2.1)
  have hh := hol H (fun z h => (an z h).2.2)
  let U := fun t z => e.E p z (Y t z) (deriv (Y t) z) - F (Z t z)
  have hu : MerChain (Ico a b) γ U := by
    refine ⟨ch.1, fun t h => ⟨(merE e p (ch.2 t h).1.2.1).sub
      (hf.2 t h).1.meromorphicAt, ?_⟩⟩
    filter_upwards [(ch.2 t h).2, (hf.2 t h).2] with r er fr
    filter_upwards [er, localize (q := fun z => Y t z = Y r z) er, fr] with z ez dz fz
    change Y t =ᶠ[𝓝 z] Y r at dz
    change F (Z t z) = F (Z r z) at fz
    simp only [U,ez,dz.deriv_eq,fz]
  have bound (D : ℂ × ℂ → ℂ) (ad : ∀ z ∈ S, AnalyticAt ℂ D z) :=
    (hk.prod ht).exists_bound_of_continuousOn
      (f := D) (fun z h => (ad z (sub h)).continuousAt.continuousWithinAt)
  obtain ⟨f,bf⟩ := bound F (fun z h => (an z h).1)
  obtain ⟨g,bg⟩ := bound G (fun z h => (an z h).2.1)
  obtain ⟨j,bj⟩ := bound H (fun z h => (an z h).2.2)
  let M := max 0 (max g j)
  have hm : 0 ≤ M := le_max_left _ _
  have ode (t) (h : t ∈ Ico a b) :
      ∀ᶠ z in 𝓝[≠] (γ t), deriv (U t) z = G (Z t z) * U t z + H (Z t z) := by
    have sol := (ch.2 t h).1
    have good : ∀ᶠ z in 𝓝[≠] (γ t), e.regular z (Y t z) ∧
        Z t z ∈ S ∧ W t z = u (Y t z) ∧ AnalyticAt ℂ u (Y t z) := by
      filter_upwards [we t h, sol.2.2, (baseOpen (baseK _ (maps h))).filter_mono
        nhdsWithin_le_nhds, ((az t h).continuousAt.eventually
          (op.eventually_mem (sub (hz t h)))).filter_mono nhdsWithin_le_nhds]
        with z w r b' s using ⟨⟨b',r.1,w.2.1⟩,s,w.1,w.2.2⟩
    filter_upwards [localize good, localize sol.2.2, sol.2.1.eventually_analyticAt]
      with z gz rz yz
    obtain ⟨reg,mem,ew,au⟩ := gz.self_of_nhds
    have sz : (z,u (Y t z)) ∈ S := ew ▸ (show (z,W t z) ∈ S from mem)
    obtain ⟨can,pr,_,el,ej⟩ := eq z _ reg sz
    have dp : DifferentiableAt ℂ (Function.uncurry P) (z,Y t z) := by
      let A' := fun v : ℂ × ℂ => (v.1,u v.2)
      have aa : AnalyticAt ℂ A' (z,Y t z) :=
        (analyticAt_fst).prod (au.comp (f := (Prod.snd : ℂ × ℂ → ℂ)) (x := (z,Y t z)) analyticAt_snd)
      apply ((an _ sz).1.comp (f := A') (x := (z,Y t z)) aa).differentiableAt.congr_of_eventuallyEq
      filter_upwards [regOpen reg, aa.continuousAt.eventually (op.eventually_mem sz)]
        with v rv sv using (eq _ _ rv sv).2.2.1
    have eu : U t =ᶠ[𝓝 z] e.corrected p P (Y t) := by
      filter_upwards [gz] with r hr
      obtain ⟨rr,sr,wr,_⟩ := hr
      change (r,W t r) ∈ S at sr
      rw [wr] at sr
      simp only [U,corrected,Z,wr,(eq _ _ rr sr).2.2.1]
    rw [eu.deriv_eq,eu.eq_of_nhds,
      (energyDerivative e p P _ _ ⟨yz,rz⟩ reg can dp pr).2.2.2.deriv,el,ej]
    simp only [Z,ew]
  obtain ⟨v,hv,est⟩ := energyTransport (M := M) hu hg hh (fun t h =>
    ⟨(bg _ (hz t h)).trans ((le_max_left _ _).trans (le_max_right _ _)),
     (bj _ (hz t h)).trans ((le_max_right _ _).trans (le_max_right _ _)), ode t h⟩)
  let l := (eVariationOn γ (Ico a b)).toReal
  refine ⟨(‖v a‖ + M*l)*Real.exp (M*l) + f, fun t h => ⟨v t + F (Z t (γ t)), ?_, ?_⟩⟩
  · have ss : Icc a t ⊆ Ico a b := fun _ r => ⟨r.1,r.2.trans_lt h.2⟩
    have lm := ENNReal.toReal_mono bv (eVariationOn.mono γ ss)
    refine (norm_add_le _ _).trans (add_le_add ((est a t h.1 ss (bv.mono ss)).trans ?_)
      (bf _ (hz t h)))
    dsimp [l]
    gcongr
  · have tv := (sphericalFinite (hu.2 t h).1).mp (hv t h)
    have tf := (hf.2 t h).1.continuousAt.continuousWithinAt (s := {γ t}ᶜ)
    apply (tv.add tf).congr'
    exact Eventually.of_forall fun z => sub_add_cancel _ _


private def invAt (c y : ℂ) := 1 / (y-c)

private theorem removable {x v : ℂ} {f : ℂ → ℂ} (h : MeromorphicAt f x)
    (t : Tendsto f (𝓝[≠] x) (𝓝 v)) :
    ∃ w, AnalyticAt ℂ w x ∧ w x = v ∧ w =ᶠ[𝓝[≠] x] f := by
  have hn : 0 ≤ meromorphicOrderAt f x := by
    by_contra! neg
    have a := (sphericalFinite h).mpr t
    simp [sphericalValue,neg] at a
  obtain ⟨w,aw,ew⟩ := h.meromorphicOrderAt_nonneg_iff.mp hn
  exact ⟨w,aw,tendsto_nhds_unique (aw.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (t.congr' ew),ew.symm⟩

private theorem invLift {x c : ℂ} {f : ℂ → ℂ} {ε : ℝ} (h : MeromorphicAt f x)
    (ref : e.reference = some c ∨ e.reference = none)
    (pos : 0 < ε) (away : ∀ w, sphericalValue f x = some w → ε ≤ ‖w-c‖) :
    LiftAt e (invAt c) f x (closedBall 0 ε⁻¹) := by
  have lim : ∃ v : ℂ, ‖v‖ ≤ ε⁻¹ ∧ Tendsto (fun z => (f z-c)⁻¹) (𝓝[≠] x) (𝓝 v) ∧
      ∀ᶠ z in 𝓝[≠] x, f z ≠ c := by
    cases he : sphericalValue f x with
    | some w =>
      have hw := away w he
      have hn : w-c ≠ 0 := norm_pos_iff.mp (pos.trans_le hw)
      have tw := (sphericalFinite h).mp he
      exact ⟨(w-c)⁻¹, by rw [norm_inv]; exact inv_anti₀ pos hw,
        (tw.sub_const c).inv₀ hn, tw.eventually (eventually_ne_nhds (sub_ne_zero.mp hn))⟩
    | none =>
      have tw := (sphericalPole h).mp he
      refine ⟨0,by simp [pos.le],tendsto_inv₀_cobounded.comp
        ((tendsto_sub_const_cobounded c).comp tw),?_⟩
      filter_upwards [(tendsto_norm_cobounded_atTop.comp tw).eventually
        (eventually_gt_atTop ‖c‖)] with z hz
      exact fun h' => (ne_of_gt hz) (congrArg norm h')
  obtain ⟨v,hv,tv,ne⟩ := lim
  obtain ⟨w,aw,ew,fw⟩ := removable (h.sub (MeromorphicAt.const c x)).inv tv
  refine ⟨w,aw,by simpa [mem_closedBall,ew] using hv,?_⟩
  filter_upwards [ne,fw] with z hz wz
  refine ⟨by simpa [invAt,one_div] using wz, by rcases ref with r|r <;> simp [r,hz],?_⟩
  unfold invAt
  fun_prop (disch := exact sub_ne_zero.mpr hz)

private def domain (e : EnergyRow) := {z : ℂ × ℂ | e.admissibleBase z.1}

private theorem openDomain (e : EnergyRow) : IsOpen (domain e) :=
  isOpen_iff_mem_nhds.mpr fun _ h => continuous_fst.continuousAt.eventually (baseOpen h)

private theorem across {c : ℂ} (dat : Data e p (invAt c) (domain e))
    (ref : e.reference = some c ∨ e.reference = none)
    (hk : IsCompact K) (baseK : ∀ x ∈ K, e.admissibleBase x)
    (maps : MapsTo γ (Ico a b) K) (bv : BoundedVariationOn γ (Ico a b))
    (ch : GermChain (fun f x => MeromorphicSolutionAt e.equation p x f) (Ico a b) γ Y)
    (away : ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Ico a b, ∀ w,
      sphericalValue (Y t) (γ t) = some w → ε ≤ ‖w-c‖) :
    e.energyBound p γ Y (Ico a b) := by
  obtain ⟨ε,pos,ha⟩ := away
  exact transport dat (openDomain e) hk (isCompact_closedBall 0 ε⁻¹)
    (fun _ h => baseK _ h.1) baseK maps bv ch
    (fun t h => invLift (ch.2 t h).1.2.1 ref pos (ha t h))

private def Near (e : EnergyRow) (p : Parameters) (c : ℂ) :=
  ∃ S, IsOpen S ∧ (∀ x, e.admissibleBase x → (x,c) ∈ S) ∧ Data e p id S

private theorem tailBound {c : ℂ} (dat : Near e p c) (ref : e.reference = none)
    (ab : a < b) (hk : IsCompact K) (baseK : ∀ x ∈ K, e.admissibleBase x)
    (maps : MapsTo γ (Ico a b) K) (bv : BoundedVariationOn γ (Ico a b))
    (ch : GermChain (fun f x => MeromorphicSolutionAt e.equation p x f) (Ico a b) γ Y)
    (lim : approaches (some c) (fun t => sphericalValue (Y t) (γ t)) b) :
    ∃ d ∈ Ico a b, e.energyBound p γ Y (Ico d b) := by
  obtain ⟨S,op,inc,data⟩ := dat
  have ss : K ×ˢ ({c} : Set ℂ) ⊆ S := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    change y = c at hy
    exact hy.symm ▸ inc x (baseK x hx)
  obtain ⟨U,V,_,ov,ku,cv,uv⟩ := generalized_tube_lemma hk isCompact_singleton op ss
  obtain ⟨r,pos,rv⟩ := nhds_basis_closedBall.mem_iff.mp (ov.mem_nhds (cv (mem_singleton c)))
  obtain ⟨d,db,hd⟩ := mem_nhdsLT_iff_exists_Ico_subset.mp
    (inter_mem (Ico_mem_nhdsLT ab) (lim r pos))
  have sub : Ico d b ⊆ Ico a b := fun _ h => (hd h).1
  refine ⟨d,sub (left_mem_Ico.mpr db),transport data op hk (isCompact_closedBall c r)
    (fun z h => uv ⟨ku h.1,rv h.2⟩) baseK (maps.mono_left sub) (bv.mono sub)
    (restrictChain ch sub) ?_⟩
  intro t h
  obtain ⟨v,ev,hv⟩ := (hd h).2
  have mer := (ch.2 t (sub h)).1.2.1
  obtain ⟨w,aw,ew,fw⟩ := removable mer ((sphericalFinite mer).mp ev)
  refine ⟨w,aw,by rw [ew,mem_closedBall,dist_eq_norm]; exact hv.le,?_⟩
  filter_upwards [fw] with z hz using ⟨hz,by simp [ref],analyticAt_id⟩


attribute [local fun_prop] analyticAt_fst analyticAt_snd

/-- Change from finite and reciprocal charts to a single chart centered at infinity. -/
private theorem shift {c : ℂ} {f : ℂ → ℂ → ℂ}
    (fin : ∀ x y, x ≠ 0 → y ≠ c → VAnalytic f x y)
    (inf : ∃ g, (∀ x w, x ≠ 0 → w ≠ c → VAnalytic g x w) ∧
      ∀ x w, x ≠ 0 → w ≠ c → w ≠ 0 → g x w = f x w⁻¹)
    (hc : c ≠ 0) :
    ∃ F : ℂ × ℂ → ℂ, (∀ z : ℂ × ℂ, z.1 ≠ 0 → AnalyticAt ℂ F z) ∧
      ∀ x y, y ≠ c → F (x, invAt c y) = f x y := by
  classical
  obtain ⟨g,ag,eg⟩ := inf
  let F := fun z : ℂ × ℂ => if z.2 = 0 then g z.1 0 else f z.1 (z.2⁻¹+c)
  refine ⟨F,?_,?_⟩
  · rintro ⟨x,w⟩ hx
    change x ≠ 0 at hx
    by_cases hw : w = 0
    · subst w
      let r := fun z : ℂ × ℂ => z.2 / (1+c*z.2)
      have ar : AnalyticAt ℂ r (x,0) := by unfold r; fun_prop (disch := simp)
      have r0 : r (x,0) = 0 := by simp [r]
      have a := ag x (r (x,0)) hx (by rw [r0]; exact hc.symm)
      apply (AnalyticAt.comp (g := Function.uncurry g) (f := fun z : ℂ × ℂ => (z.1,r z))
        (x := (x,0)) a (analyticAt_fst.prod ar)).congr
      have ad : ContinuousAt (fun z : ℂ × ℂ => 1+c*z.2) (x,0) := by fun_prop
      filter_upwards [continuous_fst.continuousAt.eventually_ne (x := (x,0)) hx,
        ar.continuousAt.eventually_ne (show r (x,0) ≠ c by rw [r0]; exact hc.symm),
        ad.eventually_ne (y := 0) (by simp)] with z hz hrc hd
      change g z.1 (r z) = F z
      by_cases he : z.2 = 0
      · simp [F,r,he]
      · rw [eg _ _ hz hrc (div_ne_zero he hd)]
        simp only [F,ite_eq_right he,r, inv_div]
        congr 1
        field_simp
    · have h := fin x (w⁻¹+c) hx (by simp [hw])
      let l := fun z : ℂ × ℂ => (z.1,z.2⁻¹+c)
      have al : AnalyticAt ℂ l (x,w) := by unfold l; fun_prop (disch := exact hw)
      apply (AnalyticAt.comp (g := Function.uncurry f) (f := l) (x := (x,w)) h al).congr
      filter_upwards [continuous_snd.continuousAt.eventually_ne (x := (x,w)) hw] with z hz
      simp [F,l,hz,Function.uncurry]
  · intro x y hy
    simp [F,invAt,one_div,sub_ne_zero.mpr hy]

private theorem dataIV (h : Spec.rowIVResult e u) (p : Parameters) :
    Data e p u (domain e) := by
  obtain ⟨P,pr,⟨F,af,ef⟩,⟨G,ag,eg⟩,H,ah,eh⟩ := h.2 p
  exact ⟨P,F,G,H,fun z _ => ⟨af z,ag z,ah z⟩,fun x y r _ =>
    ⟨h.1 x y r,pr x y r,(ef x y r).symm,(eg x y r).symm,(eh x y r).symm⟩⟩

private theorem dataI (p : Parameters) : Data I p (invAt 0) (domain I) := by
  obtain ⟨can,F,G,H,an,eq⟩ := energyI p
  refine ⟨primitiveI,F,G,H,fun z _ => an z,fun x y r _ => ?_⟩
  have hy : y ≠ 0 := fun h => r.2.2 (congrArg some h)
  obtain ⟨a,b,c⟩ := eq x y hy
  simp only [invAt,sub_zero,one_div]
  exact ⟨(can x y hy).1,(can x y hy).2,a.symm,b.symm,c.symm⟩

private theorem dataII (p : Parameters) : Data II p (invAt 0) (domain II) := by
  obtain ⟨P,pr,⟨_,F,af,ef⟩,⟨_,G,ag,eg⟩,_,H,ah,eh⟩ := energyII.2 p
  refine ⟨P,F,G,H,fun z _ => ⟨af z,ag z,ah z⟩,fun x y r _ => ?_⟩
  have hy : y ≠ 0 := fun h => r.2.2 (congrArg some h)
  simp only [invAt,sub_zero,one_div]
  exact ⟨by rw [(energyII.1 x y).deriv]; ring,pr x y hy,(ef x y hy).symm,
    (eg x y hy).symm,(eh x y hy).symm⟩

private theorem dataVI (p : Parameters) (k : ℂ) :
    Data (VI k) p (invAt k) (domain (VI k)) := by
  obtain ⟨can,P,F,G,H,an,ef,eq⟩ := energyVI k p
  refine ⟨P,F,G,H,fun z h => an z.1 z.2 h,fun x y r _ => ?_⟩
  obtain ⟨pr,l,j⟩ := eq x y r
  exact ⟨can x y r,pr,ef x y r.1 (fun h => r.2.2 (congrArg some h)),l,j⟩

private theorem nearVI (p : Parameters) : Near VI₀ p 0 := by
  obtain ⟨can,S,P,G,H,op,mem,an,eq⟩ := energyVIZero p
  refine ⟨S,op,fun x h => (mem x h).1,P,Function.uncurry P,G,H,an,fun x y r h => ?_⟩
  obtain ⟨pr,l,j⟩ := eq x y h r
  exact ⟨can x y r,pr,rfl,l,j⟩

private theorem nearIII (p : Parameters) : Near III₀ p 0 := by
  obtain ⟨l,j,an,eq⟩ := energyIII₀ p
  refine ⟨univ,isOpen_univ,fun _ _ => trivial,fun _ _ => 0,fun _ => 0,
    Function.uncurry l,Function.uncurry j,fun z _ => an z,fun x y r _ => ?_⟩
  obtain ⟨can,pr,el,ej⟩ := eq x y r
  exact ⟨can,pr,rfl,el,ej⟩


private theorem nearV {c r : ℂ} {P l j : ℂ → ℂ → ℂ} (h : VFinite e p r P l j)
    (ne : c ≠ r) (nz : ∀ x, e.admissibleBase x → x ≠ 0) : Near e p c := by
  refine ⟨{z | z.1 ≠ 0 ∧ z.2 ≠ r},
    (isOpen_ne_fun continuous_fst continuous_const).inter
      (isOpen_ne_fun continuous_snd continuous_const),
    fun x hx => ⟨nz x hx,ne⟩,P,Function.uncurry P,Function.uncurry l,Function.uncurry j,
    fun z hz => h.2 _ _ hz.1 hz.2, fun x y reg _ => ?_⟩
  obtain ⟨can,pr,el,ej⟩ := h.1 x y reg
  exact ⟨by rw [can.deriv]; ring,pr,rfl,el,ej⟩

private theorem shiftIII {f : ℂ → ℂ → ℂ} (h : Spec.chartsIII f) :
    ∃ F : ℂ × ℂ → ℂ, (∀ z : ℂ × ℂ, z.1 ≠ 0 → AnalyticAt ℂ F z) ∧
      ∀ x y, y ≠ 1 → F (x, invAt 1 y) = f x y := by
  obtain ⟨fin,g,ag,eg⟩ := h
  exact shift fin ⟨g,ag,fun x w hx h1 h0 => eg x w hx h0 h1⟩ one_ne_zero

private theorem dataIII (p : Parameters) : Data III p (invAt 1) (domain III) := by
  let P : ℂ → ℂ → ℂ := fun _ y => -8/(y-1) - 8/(y-1)^2
  obtain ⟨l,j,hf,hg,hh,eq⟩ := energyIII p
  obtain ⟨F,af,ef⟩ := shiftIII hf
  obtain ⟨G,ag,eg⟩ := shiftIII hg
  obtain ⟨H,ah,eh⟩ := shiftIII hh
  refine ⟨P,F,G,H,fun z h => ⟨af z h.1,ag z h.1,ah z h.1⟩,fun x y r _ => ?_⟩
  have hy : y ≠ 1 := fun h => r.2.2 (congrArg some h)
  obtain ⟨can,pr,el,ej⟩ := eq x y r
  exact ⟨can,pr,(ef x y hy).symm,el.trans (eg x y hy).symm,ej.trans (eh x y hy).symm⟩

private theorem dataV (p : Parameters) : Data V p (invAt (-1)) (domain V) := by
  obtain ⟨P,l,j,fin,hf,hg,hh⟩ := (energyV p).1
  have ne : (-1 : ℂ) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  obtain ⟨F,af,ef⟩ := shift (fun x y a b => (fin.2 x y a b).1) hf ne
  obtain ⟨G,ag,eg⟩ := shift (fun x y a b => (fin.2 x y a b).2.1) hg ne
  obtain ⟨H,ah,eh⟩ := shift (fun x y a b => (fin.2 x y a b).2.2) hh ne
  refine ⟨P,F,G,H,fun z h => ⟨af z h.1,ag z h.1,ah z h.1⟩,fun x y r _ => ?_⟩
  have hy : y ≠ -1 := fun h => r.2.2 (congrArg some h)
  obtain ⟨can,pr,el,ej⟩ := fin.1 x y r
  exact ⟨by rw [can.deriv]; ring,pr,(ef x y hy).symm,el.trans (eg x y hy).symm,
    ej.trans (eh x y hy).symm⟩

theorem energyBounds : Spec.energyBounds := by
  intro e p a b γ Y K ab hk baseK maps bv ch
  cases e with
  | I => exact across (dataI p) (.inl rfl) hk baseK maps bv ch
  | II => exact across (dataII p) (.inl rfl) hk baseK maps bv ch
  | III => exact across (dataIII p) (.inl rfl) hk baseK maps bv ch
  | IV =>
    have dat : Data IV p (invAt (-1)) (domain IV) := by
      rw [show invAt (-1) = fun y => 1/(y+1) by funext y; simp [invAt]]
      exact dataIV energyIV.1 p
    exact across dat (.inl rfl) hk baseK maps bv ch
  | V => exact across (dataV p) (.inl rfl) hk baseK maps bv ch
  | VI k => exact across (dataVI p k) (.inl rfl) hk baseK maps bv ch
  | III₀ => exact tailBound (nearIII p) rfl ab hk baseK maps bv ch
  | IV₀ =>
    have dat : Near IV₀ p 0 :=
      ⟨domain IV₀,openDomain _,fun _ h => h,dataIV energyIV.2.1 p⟩
    exact tailBound dat rfl ab hk baseK maps bv ch
  | V₀ =>
    obtain ⟨P,l,j,h⟩ := (energyV p).2.1
    exact tailBound (nearV h zero_ne_one (fun _ r => r.1)) rfl ab hk baseK maps bv ch
  | V₁ =>
    obtain ⟨P,l,j,h⟩ := (energyV p).2.2
    exact tailBound (nearV h one_ne_zero (fun _ r => r.1)) rfl ab hk baseK maps bv ch
  | VI₀ => exact tailBound (nearVI p) rfl ab hk baseK maps bv ch
  | IVInf =>
    have dat : Data IVInf p (invAt 0) (domain IVInf) := by
      rw [show invAt 0 = fun y => 1/y by funext y; simp [invAt]]
      exact dataIV energyIV.2.2 p
    intro y lim
    obtain ⟨d,db,hd⟩ := mem_nhdsLT_iff_exists_Ico_subset.mp
      (inter_mem (Ico_mem_nhdsLT ab) (lim 1))
    have sub : Ico d b ⊆ Ico a b := fun _ h => (hd h).1
    refine ⟨d,sub (left_mem_Ico.mpr db),across dat (.inr rfl) hk baseK
      (maps.mono_left sub) (bv.mono sub) (restrictChain ch sub) ⟨1,one_pos,?_⟩⟩
    intro t h w hw
    rw [sub_zero]
    exact ((hd h).2 w hw).le

end JointExpansions.AN14.Painleve.EnergyRow
