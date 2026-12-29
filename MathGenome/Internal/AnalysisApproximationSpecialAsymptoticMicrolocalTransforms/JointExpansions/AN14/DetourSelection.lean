import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.DetourSelection
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.EscapeDisk
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.D02_COMPACT_DATA
import Batteries.Tactic.OpenPrivate

open Filter Metric Set Topology
open D13Unified.Ch06.HolomorphicDependence D13Unified.Ch06.HolomorphicLimits
namespace JointExpansions.AN14
noncomputable section
namespace Detour
open private moveCenter from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.GermChains

variable {γ : ℝ → ℂ} {Y : ℝ → ℂ → ℂ} {κ : ℂ} {L s r t : ℝ}

lemma localClosed (h : MerChain (Ico 0 L) γ Y) (ht : t ∈ Ico 0 L)
    {S : Set ℂ} (hs : IsClosed S) (he : ∀ᶠ z in 𝓝[≠] (γ t), Y t z ∈ S) :
    ∀ᶠ u in 𝓝[Ico 0 L] t, ∀ v, sphericalValue (Y u) (γ u) = some v → v ∈ S := by
  filter_upwards [(h.1 t ht).eventually (moveCenter he), (h.2 t ht).2,
    self_mem_nhdsWithin] with u hu eq hmem v hv
  apply hs.mem_of_tendsto ((sphericalFinite (h.2 u hmem).1).mp hv)
  exact hu.congr (eq.mono fun z hz => by rw [hz])

lemma away (h : MerChain (Ico 0 L) γ Y) (ht : t ∈ Ico 0 L)
    (hn : ¬Hit γ Y κ r t) :
    ∀ᶠ u in 𝓝[Ico 0 L] t, ¬Hit γ Y κ r u := by
  have he : ∃ b > r/4, ∀ᶠ z in 𝓝[≠] (γ t), b ≤ ‖Y t z - κ‖ := by
    cases hv : sphericalValue (Y t) (γ t) with
    | none =>
      have hp := tendsto_norm_atTop_iff_cobounded.mpr ((sphericalPole (h.2 t ht).1).mp hv)
      refine ⟨r/4+1,by linarith,?_⟩
      filter_upwards [hp.eventually (eventually_ge_atTop (r/4+1+‖κ‖))] with z hz
      linarith [norm_sub_norm_le (Y t z) κ]
    | some v =>
      obtain ⟨b,hb,hv'⟩ := exists_between (lt_of_not_ge (fun k => hn ⟨v,hv,k⟩))
      exact ⟨b,hb,((((sphericalFinite (h.2 t ht).1).mp hv).sub_const κ).norm.eventually
        (le_mem_nhds hv'))⟩
  obtain ⟨b,hb,he⟩ := he
  filter_upwards [localClosed h ht (S := {z | b ≤ ‖z-κ‖})
    (isClosed_le continuous_const (by fun_prop)) he] with u hu
  rintro ⟨v,hv,hv'⟩
  exact hb.not_ge (le_trans (hu v hv) hv')

lemma first (h : MerChain (Ico 0 L) γ Y) (hs : s ∈ Icc 0 L) (κ : ℂ) (r : ℝ) :
    ∃ x ∈ Icc s L, (x < L → Hit γ Y κ r x) ∧ ∀ t ∈ Ico s x, ¬Hit γ Y κ r t := by
  let S := insert L {u | u ∈ Ico s L ∧ Hit γ Y κ r u}
  have ne : S.Nonempty := ⟨L,Or.inl rfl⟩
  have lb : s ∈ lowerBounds S := by
    rintro u (rfl|hu)
    · exact hs.2
    · exact hu.1.1
  have bd : BddBelow S := ⟨s,lb⟩
  have lo := le_csInf ne lb
  refine ⟨sInf S,⟨lo,csInf_le bd (Or.inl rfl)⟩,?_,fun t ht hit =>
    ht.2.not_ge (csInf_le bd (Or.inr ⟨⟨ht.1,ht.2.trans_le (csInf_le bd (Or.inl rfl))⟩,hit⟩))⟩
  intro hl
  by_contra hn
  have ha := eventually_nhdsWithin_iff.mp (away h ⟨hs.1.trans lo,hl⟩ hn)
  apply (mem_closure_iff_frequently.mp (csInf_mem_closure ne bd))
  filter_upwards [ha,gt_mem_nhds hl] with u hu hul
  rintro (rfl|k)
  · exact lt_irrefl _ hul
  · exact hu ⟨hs.1.trans k.1.1,hul⟩ k.2

lemma along (hi : Isometry γ) (h : MerChain (Ico 0 L) γ Y) (ht : t ∈ Ico 0 L)
    {g : ℂ → ℂ} (eq : Y t =ᶠ[𝓝[≠] (γ t)] g)
    {u : ℝ} (hu : u ∈ Ico t L) (hg : ∀ v ∈ Icc t u, AnalyticAt ℂ g (γ v)) :
    Y u =ᶠ[𝓝[≠] (γ u)] g := by
  have sub : Icc t u ⊆ Ico 0 L := fun _ hv => ⟨ht.1.trans hv.1,hv.2.trans_lt hu.2⟩
  have hc : MerChain (Icc t u) γ (fun _ => g) :=
    ⟨hi.continuous.continuousOn,fun v hv => ⟨(hg v hv).meromorphicAt,Eventually.of_forall
      (fun _ => EventuallyEq.rfl)⟩⟩
  exact merIdentity isPreconnected_Icc (restrictChain h sub) hc (left_mem_Icc.mpr hu.1)
    eq u (right_mem_Icc.mpr hu.1)

lemma extend (hi : Isometry γ) (h : MerChain (Ico 0 L) γ Y) (ht : t ∈ Ico 0 L)
    {g : ℂ → ℂ} (eq : Y t =ᶠ[𝓝[≠] (γ t)] g)
    (hg : AnalyticOnNhd ℂ g (closedBall (γ t) (L-t))) :
    ExtendsAcross MeromorphicAt (Ico 0 L) γ Y L (γ L) := by
  have ha := hg (γ L) (by rw [mem_closedBall,hi.dist_eq,Real.dist_eq,abs_of_pos (sub_pos.mpr ht.2)])
  obtain ⟨b,hb,hg'⟩ := Metric.eventually_nhds_iff.mp ha.eventually_analyticAt
  unfold ExtendsAcross
  rw [inter_eq_self_of_subset_left (show Ico 0 L ⊆ Iio L from fun _ hu => hu.2),
    nhdsWithin_Ico_eq_nhdsLT (ht.1.trans_lt ht.2)]
  have tend := hi.continuous.continuousAt (x := L) |>.continuousWithinAt (s := Iio L)
  refine ⟨inferInstance,tend,b,hb,g,fun x hx => (hg' hx).meromorphicAt,?_⟩
  filter_upwards [Ico_mem_nhdsLT ht.2,tend (ball_mem_nhds _ hb)] with u hu hu'
  refine ⟨hu',(along hi h ht eq hu ?_).symm⟩
  intro v hv
  apply hg
  rw [mem_closedBall,hi.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hv.1)]
  exact sub_le_sub (hv.2.trans hu.2.le) le_rfl

lemma rim (hi : Isometry γ) (h : MerChain (Ico 0 L) γ Y) (ht : t ∈ Ico 0 L)
    {ρ : ℝ} (hp : 0 < ρ) (hl : t + ρ < L) (d : Disk γ Y κ r t ρ) :
    ∃ v, sphericalValue (Y (t+ρ)) (γ (t+ρ)) = some v ∧ r/2 ≤ ‖v - κ‖ := by
  obtain ⟨g,eq,hg,_,_,b⟩ := d
  have hs : γ (t+ρ) ∈ sphere (γ t) ρ := by
    rw [mem_sphere,hi.dist_eq,Real.dist_eq,add_sub_cancel_left,abs_of_pos hp]
  have e := along hi h ht eq (u := t+ρ) ⟨by linarith,hl⟩ (by
    intro v hv
    apply hg
    rw [mem_closedBall,hi.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hv.1)]
    linarith [hv.2])
  refine ⟨_,?_,b _ hs⟩
  rw [sphericalCongr e]
  have a := hg _ (sphere_subset_closedBall hs)
  exact (sphericalFinite a.meromorphicAt).mpr a.continuousAt.continuousWithinAt

lemma converge (hi : Isometry γ) (h : MerChain (Ico 0 L) γ Y)
    (hr : 0 < r) {c ρ : ℕ → ℝ} (hc : ∀ n, c n ∈ Icc 0 L)
    (hp : ∀ n, 0 ≤ ρ n) (sep : ∀ n, c n + ρ n ≤ c (n+1))
    (ha : ∀ n, c n < L → Hit γ Y κ r (c n) ∧ 0 < ρ n ∧
      c n + ρ n < L ∧ Disk γ Y κ r (c n) (ρ n)) :
    Tendsto c atTop (𝓝 L) := by
  have mono := monotone_nat_of_le_succ (f := c) fun i => (le_add_of_nonneg_right (hp i)).trans (sep i)
  have bd : BddAbove (range c) := ⟨L,by rintro _ ⟨i,rfl⟩; exact (hc i).2⟩
  let x := ⨆ n, c n
  have lim : Tendsto c atTop (𝓝 x) := tendsto_atTop_ciSup mono bd
  have le (i : ℕ) : c i ≤ x := le_ciSup bd i
  suffices x = L from this ▸ lim
  refine le_antisymm (ciSup_le fun i => (hc i).2) (le_of_not_gt ?_)
  intro hl
  have ht : x ∈ Ico 0 L := ⟨(hc 0).1.trans (le 0),hl⟩
  have act (i : ℕ) := ha i ((le i).trans_lt hl)
  have lim' : Tendsto c atTop (𝓝[Ico 0 L] x) :=
    tendsto_nhdsWithin_iff.mpr ⟨lim,Eventually.of_forall fun i => ⟨(hc i).1,(le i).trans_lt hl⟩⟩
  have hit : Hit γ Y κ r x := by
    by_contra hn
    obtain ⟨i,k⟩ := (lim'.eventually (away h ht hn)).exists
    exact k (act i).1
  obtain ⟨v,hv,hv'⟩ := hit
  have small := (((sphericalFinite (h.2 x ht).1).mp hv).sub_const κ).norm.eventually
    (ge_mem_nhds (show ‖v-κ‖ < 3*r/8 by linarith))
  have loc := localClosed h ht (S := {z | ‖z-κ‖ ≤ 3*r/8})
    (isClosed_le (by fun_prop) continuous_const) small
  have lr : Tendsto (fun n => c n + ρ n) atTop (𝓝[Ico 0 L] x) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun n =>
      ⟨add_nonneg (hc n).1 (hp n),(act n).2.2.1⟩⟩
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le lim tendsto_const_nhds
      (fun i => le_add_of_nonneg_right (hp i)) (fun i => (sep i).trans (le _))
  obtain ⟨i,k⟩ := (lr.eventually loc).exists
  obtain ⟨_,p,l,d⟩ := act i
  obtain ⟨w,hw,hw'⟩ := rim hi h ⟨(hc i).1,(le i).trans_lt hl⟩ p l d
  have : ‖w-κ‖ ≤ 3*r/8 := k w hw
  linarith

lemma select (hi : Isometry γ) (h : MerChain (Ico 0 L) γ Y)
    (hL : 0 < L) (hr : 0 < r) (hs : s ∈ Ico (L/2) L)
    (get : ∀ t ∈ Ico s L, Hit γ Y κ r t → ∃ ρ > 0, t + ρ < L ∧ Disk γ Y κ r t ρ) :
    ∃ c ρ, Selection γ Y κ L r s c ρ := by
  classical
  have sp : 0 ≤ s := (half_pos hL).le.trans hs.1
  have step (u : Icc s L) : ∃ x p : ℝ, x ∈ Icc (u:ℝ) L ∧ 0 ≤ p ∧ x+p ∈ Icc s L ∧
      (x = L → p = 0) ∧ (x < L → Hit γ Y κ r x ∧ 0 < p ∧ x+p < L ∧ Disk γ Y κ r x p) ∧
      ∀ v ∈ Ico (u:ℝ) x, ¬Hit γ Y κ r v := by
    obtain ⟨x,hx,hit,gap⟩ := first h ⟨sp.trans u.property.1,u.property.2⟩ κ r
    have lo := u.property.1.trans hx.1
    rcases hx.2.eq_or_lt with e|l
    · exact ⟨x,0,hx,le_rfl,by simpa using And.intro lo hx.2,fun _ => rfl,
        fun k => False.elim (k.ne e),gap⟩
    obtain ⟨p,hp,lp,d⟩ := get x ⟨lo,l⟩ (hit l)
    exact ⟨x,p,hx,hp.le,⟨lo.trans (le_add_of_nonneg_right hp.le),lp.le⟩,
      fun e => False.elim (l.ne e),fun _ => ⟨hit l,hp,lp,d⟩,gap⟩
  choose X P H using step
  let u : ℕ → Icc s L := Nat.rec ⟨s,le_rfl,hs.2.le⟩
    (fun _ v => ⟨X v + P v,(H v).2.2.1⟩)
  let c := X ∘ u
  let ρ := P ∘ u
  have hc (n) : c n ∈ Icc s L := ⟨(u n).property.1.trans (H (u n)).1.1,(H (u n)).1.2⟩
  have hp (n) : 0 ≤ ρ n := (H (u n)).2.1
  have sep (n) : c n + ρ n ≤ c (n+1) := (H (u (n+1))).1.1
  have act (n) := (H (u n)).2.2.2.2.1
  have mono := monotone_nat_of_le_succ (f := c) fun i => (le_add_of_nonneg_right (hp i)).trans (sep i)
  have lim := converge hi h hr (c := c) (fun n => ⟨sp.trans (hc n).1,(hc n).2⟩) hp sep act
  have b (n) : ∑ i ∈ Finset.range n, ρ i ≤ c n := by
    induction n with
    | zero => simpa using sp.trans (hc 0).1
    | succ n ih =>
      rw [Finset.sum_range_succ]
      exact (add_le_add ih le_rfl).trans (sep n)
  have bd (n) := (b n).trans (hc n).2
  refine ⟨c,ρ,hs,hc,fun n => (H (u n)).2.2.2.1,?_,(H (u 0)).2.2.2.2.2,
    fun n => (H (u (n+1))).2.2.2.2.2,fun i j hij => (sep i).trans (mono hij),
    summable_of_sum_range_le hp bd,Real.tsum_le_of_sum_range_le hp bd,lim,?_⟩
  · intro n hn
    obtain ⟨hit,p,l,d⟩ := act n hn
    change c n + ρ n < L at l
    exact ⟨hit,p,by linarith [hs.1,(hc n).1],l,d⟩
  intro t ht hn v hv
  by_contra! lt
  have hit : Hit γ Y κ r t := ⟨v,hv,lt.le⟩
  obtain ⟨n,hl⟩ := (lim.eventually (lt_mem_nhds ht.2)).exists
  induction n with
  | zero => exact (H (u 0)).2.2.2.2.2 t ⟨ht.1,hl⟩ hit
  | succ n ih =>
    by_cases e : t < c n
    · exact ih e
    have k : c n + ρ n ≤ t := le_of_not_gt fun k => hn n ⟨le_of_not_gt e,k⟩
    exact (H (u (n+1))).2.2.2.2.2 t ⟨k,hl⟩ hit

open Escape
variable {A B C : ℂ × ℂ → ℂ} {W : Set (ℂ × ℂ)}

/-- In ordinary coordinates the parameters in Escape.xy are zero and one. -/
lemma boundedSlope {a κ : ℂ} {δ : ℝ} (ho : IsOpen W)
    (hW : closedBall (a,κ) δ ⊆ W) (hA : AnalyticOnNhd ℂ A W)
    (hB : AnalyticOnNhd ℂ B W) (hC : AnalyticOnNhd ℂ C W) :
    ∃ R : ℝ, 0 < R ∧ ∀ c : ℂ, ∀ y : ℂ → ℂ, (c,y c) ∈ closedBall (a,κ) δ →
      AnalyticAt ℂ y c →
      (∀ᶠ x in 𝓝 c, HasDerivAt (deriv y)
        (A (x,y x) * (deriv y x)^2 + B (x,y x) * deriv y x + C (x,y x)) x) →
      ‖deriv y c‖ ≤ 1 → ∃ g, y =ᶠ[𝓝 c] g ∧ AnalyticOnNhd ℂ g (ball c R) := by
  let data (q : (ℂ × ℂ) × ℂ) : Data := (q.1.1,![q.1.2,q.2],![0,1])
  have hd : Continuous data := by
    unfold data
    refine continuous_fst.fst.prodMk ((continuous_pi fun i => ?_).prodMk continuous_const)
    fin_cases i <;> simp <;> fun_prop
  have hk := ((isCompact_closedBall (a,κ) δ).prod (isCompact_closedBall (0:ℂ) 1)).image hd
  obtain ⟨R,hR,N,_,hN,sol⟩ := uniformExistence (ho.preimage (by unfold xy; fun_prop))
    (hol ho hA hB hC) hk (by
      rintro _ ⟨⟨⟨c,v⟩,d⟩,hp,rfl⟩
      change xy (fieldPoint c ![v,d] ![0,1]) ∈ W
      rw [xy_fp,one_mul,zero_add]
      exact hW hp.1) isOpen_univ (fun _ _ => trivial)
  refine ⟨R,hR,?_⟩
  intro c y hc hy he hb
  obtain ⟨u,_,hu,uniq⟩ := sol (c,![y c,deriv y c],![0,1])
    (hN ⟨((c,y c),deriv y c),⟨hc,by simpa using hb⟩,rfl⟩)
  have hw : ∀ᶠ x in 𝓝 c, (x,y x) ∈ W :=
    (continuousAt_id.prodMk_nhds hy.continuousAt) (ho.mem_nhds (hW hc))
  obtain ⟨D,hD,op,mem⟩ := _root_.mem_nhds_iff.mp
    ((hy.eventually_analyticAt.and he).and hw)
  let v (x : ℂ) : State 2 := ![y x,deriv y x]
  have eq : v =ᶠ[𝓝 c] u := by
    apply uniq D v op mem rfl
    intro z hz
    obtain ⟨⟨ha,heq⟩,hwz⟩ := hD hz
    refine ⟨?_,hasDerivAt_pi.mpr ?_⟩
    · change xy (fieldPoint z (v z) ![0,1]) ∈ W
      rw [xy_fp,one_mul,zero_add]
      exact hwz
    intro i
    fin_cases i
    · exact ha.differentiableAt.hasDerivAt
    · change HasDerivAt (deriv y)
        (A (0+1*z,y z) * (deriv y z)^2 + B (0+1*z,y z) * 1 * deriv y z +
          C (0+1*z,y z) * (1:ℂ)^2) z
      simpa using heq
  refine ⟨fun x => u x 0,?_,?_⟩
  · exact eq.mono fun x hx => congrFun hx 0
  have df : DifferentiableOn ℂ (fun x => u x 0) (ball c R) :=
    fun x hx => (hasDerivAt_pi.mp (hu x hx).2 0).differentiableAt.differentiableWithinAt
  exact fun x hx => df.analyticAt (isOpen_ball.mem_nhds hx)

end Detour

open Detour in
theorem detourSelection : Specs.JointExpansions.AN14.detourSelectionType := by
  intro A B C κ L γ Y hL hi h hA hB hC hyp
  apply or_iff_not_imp_left.mpr
  intro no ε hε
  obtain ⟨U,hU,ode⟩ := hyp
  let W := {p | AnalyticAt ℂ A p} ∩ {p | AnalyticAt ℂ B p} ∩ {p | AnalyticAt ℂ C p}
  have ho : IsOpen W := ((isOpen_analyticAt ℂ A).inter (isOpen_analyticAt ℂ B)).inter
    (isOpen_analyticAt ℂ C)
  obtain ⟨δ,hδ,hsub⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem (ho.mem_nhds (show (γ L,κ) ∈ W from ⟨⟨hA,hB⟩,hC⟩)) hU)
  obtain ⟨R,hR,small⟩ := boundedSlope (A := A) (B := B) (C := C) ho
    (hsub.trans inter_subset_left) (fun _ k => k.1.1) (fun _ k => k.1.2) (fun _ k => k.2)
  obtain ⟨r,b,hr,hr',hb,big⟩ := escapeDisk hA hB hC _ (lt_min hε hδ)
  obtain ⟨hre,hrd⟩ := lt_min_iff.mp hr'
  obtain ⟨s,hs,sl⟩ := exists_between
    (max_lt (half_lt_self hL) (max_lt (sub_lt_self L hb) (sub_lt_self L (lt_min hR hδ))))
  obtain ⟨hs1,hs2,hs3⟩ := (max_lt_iff.mp hs).imp_right max_lt_iff.mp
  refine ⟨r,s,hr,hre,select hi h hL hr ⟨hs1.le,sl⟩ ?_⟩
  rintro t ht ⟨v,hv,hv'⟩
  have ht' : t ∈ Ico 0 L := ⟨((half_pos hL).trans hs1).le.trans ht.1,ht.2⟩
  have distt : dist (γ t) (γ L) = L-t := by
    rw [dist_comm,hi.dist_eq,Real.dist_eq,abs_of_pos (sub_pos.mpr ht.2)]
  have hmin : L-t < min R δ := by linarith [ht.1]
  obtain ⟨htR,htδ⟩ := lt_min_iff.mp hmin
  have htb : γ t ∈ ball (γ L) b := by
    rw [mem_ball,distt]
    linarith [ht.1]
  have hm := (h.2 t ht').1
  obtain ⟨y,hy,eq⟩ := hm.meromorphicOrderAt_nonneg_iff.mp
    ((tendsto_nhds_iff_meromorphicOrderAt_nonneg hm).mp ⟨v,(sphericalFinite hm).mp hv⟩)
  have val : v = y (γ t) := by
    rw [sphericalCongr eq] at hv
    exact tendsto_nhds_unique ((sphericalFinite hy.meromorphicAt).mp hv)
      hy.continuousAt.continuousWithinAt
  rw [val] at hv'
  have hdata : (γ t,y (γ t)) ∈ closedBall (γ L,κ) δ := by
    rw [mem_closedBall,Prod.dist_eq]
    change max (dist (γ t) (γ L)) (dist (y (γ t)) κ) ≤ δ
    rw [distt,dist_eq_norm]
    exact max_le htδ.le (by linarith)
  have he := ode t ht' y hy eq (hsub hdata).2
  by_cases hd : 1 ≤ ‖deriv y (γ t)‖
  · obtain ⟨g,e,hg,rim'⟩ := big _ htb y hy he hv' hd
    have eg := eq.trans (e.filter_mono nhdsWithin_le_nhds)
    have pos := div_pos hr (zero_lt_one.trans_le hd)
    refine ⟨_,pos,?_,g,eg,hg,by rw [← e.deriv_eq]; exact hd,by rw [e.deriv_eq],rim'⟩
    by_contra! hn
    exact no (Detour.extend hi h ht' eg (hg.mono (closedBall_subset_closedBall (by linarith))))
  · obtain ⟨g,e,hg⟩ := small _ y hdata hy he (le_of_not_ge hd)
    exact False.elim (no (Detour.extend hi h ht' (eq.trans (e.filter_mono nhdsWithin_le_nhds))
      (hg.mono (closedBall_subset_ball htR))))

end
end JointExpansions.AN14
