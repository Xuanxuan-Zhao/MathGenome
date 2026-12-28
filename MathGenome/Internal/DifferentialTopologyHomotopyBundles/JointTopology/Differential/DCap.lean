import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DOne
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Foundations.Products
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Foundations.Topology
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SCollarCompare
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DCap
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C3_1
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Calculus.Deriv.MeanValue

noncomputable section
namespace JointTopology.Cap
open HandleData GlueData SmoothManifolds ModelData Set Filter Topology
open scoped ContDiff
universe u

def connectedSum : connectedSumType.{u} := connectedSumValue

theorem join : joinType.{u} := by
  intro D h
  obtain ⟨Q⟩ := C3_1.gluing.1 D
  obtain ⟨k,S,l,r,_,_,j,b,_⟩ := C3_1.gluing.2.1 D Q
  refine ⟨Q,k,S,⟨Q.compact,?_⟩,l,r,j⟩
  rw [IsBoundaryless,b,h.1,h.2]
  simp

theorem reflection : reflectionType := by
  refine ⟨Complex.conjLIE, ?_, ?_⟩
  · intro x y
    simp [sub_eq_add_neg]
  · intro t
    simp [-Complex.ofReal_cos, -Complex.ofReal_sin]

local instance : Fact (0 < period) := ⟨by unfold period; positivity⟩

private theorem period_pos : 0 < period := Fact.out

theorem lift : liftType := by
  intro e he
  let f : C(ℝ, Circle) := ⟨fun t => e (t : Circle),
    e.continuous.comp (AddCircle.continuous_mk' period)⟩
  obtain ⟨y,_,hy⟩ := AddCircle.eq_coe_Ico (f 0)
  obtain ⟨h,⟨_,hh⟩,_⟩ := (AddCircle.isCoveringMap_coe period).existsUnique_continuousMap_lifts
    f 0 y hy
  have eq (x : ℝ) : e x = (h x : Circle) := (congrFun hh x).symm
  have localH (x : ℝ) : ContDiffAt ℝ ∞ h x ∧ 0 < deriv h x := by
    obtain ⟨g,gx,c,d,eg⟩ := he x (h x) (eq x)
    let a := h x - period/2
    have mem : Ico a (a+period) ∈ 𝓝 (h x) := by
      have := period_pos
      apply Ico_mem_nhds <;> unfold a <;> linarith
    have same : h =ᶠ[𝓝 x] g := by
      filter_upwards [eg, h.continuous.continuousAt.eventually mem,
        c.continuousAt.eventually (show Ico a (a+period) ∈ 𝓝 (g x) by rw [gx]; exact mem)]
        with t et ht gt
      exact (AddCircle.coe_eq_coe_iff_of_mem_Ico ht gt).mp ((eq t).symm.trans et)
    exact ⟨c.congr_of_eventuallyEq same, same.deriv_eq.symm ▸ d⟩
  have mono := strictMono_of_deriv_pos (f := ⇑h) fun x => (localH x).2
  refine ⟨h,⟨contDiff_iff_contDiffAt.mpr fun x => (localH x).1,fun x => (localH x).2,?_⟩,eq⟩
  intro x
  have lt := lt_add_of_pos_right x period_pos
  have hlt := mono lt
  have proj : (h (x + period) : Circle) = h x := by rw [← eq, ← eq, AddCircle.coe_add_period]
  rcases lt_trichotomy (h (x+period)) (h x + period) with l|l|l
  · exact False.elim (hlt.ne ((AddCircle.coe_eq_coe_iff_of_mem_Ico
      ⟨le_rfl,lt_add_of_pos_right (h x) period_pos⟩ ⟨hlt.le,l⟩).mp proj.symm))
  · exact l
  · obtain ⟨t,ht,et⟩ := intermediate_value_Icc lt.le h.continuous.continuousOn
      (show h x + period ∈ Icc (h x) (h (x+period)) from
        ⟨le_of_lt (lt_add_of_pos_right _ period_pos),l.le⟩)
    have tlt := mono.lt_iff_lt.mp (et.symm ▸ l : h t < h (x+period))
    have p : (t : Circle) = x := e.injective (by rw [eq,eq,et,AddCircle.coe_add_period])
    have tx := (AddCircle.coe_eq_coe_iff_of_mem_Ico ⟨ht.1,tlt⟩ ⟨le_rfl,lt⟩).mp p
    rw [tx] at et
    exact False.elim ((lt_add_of_pos_right _ period_pos).ne et)

theorem descend {h : ℝ → ℝ} (H : Lift h) :
    ∃ e : Circle ≃ₜ Circle, Positive e ∧ ∀ x : ℝ, e x = (h x : Circle) := by
  have m := strictMono_of_deriv_pos H.2.1
  have per : Function.Periodic (fun x => (h x : Circle)) period := by
    intro x
    dsimp
    rw [H.2.2,AddCircle.coe_add_period]
  let f : Circle → Circle := per.lift
  have fc : Continuous f := by
    apply (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples period)).continuous_iff.mpr
    exact (AddCircle.continuous_mk' period).comp H.1.continuous
  have zero : h period = h 0 + period := by simpa using H.2.2 0
  have inj : Function.Injective f := by
    intro a b
    obtain ⟨x,hx,rfl⟩ := AddCircle.eq_coe_Ico a
    obtain ⟨y,hy,rfl⟩ := AddCircle.eq_coe_Ico b
    intro eq
    have mem (z : ℝ) (hz : z ∈ Ico 0 period) : h z ∈ Ico (h 0) (h 0 + period) :=
      ⟨m.monotone hz.1,zero ▸ m hz.2⟩
    exact congrArg (fun t : ℝ => (t : Circle))
      (m.injective ((AddCircle.coe_eq_coe_iff_of_mem_Ico (mem x hx) (mem y hy)).mp eq))
  have surj : Function.Surjective f := by
    intro a
    let y := AddCircle.equivIco period (h 0) a
    have mem : y.val ∈ Icc (h 0) (h period) := ⟨y.property.1,by rw [zero]; exact y.property.2.le⟩
    obtain ⟨x,_,ex⟩ := intermediate_value_Icc period_pos.le H.1.continuous.continuousOn mem
    refine ⟨x,?_⟩
    change (h x : Circle) = a
    rw [ex]
    exact AddCircle.coe_equivIco
  let e := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨inj,surj⟩) fc
  refine ⟨e,?_,fun _ => rfl⟩
  intro x y eq
  change (h x : Circle) = y at eq
  refine ⟨fun t => h t + (y-h x),by ring,H.1.contDiffAt.add contDiffAt_const,
    by rw [deriv_add_const]; exact H.2.1 x,Eventually.of_forall fun t => ?_⟩
  change (h t : Circle) = ↑(h t + (y-h x))
  rw [AddCircle.coe_add,AddCircle.coe_sub,eq,sub_self,add_zero]

theorem interpolation : interpolationType := by
  intro h H
  have sm : ContDiff ℝ ∞ (fun p : ℝ × ℝ => blend h p.1 p.2) :=
    ((contDiff_const.sub contDiff_fst).mul contDiff_snd).add
      (contDiff_fst.mul (H.1.comp contDiff_snd))
  refine ⟨sm,by ext; simp [blend],by ext; simp [blend],?_⟩
  intro s hs
  have pos (x : ℝ) : 0 < deriv (blend h s) x := by
    have dh := (H.1.differentiable (by simp) x).hasDerivAt
    have d := ((hasDerivAt_id' x).const_mul (1-s)).add (dh.const_mul s)
    rw [show deriv (blend h s) x = _ from d.deriv]
    rcases hs.1.eq_or_lt with h0|hp
    · simp [← h0]
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hs.2) zero_le_one)
        (mul_pos hp (H.2.1 x))
  have L : Lift (blend h s) := by
    refine ⟨sm.comp (contDiff_const.prodMk contDiff_id),pos,?_⟩
    intro x
    unfold blend
    rw [H.2.2]
    ring
  exact ⟨L,strictMono_of_deriv_pos pos,descend L⟩

theorem collar : collarType := by
  intro h H r hr
  let χ : ℝ → ℝ := fun t => Real.smoothTransition ((r-t)/(r/2))
  have sm : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub contDiff_id).div_const _)
  have mem (t : ℝ) : χ t ∈ Icc (0:ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
  obtain ⟨c,_,_,L⟩ := interpolation h H
  refine ⟨χ,r/2,half_pos hr,half_lt_self hr,sm,mem,?_,?_,
    c.comp ((sm.comp contDiff_fst).prodMk contDiff_snd),fun t =>
      ⟨(L _ (mem t)).1,(L _ (mem t)).2.2⟩⟩
  · intro t ht
    apply Real.smoothTransition.one_of_one_le
    rw [le_div_iff₀ (half_pos hr)]
    linarith
  · intro t ht
    exact Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (half_pos hr).le)

private def Rising (f : ℝ → ℝ) (x : ℝ) := ContDiffAt ℝ ∞ f x ∧ 0 < deriv f x

private theorem Rising.congr {f g : ℝ → ℝ} {x : ℝ} (hf : Rising f x) (e : g =ᶠ[𝓝 x] f) :
    Rising g x := ⟨hf.1.congr_of_eventuallyEq e, e.deriv_eq.symm ▸ hf.2⟩

private theorem splice {a b : ℝ} {f g : ℝ → ℝ} (ab : a < b)
    (ok : ∀ x ∈ Icc a b, Rising f x ∧ Rising g x ∧ f x < g x) :
    ∃ h, (∀ x ≤ a, h =ᶠ[𝓝 x] f) ∧ (∀ x ≥ b, h =ᶠ[𝓝 x] g) ∧
      ∀ x ∈ Icc a b, Rising h x := by
  obtain ⟨u,au,ub⟩ := exists_between ab
  obtain ⟨v,uv,vb⟩ := exists_between ub
  let w := fun x => Real.smoothTransition ((x-u)/(v-u))
  have pos := sub_pos.mpr uv
  have cw : ContDiff ℝ ∞ w := Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const _)
  have mw : Monotone w := fun x y xy => Real.smoothTransition.monotone
    (div_le_div_of_nonneg_right (sub_le_sub_right xy u) pos.le)
  refine ⟨fun x => f x + w x * (g x - f x),?_,?_,?_⟩
  · intro x hx
    filter_upwards [gt_mem_nhds (hx.trans_lt au)] with t ht
    have e : w t = 0 := Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht.le) pos.le)
    simp [e]
  · intro x hx
    filter_upwards [lt_mem_nhds (vb.trans_le hx)] with t ht
    have e : w t = 1 := Real.smoothTransition.one_of_one_le
      ((one_le_div pos).mpr (sub_le_sub_right ht.le u))
    simp [e]
  · intro x hx
    obtain ⟨⟨cf,df⟩,⟨cg,dg⟩,lt⟩ := ok x hx
    refine ⟨cf.add (cw.contDiffAt.mul (cg.sub cf)),?_⟩
    have F := (cf.differentiableAt (by simp)).hasDerivAt
    have G := (cg.differentiableAt (by simp)).hasDerivAt
    have W := (cw.differentiable (by simp) x).hasDerivAt
    change 0 < deriv (f + w * (g - f)) x
    rw [(F.add (W.mul (G.sub F))).deriv]
    simp only [Pi.sub_apply]
    have w0 : 0 ≤ w x := Real.smoothTransition.nonneg _
    have w1 : w x ≤ 1 := Real.smoothTransition.le_one _
    have A := mul_nonneg (mw.deriv_nonneg (x := x)) (sub_nonneg.mpr lt.le)
    rcases w0.eq_or_lt with e|e
    · rw [← e]; linarith
    · nlinarith [mul_nonneg (sub_nonneg.mpr w1) df.le, mul_pos e dg]

private theorem bridge {a b : ℝ} {f g : ℝ → ℝ} (ab : a < b) (fg : f a < g b)
    (F : ∀ᶠ t in 𝓝 a, Rising f t) (G : ∀ᶠ t in 𝓝 b, Rising g t) :
    ∃ h, (∀ x ≤ a, h =ᶠ[𝓝 x] f) ∧ (∀ x ≥ b, h =ᶠ[𝓝 x] g) ∧
      ∀ x ∈ Icc a b, Rising h x := by
  let m := (g b - f a)/3/(b-a)
  let l : ℝ → ℝ := fun x => f a + (g b - f a)/3 + m*(x-a)
  have cl : ContDiff ℝ ∞ l := contDiff_const.add
    (contDiff_const.mul (contDiff_id.sub contDiff_const))
  have L (x) : Rising l x := by
    have d : HasDerivAt l (m*1) x :=
      (((hasDerivAt_id' x).sub_const a).const_mul m).const_add _
    refine ⟨cl.contDiffAt,?_⟩
    rw [d.deriv]
    unfold m
    have := sub_pos.mpr fg
    have := sub_pos.mpr ab
    positivity
  have la : f a < l a := by unfold l; simp; linarith
  have lb : l b < g b := by
    unfold l m
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr ab.ne')]
    linarith
  have A : ∀ᶠ x in 𝓝 a, Rising f x ∧ Rising l x ∧ f x < l x :=
    F.and ((Eventually.of_forall L).and
      (F.self_of_nhds.1.continuousAt.eventually_lt cl.continuous.continuousAt la))
  have B : ∀ᶠ x in 𝓝 b, Rising l x ∧ Rising g x ∧ l x < g x :=
    (Eventually.of_forall L).and (G.and
      (cl.continuous.continuousAt.eventually_lt G.self_of_nhds.1.continuousAt lb))
  obtain ⟨s,as',sb⟩ := exists_between ab
  obtain ⟨_,v,ha,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (A.and (gt_mem_nhds as'))
  obtain ⟨c,ac,cv⟩ := exists_between ha.2
  obtain ⟨_,cs⟩ := sub (show c ∈ Ioo _ v from ⟨ha.1.trans ac,cv⟩)
  obtain ⟨u,_,hb,sup⟩ := mem_nhds_iff_exists_Ioo_subset.mp (B.and (lt_mem_nhds sb))
  obtain ⟨d,ud,db⟩ := exists_between hb.1
  obtain ⟨_,sd⟩ := sup (show d ∈ Ioo u _ from ⟨ud,db.trans hb.2⟩)
  obtain ⟨k,kf,kl,K⟩ := splice (f := f) (g := l) ac fun x hx =>
    (sub ⟨ha.1.trans_le hx.1,hx.2.trans_lt cv⟩).1
  have cd : c < d := lt_trans cs sd
  obtain ⟨h,hk,hg,H⟩ := splice (f := k) (g := g) db (by
    intro x hx
    obtain ⟨ll,gg,lg⟩ := (sup ⟨ud.trans_le hx.1,hx.2.trans_lt hb.2⟩).1
    have e := kl x (cd.le.trans hx.1)
    exact ⟨ll.congr e,gg,e.eq_of_nhds.symm ▸ lg⟩)
  refine ⟨h,fun x hx => (hk x (hx.trans (ac.trans cd).le)).trans (kf x hx),hg,?_⟩
  intro x hx
  rcases le_total d x with dx|xd
  · exact H x ⟨dx,hx.2⟩
  apply Rising.congr _ (hk x xd)
  rcases le_total c x with cx|xc
  · exact (L x).congr (kl x cx)
  exact K x ⟨hx.1,xc⟩

private theorem chain {n : ℕ} {a b : Fin n → ℝ} {g : Fin n → ℝ → ℝ}
    (len : ∀ i, a i < b i)
    (ord : ∀ i j, i < j → b i < a j ∧ g i (b i) < g j (a j))
    (sm : ∀ i, ∀ x ∈ Icc (a i) (b i), ∀ᶠ t in 𝓝 x, Rising (g i) t)
    (s : Finset (Fin n)) {u v : ℝ} {f k : ℝ → ℝ}
    (F : ∀ᶠ t in 𝓝 u, Rising f t) (K : ∀ᶠ t in 𝓝 v, Rising k t)
    (uv : u < v) (fk : f u < k v)
    (left : ∀ i ∈ s, u < a i ∧ f u < g i (a i))
    (right : ∀ i ∈ s, b i < v ∧ g i (b i) < k v) :
    ∃ h, (∀ x ≤ u, h =ᶠ[𝓝 x] f) ∧ (∀ x ≥ v, h =ᶠ[𝓝 x] k) ∧
      (∀ x ∈ Icc u v, Rising h x) ∧
      ∀ i ∈ s, ∀ x ∈ Icc (a i) (b i), h =ᶠ[𝓝 x] g i := by
  induction s using Finset.induction_on_max generalizing v k with
  | empty =>
    obtain ⟨h,l,r,p⟩ := bridge uv fk F K
    exact ⟨h,l,r,p,by simp⟩
  | insert i s hi ih =>
    have ii : i ∈ insert i s := Finset.mem_insert_self _ _
    obtain ⟨ua,fa⟩ := left i ii
    obtain ⟨bv,bk⟩ := right i ii
    obtain ⟨w,wg,wk,W⟩ := bridge bv bk (sm i _ ⟨(len i).le,le_rfl⟩) K
    have we : w (a i) = g i (a i) := (wg _ (len i).le).eq_of_nhds
    have wa : ∀ᶠ t in 𝓝 (a i), Rising w t := by
      filter_upwards [gt_mem_nhds (len i),sm i _ ⟨le_rfl,(len i).le⟩] with t ht st
      exact st.congr (wg t ht.le)
    obtain ⟨h,hf,hw,H,hg⟩ := ih wa ua (by rwa [we])
      (fun j hj => left j (Finset.mem_insert_of_mem hj))
      (fun j hj => by rw [we]; exact ord j i (hi j hj))
    refine ⟨h,hf,fun x hx => (hw x (((len i).trans bv).le.trans hx)).trans (wk x hx),?_,?_⟩
    · intro x hx
      rcases le_total x (a i) with xa|ax
      · exact H x ⟨hx.1,xa⟩
      apply Rising.congr _ (hw x ax)
      rcases le_total (b i) x with bx|xb
      · exact W x ⟨bx,hx.2⟩
      exact (sm i x ⟨ax,xb⟩).self_of_nhds.congr (wg x xb)
    · intro j hj x hx
      rcases Finset.mem_insert.mp hj with rfl|js
      · exact (hw x hx.1).trans (wg x hx.2)
      exact hg j js x hx

private theorem repeatArc {u c : ℝ} {f : ℝ → ℝ}
    (F : ∀ x ∈ Icc u (u+period), Rising f x)
    (L : f =ᶠ[𝓝 u] fun x => x+c)
    (R : f =ᶠ[𝓝 (u+period)] fun x => x+c) :
    ∃ h, Lift h ∧ ∀ x ∈ Ico u (u+period), h =ᶠ[𝓝 x] f := by
  let m := toIcoMod period_pos u
  let h := fun x => f (m x) - m x + x
  have per (x) : h (x+period) = h x + period := by
    unfold h m
    rw [toIcoMod_add_right,add_assoc]
  have loc (x) (hx : x ∈ Ico u (u+period)) : h =ᶠ[𝓝 x] f := by
    rcases hx.1.eq_or_lt with ex|ux
    · subst x
      have tr : ContinuousAt (fun t : ℝ => t + period) u :=
        continuousAt_id.add continuousAt_const
      filter_upwards [L,tr.eventually R,gt_mem_nhds hx.2,
        tr.eventually (lt_mem_nhds hx.2)] with t lt rt top bot
      unfold h m
      rcases le_or_gt u t with xt|tx
      · rw [(toIcoMod_eq_self period_pos).mpr ⟨xt,top⟩]; ring
      · rw [← toIcoMod_add_right period_pos u t,
          (toIcoMod_eq_self period_pos).mpr ⟨bot.le, add_lt_add_left
            tx _⟩]
        rw [rt,lt]; ring
    filter_upwards [Ico_mem_nhds ux hx.2] with t ht
    unfold h m
    rw [(toIcoMod_eq_self period_pos).mpr ht]
    ring
  have globalH (x : ℝ) : Rising h x := by
    let z := toIcoDiv period_pos u x
    have mem : m x ∈ Ico u (u+period) := toIcoMod_mem_Ico _ _ _
    have mx : m x + z • period = x := toIcoMod_add_toIcoDiv_zsmul _ _ _
    have T : Function.Periodic (fun t => h t - t) period := by
      intro t; dsimp; rw [per]; ring
    have e : h = fun t => h (t - z • period) + z • period := by
      funext t
      have E := T.zsmul z (t - z • period)
      rw [sub_add_cancel] at E
      linarith
    have A : Rising h (x - z • period) := by
      rw [← eq_sub_iff_add_eq.mpr mx]
      exact (F _ (Ico_subset_Icc_self mem)).congr (loc _ mem)
    rw [e]
    have D := ((A.1.differentiableAt (by simp)).hasDerivAt.comp x
      ((hasDerivAt_id' x).sub_const (z • period))).add_const (z • period)
    refine ⟨(A.1.comp x (contDiffAt_id.sub contDiffAt_const)).add contDiffAt_const,?_⟩
    exact D.deriv.symm ▸ (by simpa using A.2 : 0 < deriv h (x - z • period) * 1)
  exact ⟨h,⟨contDiff_iff_contDiffAt.mpr fun x => (globalH x).1,fun x => (globalH x).2,per⟩,loc⟩

private theorem cut {n : ℕ} (a b : Fin n → ℝ) (h : ∀ i j, b i < a j + period) :
    ∃ u, ∀ i, u < a i ∧ b i < u + period := by
  rcases (Finset.univ : Finset (Fin n)).eq_empty_or_nonempty with he|hn
  · exact ⟨0,fun i => False.elim (by have := Finset.mem_univ i; rw [he] at this; simp at this)⟩
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image _ b hn
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image _ a hn
  obtain ⟨u,hu,uj⟩ := exists_between (sub_lt_iff_lt_add.mpr (h i j))
  exact ⟨u,fun k => ⟨uj.trans_le (hj k (Finset.mem_univ _)),
    (hi k (Finset.mem_univ _)).trans_lt (sub_lt_iff_lt_add.mp hu)⟩⟩

theorem intervals : intervalsType := by
  intro n a b g len ord cyc sm
  obtain ⟨u,hu⟩ := cut a b fun i j => (cyc i j).1
  obtain ⟨v,hv⟩ := cut (fun i => g i (a i)) (fun i => g i (b i)) fun i j => (cyc i j).2
  let f := fun x => x + (v-u)
  have F (x : ℝ) : Rising f x :=
    ⟨contDiffAt_id.add contDiffAt_const, by simp [f]⟩
  have uv := lt_add_of_pos_right u period_pos
  have fu : f u = v := by unfold f; ring
  have fp : f (u+period) = v+period := by unfold f; ring
  obtain ⟨k,l,r,p,e⟩ := chain len ord sm Finset.univ
    (Eventually.of_forall F) (Eventually.of_forall F) uv
    (by rw [fu,fp]; exact lt_add_of_pos_right _ period_pos)
    (fun i _ => ⟨(hu i).1,by rw [fu]; exact (hv i).1⟩)
    (fun i _ => ⟨(hu i).2,by rw [fp]; exact (hv i).2⟩)
  obtain ⟨h,H,E⟩ := repeatArc p (l _ le_rfl) (r _ le_rfl)
  exact ⟨h,H,fun i x hx =>
    (E x ⟨(hu i).1.le.trans hx.1,hx.2.trans_lt (hu i).2⟩).trans (e i (Finset.mem_univ _) x hx)⟩


open BoundaryOrientationData

theorem capOfBoundaryModels (W N : Body.{u} 2) (cw : CompactSpace W.X)
    (cn : CompactSpace N.X) (disks : ∃ n, Disks N n)
    (matchB : ∀ (A : Manifold 1 .euclidean (boundary W.smooth))
      (B : Manifold 1 .euclidean (boundary N.smooth)), IsNaturalBoundary W.smooth A →
        IsNaturalBoundary N.smooth B → ∃ h, IsDiffeomorphism A B h) :
    ∃ D : Input 1, D.M = W ∧ Full D ∧ (∃ n, Disks D.N n) ∧ Nonempty (Joined D) := by
  obtain ⟨A,na,L,_⟩ := DCollar.full W
  obtain ⟨B,nb,R,_⟩ := DCollar.full N
  obtain ⟨h,dh⟩ := matchB A B na nb
  have make (M : Body.{u} 2) (cm : CompactSpace M.X)
      (S : Manifold 1 .euclidean (boundary M.smooth)) (ns : IsNaturalBoundary M.smooth S) :
      IsClosedManifold S ∧ IsSmoothEmbedding S S id := by
    have cb : CompactSpace (boundary M.smooth) :=
      isCompact_iff_compactSpace.mp (isClosed_intrinsicBoundary M.smooth).isCompact
    have p := C3_1.boundaryParam (W := M) ns
    exact ⟨⟨cb,intrinsicBoundary_euclidean S⟩,(p.lift (f := id) p continuous_id).embedding⟩
  obtain ⟨ca,ia⟩ := make W cw A na
  obtain ⟨cb,ib⟩ := make N cn B nb
  let D : Input.{u} 1 := ⟨W,N,cw,cn,⟨⟨_,.euclidean,A⟩,ca⟩,⟨⟨_,.euclidean,B⟩,cb⟩,
    ⟨id,A,na,ia,by simpa using (isClopen_univ (X := boundary W.smooth))⟩,⟨id,B,nb,ib,by simpa using (isClopen_univ (X := boundary N.smooth))⟩,L,R,h,dh⟩
  have full : Full D := ⟨Subtype.range_val,Subtype.range_val⟩
  exact ⟨D,rfl,full,disks,join D full⟩

theorem capBoundaryless (W : Body.{u} 2) (cw : CompactSpace W.X)
    (hw : IsBoundaryless W.smooth) :
    ∃ D : Input 1, D.M = W ∧ Full D ∧ (∃ n, Disks D.N n) ∧ Nonempty (Joined D) := by
  let X := ULift.{u} (Fin 0 × Disk 2)
  obtain ⟨S,_,_,_⟩ := DGlue.assemble (m := 2) (a := .euclidean) (X := X) (A := ∅)
    (fun _ _ _ => False) ∅ (fun x => isEmptyElim x) (by simp) (by simp) (by simp)
  let N : Body.{u} 2 := ⟨X,.euclidean,S⟩
  apply capOfBoundaryModels W N cw (inferInstanceAs (CompactSpace X))
  · exact ⟨0,Homeomorph.ulift.symm,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  · intro A B _ _
    have : IsEmpty (boundary W.smooth) := by rw [hw]; infer_instance
    have : IsEmpty N.X := inferInstanceAs (IsEmpty X)
    exact ⟨isEmptyElim,fun x => isEmptyElim x,isEmptyElim,fun x => isEmptyElim x,
      fun x => isEmptyElim x,fun x => isEmptyElim x⟩


open private push from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DCollar
open DGlue

private theorem recoverPlot {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {m n : ℕ} {a b : ModelKind} {S : Manifold m a X} {T : Manifold n b Y} {i : X → Y}
    (e : IsEmbedding i) (hi : IsSmoothEmbedding S T i) {d : ℕ}
    {s : Set (ModelData.Euclidean d)} {g : s → X} {x : s} (h : charts T s (i ∘ g) x) :
    charts S s g x := by
  have hg : ContinuousAt g x := e.isInducing.continuousAt_iff.mpr h.1
  obtain ⟨c,hc,hy⟩ := T.smoothStructure.property.1.1 (i (g x))
  refine ⟨hg,fun b hb hx => ?_⟩
  apply push hg (i := fun y => (c (i y)).val) (h.2 c hc hy)
  exact SubmanifoldRestrictions.immersion_coordinate_recovery S T i
    hi.1 hi.2.2.1 (g x) b c hb hc hx hy

private theorem pullLocal {X Y : Type u} [TopologicalSpace Y] {i : X → Y}
    {d : ℕ} {s : Set (ModelData.Euclidean d)} {f : s → Y} {x : s}
    (hf : ContinuousAt f x) (h : range i ∈ 𝓝 (f x)) :
    ∃ g : s → X, i ∘ g =ᶠ[𝓝 x] f := by
  obtain ⟨z,_⟩ := mem_of_mem_nhds h
  have : Nonempty X := ⟨z⟩
  exact ⟨Function.invFun i ∘ f,(hf.eventually h).mono fun _ ht => Function.invFun_eq ht⟩

section
variable {D : Input.{u} 1} {h : D.A.X → D.B.X}
  {dh : IsDiffeomorphism D.A.smooth D.B.smooth h}
  (P : Joined D) (Q : Joined { D with h := h, diffeo := dh })

private theorem pastePlots (e : D.N.X → D.N.X) (he : IsSmooth D.N.smooth D.N.smooth e)
    (δ : ℝ) (pos : 0 < δ)
    (coll : ∀ a (t : Ico (0:ℝ) D.R.width), t.val < δ → e (D.R.j (D.h a,t)) = D.R.j (h a,t))
    (F : P.space.Y → Q.space.Y) (l : ∀ x, F (P.space.i x) = Q.space.i x)
    (r : ∀ y, F (P.space.j y) = Q.space.j (e y))
    {d : ℕ} {s : Set (ModelData.Euclidean d)} {f : s → P.space.Y} {x : s}
    (H : charts P.smooth s f x) : charts Q.smooth s (F ∘ f) x := by
  by_cases right : f x ∈ range P.space.j
  · by_cases left : f x ∈ range P.space.i
    · obtain ⟨a,ha⟩ := left
      obtain ⟨b,hb⟩ := right
      obtain ⟨u,ua,_⟩ := (P.space.meet a b).mp (ha.trans hb.symm)
      let z : Strip D := (u,⟨0,neg_lt_zero.mpr D.L.pos,D.R.pos⟩)
      have zf : P.space.seam z = f x := by
        rw [P.space.minus z le_rfl]
        simp only [z,neg_zero]
        change P.space.i (D.L.j (u,⟨0,le_rfl,D.L.pos⟩)) = f x
        rw [D.L.base,ua,ha]
      obtain ⟨g,eg⟩ := pullLocal H.1 (P.space.patch.isOpen_range.mem_nhds ⟨z,zf⟩)
      have gz : g x = z := P.space.patch.injective (eg.eq_of_nhds.trans zf.symm)
      have hg : stripPlots D s g x :=
        (P.seam.2 _ d s g x rfl).mpr ((chartsCongr P.smooth eg).mpr H)
      refine (chartsCongr Q.smooth (f := Q.space.seam ∘ g) ?_).mp ?_
      swap
      · exact (Q.seam.2 _ d s g x rfl).mp hg
      have ct : ContinuousAt (fun y => (g y).2.val) x :=
        continuousAt_subtype_val.comp (stripContinuous hg).snd
      filter_upwards [eg,ct.eventually (gt_mem_nhds (show (g x).2.val < δ by rw [gz]; exact pos))]
        with y ey hy
      change P.space.seam (g y) = f y at ey
      change Q.space.seam (g y) = F (f y)
      rw [← ey]
      rcases le_total (g y).2.val 0 with t|t
      · rw [P.space.minus _ t,Q.space.minus _ t,l]
      · rw [P.space.plus _ t,Q.space.plus _ t,r,coll _ _ hy]
    · have U : range P.space.j ∈ 𝓝 (f x) :=
        mem_of_superset ((openRight P.space).mem_nhds left)
          (fun y hy => (allSides P.space y).resolve_left hy)
      obtain ⟨g,eg⟩ := pullLocal H.1 U
      have hg := recoverPlot P.space.right P.right ((chartsCongr P.smooth eg).mpr H)
      have eq : Q.space.j ∘ e ∘ g =ᶠ[𝓝 x] F ∘ f :=
        EventuallyEq.trans (Eventually.of_forall fun t => (r (g t)).symm) (eg.fun_comp F)
      exact (chartsCongr Q.smooth eq).mp (smoothPlots Q.right.1 (smoothPlots he hg))
  · have U : range P.space.i ∈ 𝓝 (f x) :=
      mem_of_superset ((openLeft P.space).mem_nhds right)
        (fun y hy => (allSides P.space y).resolve_right hy)
    obtain ⟨g,eg⟩ := pullLocal H.1 U
    have hg := recoverPlot P.space.left P.left ((chartsCongr P.smooth eg).mpr H)
    have eq : Q.space.i ∘ g =ᶠ[𝓝 x] F ∘ f :=
      EventuallyEq.trans (Eventually.of_forall fun t => (l (g t)).symm) (eg.fun_comp F)
    exact (chartsCongr Q.smooth eq).mp (smoothPlots Q.left.1 hg)

private theorem pasteMap (e : D.N.X → D.N.X) (he : IsSmooth D.N.smooth D.N.smooth e)
    (δ : ℝ) (pos : 0 < δ)
    (coll : ∀ a (t : Ico (0:ℝ) D.R.width), t.val < δ →
      e (D.R.j (D.h a,t)) = D.R.j (h a,t)) :
    ∃ F : P.space.Y → Q.space.Y, Continuous F ∧
      (∀ x, F (P.space.i x) = Q.space.i x) ∧ (∀ y, F (P.space.j y) = Q.space.j (e y)) := by
  obtain ⟨F,l,r⟩ := pasteDependent P.space (F := fun _ => Q.space.Y)
    Q.space.i (Q.space.j ∘ e) (by
      intro x y eq
      obtain ⟨a,rfl,rfl⟩ := (P.space.meet x y).mp eq
      apply heq_of_eq
      apply (Q.space.meet _ _).mpr
      have E := coll a ⟨0,le_rfl,D.R.pos⟩ pos
      rw [D.R.base,D.R.base] at E
      exact ⟨a,rfl,E.symm⟩)
  refine ⟨F,P.space.quotient.continuous_iff.mpr ?_,l,r⟩
  rw [show F ∘ Sum.elim P.space.i P.space.j = Sum.elim Q.space.i (Q.space.j ∘ e)
    from funext fun x => by cases x with | inl a => exact l a | inr b => exact r b]
  exact continuous_sum_dom.mpr ⟨Q.space.left.continuous,
    Q.space.right.continuous.comp (continuous_iff_continuousAt.mpr fun x => (he x).1)⟩

/-- Transport a full gluing across a change of attaching map realized on
the second summand. Only a positive subcollar must be respected. -/
theorem compareJoined (e : D.N.X → D.N.X) (he : IsDiffeomorphism D.N.smooth D.N.smooth e)
    (δ : ℝ) (pos : 0 < δ)
    (coll : ∀ a (t : Ico (0:ℝ) D.R.width), t.val < δ →
      e (D.R.j (D.h a,t)) = D.R.j (h a,t)) :
    ∃ F, IsDiffeomorphism P.smooth Q.smooth F ∧
      (∀ x, F (P.space.i x) = Q.space.i x) ∧ (∀ y, F (P.space.j y) = Q.space.j (e y)) := by
  obtain ⟨sm,j,sj,le,re⟩ := he
  have rev : ∀ a (t : Ico (0:ℝ) D.R.width), t.val < δ →
      j (D.R.j (h a,t)) = D.R.j (D.h a,t) := by
    intro a t ht
    rw [← coll a t ht,le]
  obtain ⟨F,cf,l,r⟩ := pasteMap P Q e sm δ pos coll
  obtain ⟨G,cg,L,R⟩ := pasteMap (D := { D with h := h, diffeo := dh }) (h := D.h) (dh := D.diffeo) Q P j sj δ pos rev
  have GF : Function.LeftInverse G F := by
    intro z
    rcases allSides P.space z with ⟨x,rfl⟩|⟨y,rfl⟩
    · rw [l,L]
    · rw [r,R,le]
  have FG : Function.LeftInverse F G := by
    intro z
    rcases allSides Q.space z with ⟨x,rfl⟩|⟨y,rfl⟩
    · rw [L,l]
    · rw [R,r,re]
  have A := @pastePlots _ _ _ P Q e sm δ pos coll F l r
  have B := @pastePlots { D with h := h, diffeo := dh } D.h D.diffeo Q P j sj δ pos rev G L R
  refine ⟨F,⟨smoothOfMatches cf ?_,G,smoothOfMatches cg ?_,GF,FG⟩,l,r⟩
  · intro z d s f x _
    refine ⟨A,fun hf => ?_⟩
    simpa only [Function.comp_def,GF _] using B hf
  · intro z d s f x _
    refine ⟨B,fun hf => ?_⟩
    simpa only [Function.comp_def,FG _] using A hf

end

private theorem diffeoOpen {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {n : ℕ} {a b : ModelKind} {S : Manifold n a X} {T : Manifold n b Y}
    {f : X → Y} (hf : IsDiffeomorphism S T f) : IsOpenEmbedding f := by
  obtain ⟨hf,g,hg,l,r⟩ := hf
  let e : X ≃ₜ Y := ⟨⟨f,g,l,r⟩,continuous_iff_continuousAt.mpr fun x => (hf x).1,
    continuous_iff_continuousAt.mpr fun x => (hg x).1⟩
  exact e.isOpenEmbedding

private def reparamCollar {D : Input.{u} 1} (a : D.A.X → D.B.X)
    (ha : IsDiffeomorphism D.A.smooth D.B.smooth a)
    (e : D.N.X → D.N.X) (he : IsDiffeomorphism D.N.smooth D.N.smooth e)
    (bd : ∀ y, e y ∈ boundary D.N.smooth ↔ y ∈ boundary D.N.smooth)
    (i : D.A.X → D.N.X) (base : ∀ x, e (D.G.map (a x)) = i x) :
    Collar D.A.smooth D.N i where
  width := D.R.width
  pos := D.R.pos
  j := fun p => e (D.R.j (a p.1,p.2))
  base x := by rw [D.R.base]; exact base x
  inward p := (bd _).trans (D.R.inward _)
  product := by
    refine ⟨(diffeoOpen he).comp (D.R.product.1.comp
      ((diffeoOpen ha).prodMap IsOpenEmbedding.id)),?_⟩
    intro z d s f x _
    let g := fun y => (a (f y).1,(f y).2)
    exact (and_congr (diffeoPlots ha (Prod.fst ∘ f) x) Iff.rfl).trans
      (((D.R.product.2 _ d s g x rfl)).trans (diffeoPlots he (D.R.j ∘ g) x))

theorem compareBoundary {D : Input.{u} 1} (full : Full D) {h : D.A.X → D.B.X}
    {dh : IsDiffeomorphism D.A.smooth D.B.smooth h}
    (P : Joined D) (Q : Joined { D with h := h, diffeo := dh })
    (e : D.N.X → D.N.X) (he : IsDiffeomorphism D.N.smooth D.N.smooth e)
    (base : ∀ a, e (D.G.map (D.h a)) = D.G.map (h a)) :
    ∃ F, IsDiffeomorphism P.smooth Q.smooth F ∧ ∀ x, F (P.space.i x) = Q.space.i x := by
  have bd (y) : e y ∈ boundary D.N.smooth ↔ y ∈ boundary D.N.smooth := by
    rw [← full.2]
    obtain ⟨j,_,_,r⟩ := dh.2
    obtain ⟨k,_,_,s⟩ := D.diffeo.2
    constructor
    · rintro ⟨b,hb⟩
      refine ⟨D.h (j b),(diffeoOpen he).injective ?_⟩
      rw [base,r b,hb]
    · rintro ⟨b,rfl⟩
      exact ⟨h (k b),by rw [← base,s b]⟩
  let c := reparamCollar (D := D) D.h D.diffeo e he bd (D.G.map ∘ h) base
  have hi := C3_1.identitySmooth D.N.smooth
  let d := reparamCollar (D := D) h dh id ⟨hi,id,hi,fun _ => rfl,fun _ => rfl⟩
    (fun _ => Iff.rfl) (D.G.map ∘ h) (fun _ => rfl)
  have := D.A.closed.1
  obtain ⟨G,r,hG,_,_,pos,_,_,eq⟩ := CollarComparison.compareCollars c d univ
    isCompact_univ univ isOpen_univ (subset_univ _)
  have comp : IsDiffeomorphism D.N.smooth D.N.smooth (G ∘ e) := by
    obtain ⟨l,j,hj,lj,rj⟩ := he
    obtain ⟨m,k,hk,lk,rk⟩ := hG
    exact ⟨C3_1.compose l m,j ∘ k,C3_1.compose hk hj,
      fun x => by simp [lk _,lj _],fun x => by simp [rj _,rk _]⟩
  obtain ⟨F,hF,l,_⟩ := compareJoined P Q _ comp r pos
    (fun a t ht => eq a (mem_univ _) t t rfl ht)
  exact ⟨F,hF,l⟩

namespace Polar

def ray (x : ℝ) : ℂ := _root_.Circle.exp x

theorem ray_smooth : ContDiff ℝ ∞ ray :=
  (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp

@[simp] theorem ray_norm (x : ℝ) : ‖ray x‖ = 1 := (_root_.Circle.exp x).norm_coe

theorem ray_ne (x : ℝ) : ray x ≠ 0 := norm_pos_iff.mp (by rw [ray_norm]; norm_num)

theorem ray_add (x y : ℝ) : ray (x+y) = ray x * ray y := by
  unfold ray
  rw [_root_.Circle.exp_add]
  rfl

theorem ray_arg (z : ℂ) : (‖z‖ : ℂ) * ray z.arg = z := Complex.norm_mul_exp_arg_mul_I z

def angle (a : ℝ) (z : ℂ) := (z / ray a).arg + a

theorem angle_smooth {a : ℝ} {z : ℂ} (h : z / ray a ∈ Complex.slitPlane) :
    ContDiffAt ℝ ∞ (angle a) z := by
  have c : ContDiffAt ℝ ∞ Complex.log (z / ray a) :=
    (Complex.contDiffAt_log h).restrict_scalars ℝ
  have d : ContDiffAt ℝ ∞ (fun w => w / ray a) z := contDiffAt_id.div_const _
  have m : ContDiff ℝ ∞ Complex.imCLM := Complex.imCLM.contDiff
  have k := m.contDiffAt.comp z (c.comp z d)
  unfold angle
  simpa only [Function.comp_def,Complex.imCLM_apply,Complex.log_im] using k.add (contDiffAt_const (c := a))

theorem angle_ray (a : ℝ) : angle a ∘ ray =ᶠ[𝓝 a] id := by
  filter_upwards [Ioo_mem_nhds (sub_lt_self a Real.pi_pos) (lt_add_of_pos_right a Real.pi_pos)]
    with t ht
  change (ray t / ray a).arg + a = t
  have eq : ray t / ray a = ray (t-a) :=
    (div_eq_iff (ray_ne a)).mpr (by rw [← ray_add,sub_add_cancel])
  rw [eq,ray,_root_.Circle.arg_exp (by linarith [ht.1]) (by linarith [ht.2]),sub_add_cancel]

theorem ray_angle (a : ℝ) (z : ℂ) : (‖z‖ : ℂ) * ray (angle a z) = z := by
  have h := ray_arg (z / ray a)
  rw [norm_div,ray_norm,div_one] at h
  rw [angle,ray_add,← mul_assoc,h,div_mul_cancel₀ _ (ray_ne a)]

def spin (A : ℝ → ℝ → ℝ) (z : ℂ) := (‖z‖ : ℂ) * ray (A ‖z‖ z.arg)

@[simp] theorem spin_norm (A : ℝ → ℝ → ℝ) (z : ℂ) : ‖spin A z‖ = ‖z‖ := by
  simp [spin]

theorem spin_ray {A : ℝ → ℝ → ℝ} (p : ∀ r x, A r (x+period) = A r x + period)
    (r x : ℝ) (hr : 0 ≤ r) :
    spin A (r * ray x) = (r : ℂ) * ray (A r x) := by
  rcases hr.eq_or_lt with eq|pos
  · simp [← eq,spin]
  have per : Function.Periodic (fun t => _root_.Circle.exp (A r t)) period := by
    intro t
    dsimp
    rw [p]
    exact _root_.Circle.periodic_exp _
  have e : _root_.Circle.exp (ray x).arg = _root_.Circle.exp x :=
    _root_.Circle.exp_arg _
  obtain ⟨m,hm⟩ := _root_.Circle.exp_eq_exp.mp e
  unfold spin
  rw [norm_mul,ray_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pos,
    Complex.arg_real_mul _ pos,hm,← zsmul_eq_mul]
  exact congrArg (fun t : _root_.Circle => (r : ℂ) * t.val) (per.zsmul m x)

/-- Smoothness across the center uses the constant part of the cutoff. Away from
the center one may choose an argument branch through the point in question. -/
theorem spin_smooth {A : ℝ → ℝ → ℝ} (p : ∀ r x, A r (x+period) = A r x + period)
    (sm : ContDiff ℝ ∞ (Function.uncurry A)) (near : ∀ r < 1/2, ∀ t, A r t = t) :
    ContDiff ℝ ∞ (spin A) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases hz : z = 0
  · subst z
    apply contDiffAt_id.congr_of_eventuallyEq
    filter_upwards [continuous_norm.continuousAt.eventually
      (gt_mem_nhds (show ‖(0:ℂ)‖ < 1/2 by norm_num))] with w hw
    exact (show spin A w = w by rw [spin,near _ hw,ray_arg])
  let a := z.arg
  have H : z / ray a ∈ Complex.slitPlane := by
    rw [show z / ray a = ↑‖z‖ from (div_eq_iff (ray_ne a)).mpr (ray_arg z).symm]
    exact Complex.ofReal_mem_slitPlane.mpr (norm_pos_iff.mpr hz)
  have c : ContDiffAt ℝ ∞ (fun w : ℂ => ‖w‖) z := contDiffAt_id.norm ℝ hz
  have d := sm.contDiffAt.comp z (c.prodMk (angle_smooth H))
  apply ((Complex.ofRealCLM.contDiff.contDiffAt.comp z c).mul
    (ray_smooth.contDiffAt.comp z d)).congr_of_eventuallyEq
  exact Eventually.of_forall fun w => by
    have e := spin_ray p ‖w‖ (angle a w) (norm_nonneg _)
    rw [ray_angle] at e
    exact e

theorem bijective {h : ℝ → ℝ} (H : Lift h) : Function.Bijective h := by
  refine ⟨(strictMono_of_deriv_pos H.2.1).injective,?_⟩
  intro y
  have pos : 0 < period := Real.two_pi_pos
  have mem := toIcoMod_mem_Ico pos (h 0) y
  have eq : h period = h 0 + period := by simpa using H.2.2 0
  obtain ⟨x,_,hx⟩ := intermediate_value_Icc pos.le H.1.continuous.continuousOn
    (show toIcoMod pos (h 0) y ∈ Icc (h 0) (h period) from
      ⟨mem.1,by rw [eq]; exact mem.2.le⟩)
  have per : Function.Periodic (fun t => h t - t) period := by
    intro t; dsimp; rw [H.2.2]; ring
  let m := toIcoDiv pos (h 0) y
  refine ⟨x + m • period,?_⟩
  have E : h (x + m • period) - (x + m • period) = h x - x := per.zsmul m x
  have Y : toIcoMod pos (h 0) y + m • period = y := toIcoMod_add_toIcoDiv_zsmul _ _ _
  linarith

/-- The derivative of the map retaining the radius is triangular. Its vertical
derivative is the angular derivative, so the local inverse varies smoothly. -/
theorem inverseSmooth {A B : ℝ → ℝ → ℝ}
    (sm : ContDiff ℝ ∞ (Function.uncurry A)) (H : ∀ r, Lift (A r))
    (inv : ∀ r x, B r (A r x) = x) (rev : ∀ r x, A r (B r x) = x) :
    ContDiff ℝ ∞ (Function.uncurry B) := by
  let F := fun p : ℝ × ℝ => (p.1, A p.1 p.2)
  have cf : ContDiff ℝ ∞ F := contDiff_fst.prodMk sm
  apply contDiff_iff_contDiffAt.mpr
  rintro ⟨r,y⟩
  let x := B r y
  have ex : A r x = y := rev r y
  let L := fderiv ℝ F (r,x)
  have D : HasFDerivAt F L (r,x) := (cf.differentiable (by simp) _).hasFDerivAt
  have vert : L (0,1) = (0,deriv (A r) x) := by
    have V : HasDerivAt (fun t => (r,t)) (0,1) x :=
      (hasDerivAt_const x r).prodMk (hasDerivAt_id' x)
    exact (D.comp_hasDerivAt x V).unique
      ((hasDerivAt_const x r).prodMk (((H r).1.differentiable (by simp) x).hasDerivAt))
  have fst : (ContinuousLinearMap.fst ℝ ℝ ℝ).comp L = ContinuousLinearMap.fst ℝ ℝ ℝ :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp (r,x) D).unique
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  have inj : Function.Injective L.toLinearMap := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨a,b⟩ eq
    change L (a,b) = 0 at eq
    have ea : a = 0 := by
      have u : (L (a,b)).1 = a := DFunLike.congr_fun fst (a,b)
      rw [eq] at u
      exact u.symm
    subst a
    rw [show ((0,b) : ℝ × ℝ) = b • ((0,1) : ℝ × ℝ) by simp, map_smul,vert] at eq
    have eb : b * deriv (A r) x = 0 := congrArg Prod.snd eq
    rw [(mul_eq_zero.mp eb).resolve_right ((H r).2.1 x).ne']
    rfl
  let E := ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr inj)
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp inj))
  have de : HasFDerivAt F (E : (ℝ × ℝ) →L[ℝ] ℝ × ℝ) (r,x) := D
  have c := cf.contDiffAt (x := (r,x))
  have n : (∞ : ℕ∞ω) ≠ 0 := by simp
  rw [show (r,y) = F (r,x) from Prod.ext rfl ex.symm]
  apply (c.to_localInverse de n).snd.congr_of_eventuallyEq
  filter_upwards [(c.hasStrictFDerivAt' de n).eventually_right_inverse] with q hq
  exact (congrArg (Function.uncurry B) hq.symm).trans (inv _ _)

abbrev U := _root_.Circle
abbrev point := _root_.Circle.exp

def Regular (e : U → U) : Prop := ContDiff ℝ ∞ (fun t : ℝ => (e (point t) : ℂ))

theorem angle_at (a : ℝ) : ContDiffAt ℝ ∞ (angle a) (ray a) :=
  angle_smooth (by rw [div_self (ray_ne a)]; exact Complex.one_mem_slitPlane)

theorem liftRegular (e : U ≃ U) (he : Regular e) (hi : Regular e.symm) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ x, deriv g x ≠ 0) ∧
      ∀ x, point (g x) = e (point x) := by
  let f : C(ℝ,U) := ⟨fun x => e (point x), continuous_induced_rng.mpr he.continuous⟩
  obtain ⟨a,ha⟩ := _root_.Circle.exp_surjective (f 0)
  obtain ⟨g,⟨_,eg⟩,_⟩ := _root_.Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts f 0 a ha
  have E (x : ℝ) : point (g x) = e (point x) := congrFun eg x
  have sm (x : ℝ) : ContDiffAt ℝ ∞ g x := by
    have d : ContDiffAt ℝ ∞ (fun t => ray (g t)) x := by
      simp only [ray,show ∀ t, _root_.Circle.exp (g t) = e (point t) from E]
      exact he.contDiffAt
    exact ((angle_at (g x)).comp x d).congr_of_eventuallyEq
      ((angle_ray _).comp_tendsto g.continuous.continuousAt).symm
  refine ⟨g,contDiff_iff_contDiffAt.mpr sm,?_,E⟩
  intro x
  let w := fun t : ℝ => (e.symm (point t) : ℂ)
  have inv (t) : w (g t) = ray t := by unfold w; rw [E,e.symm_apply_apply]; rfl
  have ax : ContDiffAt ℝ ∞ (angle x) (w (g x)) := by rw [inv]; exact angle_at _
  have D := ((ax.comp (g x) (show ContDiffAt ℝ ∞ w (g x) from hi.contDiffAt)).differentiableAt
    (by simp)).hasDerivAt.comp x ((sm x).differentiableAt (by simp)).hasDerivAt
  have eq : (angle x ∘ w) ∘ g =ᶠ[𝓝 x] id := by
    simpa only [Function.comp_def,inv] using angle_ray x
  intro hz
  have d := D.unique ((hasDerivAt_id x).congr_of_eventuallyEq eq)
  rw [hz,mul_zero] at d
  exact zero_ne_one d

theorem positiveLift (e : U ≃ U) (g : ℝ → ℝ) (sm : ContDiff ℝ ∞ g)
    (pos : ∀ x, 0 < deriv g x) (eq : ∀ x, point (g x) = e (point x)) :
    ∃ h, Lift h ∧ ∀ x, point (h x) = e (point x) := by
  have ce : Continuous e := by
    apply (_root_.Circle.isCoveringMap_exp.isQuotientMap _root_.Circle.exp_surjective).continuous_iff.mpr
    rw [show e ∘ _root_.Circle.exp = _root_.Circle.exp ∘ g from funext fun x => (eq x).symm]
    exact _root_.Circle.exp.continuous.comp sm.continuous
  let t := AddCircle.homeomorphCircle'
  let p := (t.trans (Continuous.homeoOfEquivCompactToT2 (f := e) ce)).trans t.symm
  have ep (x : ℝ) : p x = (g x : Circle) := t.symm_apply_eq.mpr (eq x).symm
  have hp : Positive p := by
    intro x y hy
    rw [ep] at hy
    refine ⟨fun u => g u + (y-g x),by ring,sm.contDiffAt.add contDiffAt_const,
      by rw [deriv_add_const]; exact pos _,Eventually.of_forall fun u => ?_⟩
    rw [ep,AddCircle.coe_add,AddCircle.coe_sub,hy,sub_self,add_zero]
  obtain ⟨h,H,eh⟩ := lift p hp
  exact ⟨h,H,fun x => (congrArg t ((eh x).symm.trans (ep x))).trans (eq x)⟩

def Extends (e : U ≃ U) (F : ℂ ≃ ℂ) : Prop :=
  ContDiff ℝ ∞ F ∧ ContDiff ℝ ∞ F.symm ∧ (∀ z, ‖F z‖ = ‖z‖) ∧ ∀ z : U, F z = e z

theorem spin_inverse {A B : ℝ → ℝ → ℝ}
    (p : ∀ r x, B r (x+period) = B r x + period) (inv : ∀ r x, B r (A r x) = x) :
    Function.LeftInverse (spin B) (spin A) := by
  intro z
  unfold spin at *
  change spin B ((‖z‖ : ℂ) * ray (A ‖z‖ z.arg)) = z
  rw [spin_ray p _ _ (norm_nonneg _),inv,ray_arg]

theorem extendPositive (e : U ≃ U) (h : ℝ → ℝ) (H : Lift h)
    (eq : ∀ x, point (h x) = e (point x)) : ∃ F, Extends e F := by
  obtain ⟨χ,δ,pos,_,_,_,one,zero,sm,slices⟩ := collar h H (1/2) (by norm_num)
  let A := fun r => blend h (χ (1-r))
  have smA : ContDiff ℝ ∞ (Function.uncurry A) :=
    sm.comp ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd)
  have HA (r) : Lift (A r) := (slices (1-r)).1
  have pa (r) := (HA r).2.2
  have na (r : ℝ) (hr : r < 1/2) (t : ℝ) : A r t = t := by
    simp [A,zero (1-r) (by linarith),blend]
  let B := fun r => Function.invFun (A r)
  have l (r x) : B r (A r x) = x := Function.leftInverse_invFun (bijective (HA r)).1 x
  have k (r x) : A r (B r x) = x := Function.rightInverse_invFun (bijective (HA r)).2 x
  have pb (r x) : B r (x+period) = B r x + period := by
    apply (bijective (HA r)).1
    rw [k,pa,k]
  have nb (r : ℝ) (hr : r < 1/2) (t : ℝ) : B r t = t := (na r hr _).symm.trans (k r t)
  let F : ℂ ≃ ℂ := ⟨spin A,spin B,spin_inverse pb l,spin_inverse pa k⟩
  refine ⟨F,spin_smooth pa smA na,spin_smooth pb (inverseSmooth smA HA l k) nb,spin_norm A,?_⟩
  intro z
  change spin A z = _
  rw [spin,z.norm_coe,Complex.ofReal_one,one_mul]
  have a : A 1 z.val.arg = h z.val.arg := by simp [A,one 0 pos.le,blend]
  rw [a]
  exact congrArg Subtype.val ((eq _).trans (congrArg e (_root_.Circle.exp_arg z)))

theorem extend (e : U ≃ U) (he : Regular e) (hi : Regular e.symm) :
    ∃ F, Extends e F := by
  obtain ⟨g,sm,nz,eq⟩ := liftRegular e he hi
  by_cases H : ∀ x, 0 < deriv g x
  · obtain ⟨h,L,E⟩ := positiveLift e g sm H eq
    exact extendPositive e h L E
  push Not at H
  obtain ⟨x,hx⟩ := H
  have neg (y) : deriv g y < 0 := by
    by_contra! hy
    obtain ⟨z,hz⟩ := intermediate_value_univ x y (sm.continuous_deriv (by simp))
      (show (0:ℝ) ∈ Icc (deriv g x) (deriv g y) from ⟨hx,hy⟩)
    exact nz z hz
  let d : U ≃ U := e.trans (Equiv.inv U)
  have pos (y) : 0 < deriv (fun t => -g t) y := by rw [deriv.fun_neg]; exact neg_pos.mpr (neg y)
  have E (t) : point (-g t) = d (point t) := by
    change _root_.Circle.exp (-g t) = (e (point t))⁻¹
    rw [_root_.Circle.exp_neg,← eq]
  obtain ⟨h,L,K⟩ := positiveLift d _ sm.neg pos E
  obtain ⟨F,a,b,c,k⟩ := extendPositive d h L K
  let R := Complex.conjLIE
  refine ⟨F.trans R.toEquiv,R.contDiff.comp a,b.comp R.symm.contDiff,?_,?_⟩
  · intro z
    exact (R.norm_map _).trans (c z)
  · intro z
    change R (F z) = _
    rw [k]
    change R ((e z)⁻¹ : U) = _
    exact (_root_.Circle.coe_inv_eq_conj ((e z)⁻¹)).symm.trans (by rw [inv_inv])


open DGlue
abbrev plane := Complex.orthonormalBasisOneI.repr

def rimPoint (z : U) : Disk 2 := ⟨plane z,by rw [plane.norm_map,z.norm_coe]⟩

theorem rim_inj : Function.Injective rimPoint :=
  fun _ _ e => Subtype.ext (plane.injective (congrArg Subtype.val e))

theorem rim_surj (x : Disk 2) (hx : ‖x.val‖ = 1) : ∃ z, rimPoint z = x := by
  let z : U := ⟨plane.symm x,by change dist (plane.symm x) 0 = 1; rw [dist_zero_right,plane.symm.norm_map,hx]⟩
  exact ⟨z,Subtype.ext (plane.apply_symm_apply x)⟩

variable {n : ℕ}

structure Family (N : Body.{u} 2) (n : ℕ) where
  d : (Fin n × Disk 2) ≃ₜ N.X
  plots : ∀ i p, matchesAt (ambient Subtype.val) (charts N.smooth) (fun z : Disk 2 => d (i,z)) p
  bd : ∀ i p, d (i,p) ∈ boundary N.smooth ↔ ‖p.val‖ = 1

theorem rimEquiv {N : Body.{u} 2} {L : Closed.{u} 1} (G : Face N L)
    (fg : range G.map = boundary N.smooth) (M : Family N n) :
    ∃ w : (Fin n × U) ≃ₜ L.X, ∀ i z, G.map (w (i,z)) = M.d (i,rimPoint z) := by
  have b (x : Fin n × U) : M.d (x.1,rimPoint x.2) ∈ range G.map := by
    rw [fg,M.bd]
    exact (plane.norm_map _).trans x.2.norm_coe
  choose w hw using b
  have p := C3_1.faceParam G
  have := L.closed.1
  have := N.smooth.topologicalManifold.hausdorff
  have := L.smooth.topologicalManifold.hausdorff
  have emb := (continuous_iff_continuousAt.mpr fun x => (p.sm x).1).isClosedEmbedding p.inj
  have cw : Continuous w := by
    apply emb.isEmbedding.isInducing.continuous_iff.mpr
    rw [show G.map ∘ w = fun x => M.d (x.1,rimPoint x.2) from funext hw]
    have cp : Continuous rimPoint :=
      (plane.continuous.comp continuous_subtype_val).subtype_mk _
    exact M.d.continuous.comp (continuous_fst.prodMk (cp.comp continuous_snd))
  have inj : Function.Injective w := by
    intro x y e
    have t := M.d.injective ((hw x).symm.trans ((congrArg G.map e).trans (hw y)))
    exact Prod.ext (congrArg (fun z : Fin n × Disk 2 => z.1) t) (rim_inj (congrArg Prod.snd t))
  have surj : Function.Surjective w := by
    intro x
    obtain ⟨⟨i,y⟩,hy⟩ := M.d.surjective (G.map x)
    have hb : M.d (i,y) ∈ boundary N.smooth := by rw [hy,← fg]; exact mem_range_self _
    obtain ⟨z,rfl⟩ := rim_surj y ((M.bd _ _).mp hb)
    exact ⟨(i,z),p.inj ((hw _).trans hy)⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective w ⟨inj,surj⟩) cw,
    fun i z => hw (i,z)⟩

def SmoothRims (L : Closed.{u} 1) (w : (Fin n × U) ≃ₜ L.X) :=
  ∀ i p, matchesAt (ambient (fun z : U => plane z)) (charts L.smooth) (fun z : U => w (i,z)) p

theorem rimPlots {N : Body.{u} 2} {L : Closed.{u} 1} (G : Face N L)
    (M : Family N n) (w : (Fin n × U) ≃ₜ L.X)
    (hw : ∀ i z, G.map (w (i,z)) = M.d (i,rimPoint z)) : SmoothRims L w := by
  have p := C3_1.faceParam G
  have := L.closed.1
  have := N.smooth.topologicalManifold.hausdorff
  have emb := (continuous_iff_continuousAt.mpr fun x => (p.sm x).1).isClosedEmbedding p.inj
  intro i z k s f x _
  let g := fun a => w (i,f a)
  have E : G.map ∘ g = (fun t => M.d (i,t)) ∘ (rimPoint ∘ f) := funext fun a => hw i (f a)
  have R : charts L.smooth s g x ↔ charts N.smooth s (G.map ∘ g) x :=
    ⟨smoothPlots p.sm,recoverPlot emb.isEmbedding p.embedding⟩
  rw [E] at R
  exact (M.plots i _ k s (rimPoint ∘ f) x rfl).trans R.symm

theorem decompose (f : (Fin n × U) ≃ₜ (Fin n × U)) :
    ∃ (σ : Equiv.Perm (Fin n)) (a : Fin n → U ≃ U),
      ∀ i z, f (i,z) = (σ i,a i z) := by
  have sep (g : (Fin n × U) ≃ₜ (Fin n × U)) (i : Fin n) (x : U) :
      (g (i,x)).1 = (g (i,1)).1 := by
    have c : Continuous (fun z : U => (g (i,z)).1) :=
      (g.continuous.comp (continuous_const.prodMk continuous_id)).fst
    exact PreconnectedSpace.constant inferInstance c
  let p := fun i => (f (i,1)).1
  let q := fun i => (f.symm (i,1)).1
  have l (i : Fin n) (z : U) : f.symm (p i,(f (i,z)).2) = (i,z) := by
    unfold p; rw [← sep f i z,Prod.mk.eta,f.symm_apply_apply]
  have r (i : Fin n) (z : U) : f (q i,(f.symm (i,z)).2) = (i,z) := by
    unfold q; rw [← sep f.symm i z,Prod.mk.eta,f.apply_symm_apply]
  have lp (i) : q (p i) = i := by
    unfold q; rw [← sep f.symm _ (f (i,1)).2,l]
  have rp (i) : p (q i) = i := by
    unfold p; rw [← sep f _ (f.symm (i,1)).2,r]
  let a (i : Fin n) : U ≃ U :=
    ⟨fun z => (f (i,z)).2,fun z => (f.symm (p i,z)).2,
      fun z => congrArg Prod.snd (l i z),
      fun z => by
        have t := r (p i) z
        rw [lp] at t
        exact congrArg Prod.snd t⟩
  exact ⟨⟨p,q,lp,rp⟩,a,fun i z => Prod.ext (sep f i z) rfl⟩

theorem regularOfSmooth {L : Closed.{u} 1} {w : (Fin n × U) ≃ₜ L.X}
    (hw : SmoothRims L w) {f : L.X → L.X} (hf : IsSmooth L.smooth L.smooth f)
    {i j : Fin n} {e : U → U} (he : ∀ z, f (w (i,z)) = w (j,e z)) : Regular e := by
  let s : Set (ModelData.Euclidean 1) := univ
  let p : s → U := fun x => point (x.val 0)
  let b : ℝ → ModelData.Euclidean 1 := fun t _ => t
  let u : ℝ → s := fun t => ⟨b t,mem_univ _⟩
  apply contDiff_iff_contDiffAt.mpr
  intro t
  have P : ambient (fun z : U => plane z) s p (u t) :=
    ⟨univ,isOpen_univ,mem_univ _,fun y => plane (ray (y 0)),
      (plane.contDiff.comp (ray_smooth.comp (contDiff_apply ℝ (fun _ : Fin 1 => ℝ) 0))).contDiffOn,.rfl⟩
  have T := smoothPlots hf ((hw i _ _ _ p (u t) rfl).mp P)
  have E : f ∘ ((fun z => w (i,z)) ∘ p) = (fun z => w (j,z)) ∘ (e ∘ p) :=
    funext fun x => he (p x)
  rw [E] at T
  obtain ⟨V,hV,hv,G,cG,eq⟩ := (hw j _ _ _ (e ∘ p) (u t) rfl).mpr T
  have cb : ContDiff ℝ ∞ b := contDiff_pi.mpr fun _ => contDiff_id
  have cu : Continuous u := cb.continuous.subtype_mk _
  apply (plane.symm.contDiff.contDiffAt.comp t
    ((cG.contDiffAt (hV.mem_nhds hv)).comp t cb.contDiffAt)).congr_of_eventuallyEq
  filter_upwards [cu.continuousAt.eventually eq] with y hy
  change (e (point y) : ℂ) = plane.symm (G (b y))
  rw [show G (b y) = plane (e (point y)) from hy,plane.symm_apply_apply]

variable {N : Body.{u} 2}

def OnSheets (M : Family N n) (f : N.X → N.X) :=
  ∀ i, ∃ (j : Fin n) (T : V 2 → V 2), ContDiff ℝ ∞ T ∧
    ∀ z, ∃ w : Disk 2, w.val = T z.val ∧ f (M.d (i,z)) = M.d (j,w)

theorem sheetLocal {M : Family N n} {f : N.X → N.X} (h : OnSheets M f)
    {Z : Type*} [TopologicalSpace Z] {p : Z → N.X} {x : Z} (hp : ContinuousAt p x) :
    ∃ (i j : Fin n) (T : V 2 → V 2) (g k : Z → Disk 2), ContDiff ℝ ∞ T ∧
      (∀ y, (k y).val = T (g y).val) ∧ (fun y => M.d (i,g y)) =ᶠ[𝓝 x] p ∧
      (fun y => M.d (j,k y)) =ᶠ[𝓝 x] f ∘ p ∧ ContinuousAt k x := by
  let q := M.d.symm ∘ p
  have cq : ContinuousAt q x := M.d.symm.continuous.continuousAt.comp hp
  let i := (q x).1
  obtain ⟨j,T,ct,A⟩ := h i
  choose k hk using fun y => A (q y).2
  have ev : (fun y => M.d (i,(q y).2)) =ᶠ[𝓝 x] p := by
    filter_upwards [cq.fst.eventually (isOpen_discrete {i} |>.mem_nhds (show (q x).1 ∈ {i} from rfl))]
      with y hy
    rw [← show (q y).1 = i from hy,Prod.mk.eta]
    exact M.d.apply_symm_apply _
  refine ⟨i,j,T,fun y => (q y).2,k,ct,fun y => (hk y).1,ev,?_,?_⟩
  · exact EventuallyEq.trans (Eventually.of_forall fun y => (hk y).2.symm) (ev.fun_comp f)
  · apply IsInducing.subtypeVal.continuousAt_iff.mpr
    exact (ct.continuous.continuousAt.comp
      (continuousAt_subtype_val.comp cq.snd)).congr (Eventually.of_forall fun y => (hk y).1.symm)

theorem sheetContinuous {M : Family N n} {f : N.X → N.X} (h : OnSheets M f) : Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨_,j,_,_,k,_,_,_,e,c⟩ := sheetLocal h (continuousAt_id (x := x))
  exact (M.d.continuous.continuousAt.comp (continuousAt_const.prodMk_nhds c)).congr e

theorem sheetPlots {M : Family N n} {f : N.X → N.X} (h : OnSheets M f)
    {d : ℕ} {s : Set (ModelData.Euclidean d)} {p : s → N.X} {x : s}
    (hp : charts N.smooth s p x) : charts N.smooth s (f ∘ p) x := by
  obtain ⟨i,j,T,g,k,c,eq,eg,ek,_⟩ := sheetLocal h hp.1
  have P := (M.plots i _ d s g x rfl).mpr ((chartsCongr N.smooth eg).mpr hp)
  obtain ⟨U,ho,hx,G,cG,H⟩ := P
  apply (chartsCongr N.smooth ek).mp
  apply (M.plots j _ d s k x rfl).mp
  exact ⟨U,ho,hx,T ∘ G,c.comp_contDiffOn cG,
    (H.fun_comp T).trans (Eventually.of_forall fun y => (eq y).symm)⟩

theorem sheetSmooth {M : Family N n} {f g : N.X → N.X}
    (h : OnSheets M f) (k : OnSheets M g) (l : Function.LeftInverse g f) :
    IsSmooth N.smooth N.smooth f := by
  apply smoothOfMatches (sheetContinuous h)
  intro _ d s p x _
  refine ⟨sheetPlots h,fun e => ?_⟩
  simpa only [Function.comp_def,l _] using sheetPlots k e

def diskFn (F : ℂ → ℂ) (h : ∀ z, ‖F z‖ = ‖z‖) (z : Disk 2) : Disk 2 :=
  ⟨plane (F (plane.symm z)),by rw [plane.norm_map,h,plane.symm.norm_map]; exact z.property⟩

def permute (M : Family N n) (σ : Equiv.Perm (Fin n))
    (F : Fin n → ℂ → ℂ) (norm : ∀ i z, ‖F i z‖ = ‖z‖) (x : N.X) :=
  M.d (σ (M.d.symm x).1,diskFn _ (norm (M.d.symm x).1) (M.d.symm x).2)

theorem permute_eq (M : Family N n) (σ : Equiv.Perm (Fin n))
    (F : Fin n → ℂ → ℂ) (norm : ∀ i z, ‖F i z‖ = ‖z‖) (i : Fin n) (z : Disk 2) :
    permute M σ F norm (M.d (i,z)) = M.d (σ i,diskFn _ (norm i) z) := by
  simp [permute]

theorem permuteSheets (M : Family N n) (σ : Equiv.Perm (Fin n))
    (F : Fin n → ℂ → ℂ) (norm : ∀ i z, ‖F i z‖ = ‖z‖) (sm : ∀ i, ContDiff ℝ ∞ (F i)) :
    OnSheets M (permute M σ F norm) := fun i =>
  ⟨σ i,_,plane.contDiff.comp ((sm i).comp plane.symm.contDiff),
    fun z => ⟨_,rfl,permute_eq M σ F norm i z⟩⟩

theorem diskExtension {L : Closed.{u} 1} (G : Face N L)
    (full : range G.map = boundary N.smooth) (M : Family N n)
    (f : L.X → L.X) (hf : IsDiffeomorphism L.smooth L.smooth f) :
    ∃ e, IsDiffeomorphism N.smooth N.smooth e ∧ ∀ a, e (G.map a) = G.map (f a) := by
  obtain ⟨w,hw⟩ := rimEquiv G full M
  have sw := rimPlots G M w hw
  obtain ⟨s,g,t,l,r⟩ := hf
  let b : L.X ≃ₜ L.X := ⟨⟨f,g,l,r⟩,continuous_iff_continuousAt.mpr fun x => (s x).1,
    continuous_iff_continuousAt.mpr fun x => (t x).1⟩
  obtain ⟨σ,a,ha⟩ := decompose ((w.trans b).trans w.symm)
  have eq (i z) : f (w (i,z)) = w (σ i,a i z) := w.symm_apply_eq.mp (ha i z)
  have rev (i z) : g (w (σ i,z)) = w (i,(a i).symm z) := by
    have e := eq i ((a i).symm z)
    rw [Equiv.apply_symm_apply] at e
    rw [← e,l _]
  choose F H using fun i => extend (a i)
    (regularOfSmooth sw s (eq i)) (regularOfSmooth sw t (rev i))
  have c (i) := (H i).2.2.1
  have d (j : Fin n) (z : ℂ) : ‖(F (σ.symm j)).symm z‖ = ‖z‖ := by
    rw [← c (σ.symm j) ((F (σ.symm j)).symm z),Equiv.apply_symm_apply]
  let E := permute M σ (fun i => F i) c
  let J := permute M σ.symm (fun j => (F (σ.symm j)).symm) d
  have hE : OnSheets M E := permuteSheets _ _ _ _ fun i => (H i).1
  have hJ : OnSheets M J := permuteSheets _ _ _ _ fun j => (H (σ.symm j)).2.1
  have jl : Function.LeftInverse J E := by
    intro x
    obtain ⟨⟨i,z⟩,rfl⟩ := M.d.surjective x
    unfold E J
    rw [permute_eq,permute_eq]
    apply congrArg M.d
    exact Prod.ext (σ.symm_apply_apply _) (Subtype.ext (by simp only [diskFn,Equiv.symm_apply_apply,plane.symm_apply_apply,plane.apply_symm_apply]))
  have el : Function.LeftInverse E J := by
    intro x
    obtain ⟨⟨i,z⟩,rfl⟩ := M.d.surjective x
    unfold E J
    rw [permute_eq,permute_eq]
    apply congrArg M.d
    exact Prod.ext (σ.apply_symm_apply _) (Subtype.ext (by simp only [diskFn,Equiv.apply_symm_apply,plane.symm_apply_apply,plane.apply_symm_apply]))
  refine ⟨E,⟨sheetSmooth hE hJ jl,J,sheetSmooth hJ hE el,jl,el⟩,?_⟩
  intro y
  obtain ⟨⟨i,z⟩,rfl⟩ := w.surjective y
  unfold E
  rw [eq,hw,hw,permute_eq]
  apply congrArg (fun p => M.d (σ i,p))
  apply Subtype.ext
  change plane (F i (plane.symm (plane z))) = plane (a i z)
  rw [plane.symm_apply_apply,(H i).2.2.2]

end Polar
end JointTopology.Cap
namespace JointTopology.Cap
open HandleData GlueData SmoothManifolds ModelData Set Filter Topology
universe u
/-- Holding the collars fixed, any two attaching diffeomorphisms give
diffeomorphic capped surfaces. -/
theorem independence : independenceType.{u} := by
  intro D full disks h dh P Q
  obtain ⟨n,d,t,b⟩ := disks
  obtain ⟨s,g,k,l,r⟩ := D.diffeo
  have comp : IsDiffeomorphism D.B.smooth D.B.smooth (h ∘ g) := by
    obtain ⟨a,j,m,L,R⟩ := dh
    exact ⟨C3_1.compose k a,D.h ∘ j,C3_1.compose m s,
      fun x => by simp [L _,r _],fun x => by simp [l _,R _]⟩
  obtain ⟨e,he,base⟩ := Polar.diskExtension D.G full.2 (n := n) ⟨d,t,b⟩ _ comp
  obtain ⟨F,hF,_⟩ := compareBoundary full P Q e he (fun a => by rw [base,Function.comp_apply,l _])
  exact ⟨F,hF⟩
end JointTopology.Cap

namespace JointTopology.Cap.DiskAtlas
open HandleData GlueData SmoothManifolds ModelData Set Filter Topology DGlue Polar
open scoped ContDiff
universe u

abbrev Vec := ModelData.Euclidean 2
abbrev Half := ModelData.ModelSpace 2 .halfSpace

def pack (w : ℂ) : Vec := ![w.im,w.re]
def unpack (v : Vec) : ℂ := v 1 + v 0 * Complex.I
@[simp] theorem unpack_pack (w) : unpack (pack w) = w := Complex.re_add_im w
@[simp] theorem pack_unpack (v) : pack (unpack v) = v := by
  funext i; fin_cases i <;> simp [pack,unpack]
theorem packSm : ContDiff ℝ ∞ pack := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact Complex.imCLM.contDiff
  · exact Complex.reCLM.contDiff
theorem unpackSm : ContDiff ℝ ∞ unpack := by
  have h (i : Fin 2) : ContDiff ℝ ∞ (fun v : Vec => (v i : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ (fun _ : Fin 2 => ℝ) i)
  exact (h 1).add ((h 0).mul contDiff_const)

/-- Cayley charts with pole c on the unit circle and target the right half-plane. -/
def cay (c z : ℂ) := (c+z)/(c-z)
def undo (c w : ℂ) := c*((w-1)/(w+1))

theorem undo_cay {c z : ℂ} (hc : ‖c‖ = 1) (hz : z ≠ c) : undo c (cay c z) = z := by
  have c0 : c ≠ 0 := norm_pos_iff.mp (by rw [hc]; norm_num)
  have h := sub_ne_zero.mpr hz.symm
  have add : cay c z + 1 ≠ 0 := by
    unfold cay
    intro e
    field_simp at e
    apply c0
    linear_combination (norm := ring) e / 2
  unfold undo
  rw [← mul_div_assoc,div_eq_iff add]
  unfold cay
  field_simp
  ring

theorem undo_ne {c w : ℂ} (hc : ‖c‖ = 1) (h : w+1 ≠ 0) : undo c w ≠ c := by
  have c0 : c ≠ 0 := norm_pos_iff.mp (by rw [hc]; norm_num)
  intro e
  have E := (div_eq_iff h).mp ((mul_eq_left₀ c0).mp e)
  have : (-1 : ℂ) = 1 := by linear_combination E
  norm_num at this

theorem cay_undo {c w : ℂ} (hc : ‖c‖ = 1) (h : w+1 ≠ 0) : cay c (undo c w) = w := by
  rw [cay,div_eq_iff (sub_ne_zero.mpr (undo_ne hc h).symm)]
  unfold undo
  field_simp
  ring

theorem bounds {c w : ℂ} (hc : ‖c‖ = 1) (h : w+1 ≠ 0) :
    (‖undo c w‖ ≤ 1 ↔ 0 ≤ w.re) ∧ (‖undo c w‖ = 1 ↔ w.re = 0) := by
  have d : ‖w+1‖ ^ 2 = ‖w-1‖ ^ 2 + 4*w.re := by
    simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.add_re,Complex.add_im,
      Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im]
    ring
  have pos := norm_pos_iff.mpr h
  rw [undo,norm_mul,hc,one_mul,norm_div,div_le_iff₀ pos,div_eq_iff pos.ne',one_mul]
  have := norm_nonneg (w-1)
  constructor <;> constructor <;> intro H <;> nlinarith

theorem cay_bounds {c z : ℂ} (hc : ‖c‖ = 1) (hz : z ≠ c) :
    (‖z‖ ≤ 1 ↔ 0 ≤ (cay c z).re) ∧ (‖z‖ = 1 ↔ (cay c z).re = 0) := by
  have h : cay c z + 1 ≠ 0 := by
    unfold cay
    have := sub_ne_zero.mpr hz.symm
    intro e
    field_simp at e
    have c0 : c ≠ 0 := norm_pos_iff.mp (by rw [hc]; norm_num)
    apply c0
    linear_combination (norm := ring) e / 2
  simpa only [undo_cay hc hz] using bounds hc h

theorem nz (v : Half) : unpack v.val + 1 ≠ 0 := by
  intro e
  have t := congrArg Complex.re e
  simp [unpack] at t
  have h : 0 ≤ v.val 1 := v.property
  linarith

theorem caySm (c : ℂ) {z : ℂ} (h : z ≠ c) : ContDiffAt ℝ ∞ (cay c) z :=
  ContDiffAt.restrict_scalars ℝ (show ContDiffAt ℂ ∞ (cay c) z from
    ((contDiffAt_const (c := c)).add contDiffAt_id).div (contDiffAt_const.sub contDiffAt_id)
      (sub_ne_zero.mpr h.symm))

theorem undoSm (c : ℂ) {w : ℂ} (h : w+1 ≠ 0) : ContDiffAt ℝ ∞ (undo c) w :=
  ContDiffAt.restrict_scalars ℝ (show ContDiffAt ℂ ∞ (undo c) w from
    contDiffAt_const.mul ((contDiffAt_id.sub (contDiffAt_const (c := (1:ℂ)))).div
      (contDiffAt_id.add contDiffAt_const) h))

abbrev X (n : ℕ) := ULift.{u} (Fin n × Disk 2)
variable {n : ℕ}

def readZ (x : X.{u} n) : ℂ := plane.symm x.down.2
theorem readCont : Continuous (readZ.{u} (n := n)) :=
  plane.symm.continuous.comp (continuous_subtype_val.comp (continuous_snd.comp continuous_uliftDown))

theorem readBound (x : X.{u} n) : ‖readZ x‖ ≤ 1 :=
  (plane.symm.norm_map _).le.trans x.down.2.property

variable (i : Fin n) (c : U)

def coords (x : X.{u} n) : Half := ⟨pack (cay c (readZ x)),by
  change 0 ≤ (cay c (readZ x)).re
  by_cases h : readZ x = c.val
  · simp [h,cay]
  exact (cay_bounds c.norm_coe h).1.mp (readBound x)⟩

def back (v : Half) : X.{u} n :=
  ULift.up (i,⟨plane (undo c (unpack v.val)),by
    rw [plane.norm_map]
    apply (bounds c.norm_coe (nz v)).1.mpr
    simpa [unpack] using (show 0 ≤ v.val 1 from v.property)⟩)

theorem read_back (v : Half) : readZ (back.{u} i c v) = undo c (unpack v.val) :=
  plane.symm_apply_apply _

theorem back_coords (x : X.{u} n) (h : x.down.1 = i) (e : readZ x ≠ c) :
    back i c (coords c x) = x := by
  apply ULift.ext
  refine Prod.ext h.symm (Subtype.ext ?_)
  change plane (undo c (unpack (pack (cay c (readZ x))))) = x.down.2.val
  rw [unpack_pack,undo_cay c.norm_coe e]
  exact plane.apply_symm_apply _

def chart : ModelData.ModelChart 2 .halfSpace (X.{u} n) where
  source := {x | x.down.1 = i} ∩ {x | readZ x ≠ c}
  target := univ
  toFun := coords c
  invFun := back i c
  map_source' := fun _ _ => mem_univ _
  map_target' := fun v _ => ⟨rfl,by
    change readZ (back i c v) ≠ c
    rw [read_back]
    exact undo_ne c.norm_coe (nz v)⟩
  left_inv' := fun x h => back_coords i c x h.1 h.2
  right_inv' := by
    intro v _
    apply Subtype.ext
    change pack (cay c (readZ (back.{u} i c v))) = v.val
    rw [read_back,cay_undo c.norm_coe (nz v),pack_unpack]
  open_source :=
    ((isOpen_discrete {i}).preimage (continuous_fst.comp continuous_uliftDown)).inter
      (isOpen_ne_fun readCont continuous_const)
  open_target := isOpen_univ
  continuousOn_toFun := by
    intro x hx
    apply ContinuousAt.continuousWithinAt
    apply IsInducing.subtypeVal.continuousAt_iff.mpr
    exact packSm.continuous.continuousAt.comp
      ((caySm c hx.2).continuousAt.comp readCont.continuousAt)
  continuousOn_invFun := by
    intro v _
    apply ContinuousAt.continuousWithinAt
    have ct : ContinuousAt (fun z : Half => unpack z.val) v :=
      (unpackSm.continuous.comp continuous_subtype_val).continuousAt
    have hu : ContinuousAt (fun z : Half => undo c (unpack z.val)) v :=
      ContinuousAt.comp (f := fun z : Half => unpack z.val) (undoSm c (nz v)).continuousAt ct
    have hk : ContinuousAt (fun z => (back.{u} i c z).down.2) v :=
      IsInducing.subtypeVal.continuousAt_iff.mpr (plane.continuous.continuousAt.comp hu)
    exact continuous_uliftUp.continuousAt.comp (continuousAt_const.prodMk_nhds hk)

end JointTopology.Cap.DiskAtlas

namespace JointTopology.Cap.DiskAtlas
open HandleData GlueData SmoothManifolds ModelData Set Filter Topology DGlue Polar
open scoped ContDiff
universe u

theorem post {Y : Type u} {E B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {d : ℕ} {s : Set (ModelData.Euclidean d)}
    {f : s → Y} {x : s} {i : Y → E} {j : Y → B} (h : ambient i s f x)
    {T : E → B} {U : Set E} (o : IsOpen U) (m : i (f x) ∈ U) (t : ContDiffOn ℝ ∞ T U)
    (e : ∀ᶠ y in 𝓝 x, T (i (f y)) = j (f y)) : ambient j s f x := by
  obtain ⟨W,w,hx,F,c,ef⟩ := h
  refine ⟨W ∩ F ⁻¹' U,c.continuousOn.isOpen_inter_preimage w o,
    ⟨hx,show F x.val ∈ U from ef.eq_of_nhds.symm ▸ m⟩,T ∘ F,t.comp_inter c,?_⟩
  exact (ef.fun_comp T).trans e

def plots (n : ℕ) : Plots (X.{u} n) := fun s f x =>
  ContinuousAt f x ∧ ambient readZ s f x

variable {n : ℕ}

theorem tests (i : Fin n) (c : U) : Tests (plots.{u} n) (chart i c) := by
  intro k s f x hx
  change ContinuousAt f x ∧ ambient readZ s f x ↔
    ContinuousAt f x ∧ ambient (fun y => pack (cay c (readZ y))) s f x
  refine and_congr_right fun hf => ⟨fun h => ?_,fun h => ?_⟩
  · exact post h (isOpen_ne_fun continuous_id continuous_const) hx.2
      (T := pack ∘ cay c)
      (fun z hz => (packSm.contDiffAt.comp z (caySm c hz)).contDiffWithinAt)
      (Eventually.of_forall fun _ => rfl)
  · apply post h (T := undo c ∘ unpack) (U := {v | unpack v + 1 ≠ 0})
      (isOpen_ne_fun (unpackSm.continuous.add continuous_const) continuous_const)
      (nz (coords c (f x))) (fun v hv =>
        ((undoSm c hv).comp v unpackSm.contDiffAt).contDiffWithinAt)
    filter_upwards [hf.eventually ((chart i c).open_source.eventually_mem hx)] with y hy
    exact (congrArg (undo c.val) (unpack_pack _)).trans (undo_cay c.norm_coe hy.2)

theorem transition {Y : Type u} [TopologicalSpace Y] {P : Plots Y}
    {c d : ModelData.ModelChart 2 .halfSpace Y} (hc : Tests P c) (hd : Tests P d)
    {x : Y} (hx : x ∈ c.source) (hy : x ∈ d.source) :
    MapData.ChartContDiffAt (⊤ : ℕ∞) c d id x := by
  have h : P (ModelData.modelSet 2 .halfSpace) c.symm (c x) := by
    apply (hc _ _ _ (c.map_target (c.map_source hx))).mpr
    exact ⟨c.symm.continuousAt (c.map_source hx),univ,isOpen_univ,mem_univ _,id,
      contDiff_id.contDiffOn,(c.open_target.eventually_mem (c.map_source hx)).mono
        fun _ hw => congrArg Subtype.val (c.right_inv hw).symm⟩
  obtain ⟨V,o,v,F,cF,e⟩ := ((hd _ _ _ (by rw [c.left_inv hx]; exact hy)).mp h).2
  refine ⟨V,o,v,F,cF,?_⟩
  filter_upwards [(c.continuousAt hx).eventually e,c.open_source.eventually_mem hx] with y ey hy'
  exact ey.trans (congrArg (fun p => (d p).val) (c.left_inv hy'))

/-- A finite disjoint union of closed unit disks with ambient smooth plots. -/
theorem diskBody (n : ℕ) : ∃ N : Body.{u} 2, CompactSpace N.X ∧ Nonempty (Family N n) := by
  let A : Set (ModelData.ModelChart 2 .halfSpace (X.{u} n)) :=
    {d | ∃ i c, d = chart i c}
  let B : Set (X.{u} n) := {x | ‖readZ x‖ = 1}
  have cover : AtlasData.IsAtlas A := by
    intro x
    have ex : ∃ c : U, readZ x ≠ c := by
      by_cases h : readZ x = 1
      · exact ⟨-1,by rw [h]; change (1:ℂ) ≠ -1; norm_num⟩
      exact ⟨1,h⟩
    obtain ⟨c,h⟩ := ex
    exact ⟨chart x.down.1 c,⟨_,_,rfl⟩,rfl,h⟩
  have ts : ∀ d ∈ A, Tests (plots n) d := by
    rintro _ ⟨i,c,rfl⟩
    exact tests i c
  have mark : ∀ d ∈ A, ∀ x ∈ d.source, x ∈ B ↔
      (d x).val ∈ BoundaryData.modelFace 2 .halfSpace := by
    rintro _ ⟨i,c,rfl⟩ x hx
    exact (cay_bounds c.norm_coe hx.2).2
  have : SecondCountableTopology (X.{u} n) := Homeomorph.ulift.isEmbedding.secondCountableTopology
  obtain ⟨S,_,bd,t⟩ := assemble (plots n) B cover ts mark
    (fun _ h _ k _ _ hx hy => transition (ts _ h) (ts _ k) hx hy)
  let N : Body.{u} 2 := ⟨_,.halfSpace,S⟩
  have : CompactSpace (Disk 2) :=
    isCompact_iff_compactSpace.mp (by
      have k := isCompact_closedBall (0 : V 2) 1
      simp only [Metric.closedBall,dist_zero_right] at k
      exact k)
  refine ⟨N,inferInstanceAs (CompactSpace (X.{u} n)),⟨Homeomorph.ulift.symm,?_,?_⟩⟩
  · intro i _ d s p x _
    change ambient Subtype.val s p x ↔ charts S s (fun y => ULift.up (i,p y)) x
    rw [t]
    constructor
    · intro a
      obtain ⟨W,o,m,G,c,e⟩ := a
      have cp : ContinuousAt p x := IsInducing.subtypeVal.continuousAt_iff.mpr
        (((c.contDiffAt (o.mem_nhds m)).continuousAt.comp continuousAt_subtype_val).congr e)
      exact ⟨continuous_uliftUp.continuousAt.comp (continuousAt_const.prodMk_nhds cp),
        W,o,m,plane.symm ∘ G,plane.symm.contDiff.comp_contDiffOn c,e.fun_comp plane.symm⟩
    · rintro ⟨_,W,o,m,G,c,e⟩
      exact ⟨W,o,m,plane ∘ G,plane.contDiff.comp_contDiffOn c,
        (e.fun_comp plane).trans (Eventually.of_forall fun y => plane.apply_symm_apply _)⟩
  · intro i p
    change ULift.up (i,p) ∈ boundary S ↔ _
    rw [bd]
    exact iff_of_eq (congrArg (· = (1:ℝ)) (plane.symm.norm_map p.val))

end JointTopology.Cap.DiskAtlas

namespace JointTopology.Cap.Rims
open HandleData GlueData SmoothManifolds ModelData Set Filter Topology DGlue Polar DiskAtlas
open scoped ContDiff
universe u
abbrev Line := ModelData.Euclidean 1
abbrev space := ModelData.ModelSpace 1 .euclidean
def whole (x : Line) : space := ⟨x,mem_univ _⟩
theorem whole_cont : Continuous whole := continuous_id.subtype_mk _

variable {Y : Type u} [TopologicalSpace Y] {S : Manifold 1 .euclidean Y}
  {c : ℝ → Y} {d : ModelData.ModelChart 1 .euclidean Y}

theorem inChart (hc : One.SmoothCoordinates S c) (cc : Continuous c)
    (hd : d ∈ S.smoothStructure.val) {t} (ht : c t ∈ d.source) :
    ContDiffAt ℝ ∞ (fun s => (d (c s)).val) t := by
  obtain ⟨e,he,hx,sm,_⟩ := hc t
  have m : ContDiffAt ℝ ∞ (fun s => (e (c s)).val) t := by
    apply contDiffAt_pi.mpr
    intro i
    rw [Subsingleton.elim i 0]
    exact sm
  obtain ⟨A,o,a,F,k,eq⟩ := chartContDiffAt_of_compatible
    (S.smoothStructure.property.1.2 e he d hd) hx ht
  exact ((k.contDiffAt (o.mem_nhds a)).comp t m).congr_of_eventuallyEq
    (cc.continuousAt.eventually eq.symm)

theorem outChart (hc : One.SmoothCoordinates S c)
    (hd : d ∈ S.smoothStructure.val) (w : U ≃ₜ Y) (a : ℝ)
    (hw : ∀ t, w (point (a*t)) = c t) (sur : Function.Surjective c) :
    ContDiffOn ℝ ∞ (fun v => plane (w.symm (d.symm (whole v)))) (whole ⁻¹' d.target) := by
  intro v hv
  change whole v ∈ d.target at hv
  obtain ⟨t,ht⟩ := sur (d.symm (whole v))
  obtain ⟨e,he,hx,_,g,dg,_,R⟩ := hc t
  have h : c t ∈ d.source := ht.symm ▸ d.map_target hv
  obtain ⟨A,o,m,F,k,eq⟩ := chartContDiffAt_of_compatible
    (S.smoothStructure.property.1.2 d hd e he) h hx
  have dv : d (c t) = whole v := ht ▸ d.right_inv hv
  have mk : v ∈ A := by dsimp only at m; rw [dv] at m; exact m
  have ee : F v = (e (c t)).val := by
    have E := eq.eq_of_nhds
    dsimp only at E
    rw [dv] at E
    exact E
  have G : ContDiffAt ℝ ∞ g (F v 0) := by rw [ee]; exact dg
  have s0 : ContDiffAt ℝ ∞ (fun x => F x 0) v :=
    contDiffAt_pi.mp (k.contDiffAt (o.mem_nhds mk)) 0
  have sc : ContDiffAt ℝ ∞ (fun x => a * g (F x 0)) v :=
    contDiffAt_const.mul (G.comp v s0)
  apply ContDiffAt.contDiffWithinAt
  apply (plane.contDiff.contDiffAt.comp v (ray_smooth.contDiffAt.comp v sc)).congr_of_eventuallyEq
  have td : Tendsto (d.symm ∘ whole) (𝓝 v) (𝓝 (c t)) := by
    rw [ht]
    exact ((d.symm.continuousAt hv).comp whole_cont.continuousAt).tendsto
  filter_upwards [td.eventually eq,td.eventually R,whole_cont.continuousAt.eventually
    (d.open_target.eventually_mem hv)] with y ey hy dy
  have EY : F y = (e (d.symm (whole y))).val := by
    dsimp only [Function.comp_apply] at ey
    rw [d.right_inv dy] at ey
    exact ey
  have V : w.symm (d.symm (whole y)) = point (a*g (F y 0)) := by
    rw [w.symm_apply_eq,hw,EY]
    exact hy.2.symm
  exact congrArg (fun z : U => plane z) V

set_option maxHeartbeats 500000 in
theorem curvePlots (hc : One.SmoothCoordinates S c) (cc : Continuous c)
    (w : U ≃ₜ Y) {a : ℝ} (ha : a ≠ 0)
    (hw : ∀ t, w (point (a*t)) = c t) (sur : Function.Surjective c) :
    ∀ z, matchesAt (ambient (fun z : U => plane z)) (charts S) w z := by
  intro z k s p x _
  constructor
  · intro h
    have cp : ContinuousAt p x := by
      obtain ⟨W,o,m,F,k,e⟩ := h
      exact (plane.isometry.isEmbedding.comp IsEmbedding.subtypeVal).isInducing.continuousAt_iff.mpr
        (((k.contDiffAt (o.mem_nhds m)).continuousAt.comp continuousAt_subtype_val).congr e)
    refine ⟨w.continuous.continuousAt.comp cp,?_⟩
    intro d hd hx
    let b := (p x).val.arg
    have hb : ray b = (p x).val := by
      have t := ray_arg (p x).val
      rw [(p x).norm_coe,Complex.ofReal_one,one_mul] at t
      exact t
    let τ : V 2 → ℝ := fun v => angle b (plane.symm v) / a
    have e (q : U) : c (τ (plane q)) = w q := by
      rw [← hw]
      apply congrArg w
      apply Subtype.ext
      unfold τ
      rw [plane.symm_apply_apply,mul_div_cancel₀ _ ha]
      have H := ray_angle b q.val
      rw [q.norm_coe,Complex.ofReal_one,one_mul] at H
      exact H
    let W : Set (V 2) := {v | plane.symm v / ray b ∈ Complex.slitPlane}
    have o : IsOpen W := Complex.isOpen_slitPlane.preimage (plane.symm.continuous.div_const _)
    have m : plane (p x) ∈ W := by
      change plane.symm (plane (p x)) / ray b ∈ Complex.slitPlane
      rw [plane.symm_apply_apply,hb,div_self (p x).coe_ne_zero]
      exact Complex.one_mem_slitPlane
    have st (v) (hv : v ∈ W) : ContDiffAt ℝ ∞ τ v :=
      ((angle_smooth (a := b) (z := plane.symm v) hv).comp v plane.symm.contDiff.contDiffAt).div_const _
    let O := W ∩ τ ⁻¹' (c ⁻¹' d.source)
    have op : IsOpen O := (show ContinuousOn τ W from fun v hv =>
      (st v hv).continuousAt.continuousWithinAt).isOpen_inter_preimage o (d.open_source.preimage cc)
    have mem : plane (p x) ∈ O := ⟨m,show c (τ (plane (p x))) ∈ d.source by rw [e]; exact hx⟩
    change ambient (fun z : U => (d (w z)).val) s p x
    exact post h (T := fun v => (d (c (τ v))).val) op mem
      (fun v hv => ((inChart hc cc hd (t := τ v) hv.2).comp v (st v hv.1)).contDiffWithinAt)
      (Eventually.of_forall fun y => congrArg (fun q => (d q).val) (e (p y)))
  · intro h
    obtain ⟨d,hd,hx⟩ := S.smoothStructure.property.1.1 (w (p x))
    obtain ⟨W,o,m,F,k,e⟩ := h.2 d hd hx
    let T := fun v => plane (w.symm (d.symm (whole v)))
    have st : ContDiffOn ℝ ∞ T (whole ⁻¹' d.target) := outChart hc hd w a hw sur
    refine ⟨_,k.continuousOn.isOpen_inter_preimage o (d.open_target.preimage whole_cont),
      ⟨m,?_⟩,T ∘ F,st.comp_inter k,?_⟩
    · change whole (F x.val) ∈ d.target
      rw [show F x.val = (d (w (p x))).val from e.eq_of_nhds]
      exact d.map_source hx
    · filter_upwards [e,h.1.eventually (d.open_source.eventually_mem hx)] with y ey hy
      change plane (w.symm (d.symm (whole (F y.val)))) = plane (p y)
      change w (p y) ∈ d.source at hy
      rw [show whole (F y.val) = d (w (p y)) from Subtype.ext ey,d.left_inv hy,w.symm_apply_apply]

theorem connected [ConnectedSpace Y] [CompactSpace Y] (S : Manifold 1 .euclidean Y) :
    ∃ w : U ≃ₜ Y, ∀ z, matchesAt (ambient (fun z : U => plane z)) (charts S) w z := by
  obtain ⟨c,hc,⟨f,_⟩|⟨P,hP,f,ef⟩⟩ := DOne.classification S (intrinsicBoundary_euclidean S)
  · exact ((not_compactSpace_iff.mpr (inferInstance : NoncompactSpace ℝ)) f.symm.compactSpace).elim
  have cc : Continuous c := by
    rw [show c = f ∘ ((↑) : ℝ → AddCircle P) from funext fun x => (ef x).symm]
    exact f.continuous.comp (AddCircle.continuous_mk' P)
  have sur : Function.Surjective c := by
    intro y
    obtain ⟨q,rfl⟩ := f.surjective y
    obtain ⟨x,hx⟩ := QuotientAddGroup.mk_surjective q
    exact ⟨x,(ef x).symm.trans (congrArg f hx)⟩
  let w := (AddCircle.homeomorphCircle hP.ne').symm.trans f
  refine ⟨w,curvePlots hc cc w (div_ne_zero Real.two_pi_pos.ne' hP.ne') ?_ sur⟩
  intro t
  have eq : AddCircle.homeomorphCircle hP.ne' (t : AddCircle P) = point (period/P*t) := by
    rw [AddCircle.homeomorphCircle_apply,AddCircle.toCircle_apply_mk]
  change f ((AddCircle.homeomorphCircle hP.ne').symm _) = c t
  rw [← eq,Homeomorph.symm_apply_apply,ef]

end JointTopology.Cap.Rims

namespace JointTopology.Cap.Rims
open HandleData GlueData SmoothManifolds ModelData Set Filter Topology DGlue Polar DiskAtlas
open scoped ContDiff
universe u
variable {Y : Type u} [TopologicalSpace Y]

theorem component (S : Manifold 1 .euclidean Y) (s : Set Y)
    (o : IsOpen s) (h : IsConnected s) (k : IsCompact s) :
    ∃ w : U ≃ₜ s, ∀ z, matchesAt (ambient (fun z : U => plane z))
      (charts S) (Subtype.val ∘ w) z := by
  have : ConnectedSpace s := Subtype.connectedSpace h
  have : CompactSpace s := isCompact_iff_compactSpace.mp k
  obtain ⟨R,_,eq,_⟩ := exists_openSubset_smoothManifold S s o
  obtain ⟨w,hw⟩ := connected R
  refine ⟨w,?_⟩
  intro z d V f x _
  obtain ⟨c,hc,hp⟩ := S.smoothStructure.property.1.1 (w (f x)).val
  let b := c.subtypeRestr (s := ⟨s,o⟩) ⟨w (f x)⟩
  have hb : b ∈ R.smoothStructure.val := by
    rw [eq]
    exact subset_maximalExtension
      (openSubsetAtlas_isContDiffAtlas (⊤ : ℕ∞) _ S.smoothStructure.property.1 s o)
      ⟨⟨w (f x)⟩,c,hc,rfl⟩
  refine (hw _ d V f x rfl).trans ?_
  rw [testChart R hb V (w ∘ f) x (by simpa [b] using hp),testChart S hc V _ x hp]
  exact and_congr IsInducing.subtypeVal.continuousAt_iff Iff.rfl

theorem enumerate [CompactSpace Y] (S : Manifold 1 .euclidean Y) :
    ∃ w : (Fin (Nat.card (ConnectedComponents Y)) × U) ≃ₜ Y, ∀ i p,
      matchesAt (ambient (fun z : U => plane z)) (charts S) (fun z : U => w (i,z)) p := by
  let := SmoothManifolds.TopologicalManifold.locallyPathConnectedSpace S.topologicalManifold
  have := S.topologicalManifold.hausdorff
  let I := Fin (Nat.card (ConnectedComponents Y))
  let σ := (Finite.equivFin (ConnectedComponents Y)).symm
  let s := fun i : I => ConnectedComponents.mk ⁻¹' ({σ i} : Set (ConnectedComponents Y))
  have components (i : I) : IsOpen (s i) ∧ IsConnected (s i) ∧ IsCompact (s i) := by
    obtain ⟨x,hx⟩ := ConnectedComponents.surjective_coe (σ i)
    unfold s
    rw [← hx,connectedComponents_preimage_singleton]
    exact ⟨isOpen_connectedComponent,isConnected_connectedComponent,isClosed_connectedComponent.isCompact⟩
  choose a ha using fun i => component S (s i) (components i).1 (components i).2.1 (components i).2.2
  let f : I × U → Y := fun x => (a x.1 x.2).val
  have C : Continuous f := continuous_prod_of_discrete_left.mpr fun i =>
    continuous_subtype_val.comp (a i).continuous
  have idx (i : I) (z : U) : ConnectedComponents.mk (f (i,z)) = σ i := (a i z).property
  have inj : Function.Injective f := by
    rintro ⟨i,z⟩ ⟨j,y⟩ E
    have e := σ.injective ((idx i z).symm.trans
      ((congrArg ConnectedComponents.mk E).trans (idx j y)))
    subst j
    exact congrArg (Prod.mk i) ((a i).injective (Subtype.ext E))
  have sur : Function.Surjective f := by
    intro x
    obtain ⟨i,hi⟩ := σ.surjective (ConnectedComponents.mk x)
    obtain ⟨z,hz⟩ := (a i).surjective ⟨x,hi.symm⟩
    exact ⟨(i,z),congrArg Subtype.val hz⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨inj,sur⟩) C,ha⟩

end JointTopology.Cap.Rims

namespace JointTopology.Cap.Rims
open HandleData GlueData SmoothManifolds ModelData Set Filter Topology DGlue Polar DiskAtlas
open scoped ContDiff
universe u
variable {n : ℕ} {A B : Closed.{u} 1}

theorem rimSmooth {a : (Fin n × U) ≃ₜ A.X} {b : (Fin n × U) ≃ₜ B.X}
    (ha : SmoothRims A a) (hb : SmoothRims B b) :
    IsSmooth A.smooth B.smooth (b ∘ a.symm) := by
  apply smoothOfMatches (b.continuous.comp a.symm.continuous)
  intro _ k s f x _
  have step {A B : Closed.{u} 1} {a : (Fin n × U) ≃ₜ A.X} {b : (Fin n × U) ≃ₜ B.X}
      (ha : SmoothRims A a) (hb : SmoothRims B b) {g : s → A.X}
      (h : charts A.smooth s g x) : charts B.smooth s ((b ∘ a.symm) ∘ g) x := by
    let q := a.symm ∘ g
    let i := (q x).1
    let v := fun y => (q y).2
    have cq : ContinuousAt q x := a.symm.continuous.continuousAt.comp h.1
    have ev : (fun y => (i,v y)) =ᶠ[𝓝 x] q := by
      filter_upwards [cq.fst.eventually ((isOpen_discrete {i}).mem_nhds
        (show (q x).1 ∈ {i} from rfl))] with y hy
      exact Prod.ext (show i = (q y).1 from Eq.symm hy) rfl
    have e : (fun y => a (i,v y)) =ᶠ[𝓝 x] g :=
      (ev.fun_comp a).trans (Eventually.of_forall fun y => a.apply_symm_apply (g y))
    exact (chartsCongr B.smooth (ev.fun_comp b)).mp ((hb i _ _ _ v x rfl).mp
      ((ha i _ _ _ v x rfl).mpr ((chartsCongr A.smooth e).mpr h)))
  refine ⟨step ha hb,fun t => ?_⟩
  simpa only [Function.comp_def,Homeomorph.symm_apply_apply,Homeomorph.apply_symm_apply]
    using step hb ha t


end JointTopology.Cap.Rims

namespace JointTopology.Cap
open HandleData GlueData SmoothManifolds ModelData Set Filter Topology DGlue Polar DiskAtlas Rims
universe u

/-- Cap every boundary component, allowing an empty boundary. -/
theorem cap : capType.{u} := by
  intro W cw
  let n := Nat.card (ConnectedComponents (boundary W.smooth))
  obtain ⟨N,cn,⟨M⟩⟩ := diskBody.{u} n
  apply capOfBoundaryModels W N cw cn ⟨n,M.d,M.plots,M.bd⟩
  intro S T _ nt
  have ca : CompactSpace (boundary W.smooth) :=
    isCompact_iff_compactSpace.mp (isClosed_intrinsicBoundary W.smooth).isCompact
  have cb : CompactSpace (boundary N.smooth) :=
    isCompact_iff_compactSpace.mp (isClosed_intrinsicBoundary N.smooth).isCompact
  let A : Closed.{u} 1 := ⟨⟨_,.euclidean,S⟩,ca,intrinsicBoundary_euclidean S⟩
  let B : Closed.{u} 1 := ⟨⟨_,.euclidean,T⟩,cb,intrinsicBoundary_euclidean T⟩
  have p := C3_1.boundaryParam (W := N) nt
  have emb : IsSmoothEmbedding T T id := (p.lift (f := id) p continuous_id).embedding
  let G : Face N B := ⟨id,T,nt,emb,by simpa using (isClopen_univ (X := boundary N.smooth))⟩
  obtain ⟨a,ha⟩ := enumerate S
  obtain ⟨b,hb⟩ := rimEquiv G Subtype.range_val M
  have ma : SmoothRims A a := ha
  have mb := rimPlots G M b hb
  exact ⟨_,rimSmooth ma mb,_,rimSmooth mb ma,fun x => by simp,fun x => by simp⟩

end JointTopology.Cap
