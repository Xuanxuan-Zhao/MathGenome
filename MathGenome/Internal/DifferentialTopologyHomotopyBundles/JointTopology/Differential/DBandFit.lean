import Mathlib.Analysis.Calculus.ImplicitContDiff
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DBandFit
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DCap
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace JointTopology.Bands.Fitting
open HandleData Set Filter Topology
open SmoothManifolds hiding Sphere Euclidean
open scoped ContDiff
universe u

private theorem transfer {E : ℝ → Type*} {x y : ℝ} {a : E x} {b : E y}
    (P : ∀ s, E s → Prop) (e : x = y) (h : HEq a b) : P x a → P y b := by
  subst y
  cases h
  exact id

theorem Fitted.transport {W Y : Body.{u} 2} {a : Wall 1 1 → W.X}
    {A B : Attachment W Y a} {b : Prop} [Decidable b] {ρ : ℝ}
    {d : Disk 2 ≃ₜ W.X} {k : Handle 1 1 ≃ₜ Handle 1 1}
    (h : Fitted A b ρ d k) (hr : A.rounding.radius = B.rounding.radius)
    (hl : HEq A.rounding.left B.rounding.left) (hk : HEq A.rounding.right B.rounding.right) :
    Fitted B b ρ d k := by
  refine ⟨h.disk,h.band,h.walls,h.free,h.meet,?_,?_⟩
  · exact transfer (E := fun s => Rim 1 1 × leftHalf s → W.X) (fun s l => ∀ (r : Rim 1 1) (p : leftHalf s), p.val ∈ square ρ →
      (d.symm (l (r,p))).val = diskVec b r p.val.1 p.val.2) hr hl h.left
  · exact transfer (E := fun s => Rim 1 1 × quadrant s → Handle 1 1) (fun s l => ∀ (r : Rim 1 1) (p : quadrant s), p.val ∈ square ρ →
      let q := k.symm (l (r,p))
      (q.1.val,q.2.val) = bandVec r p.val.1 p.val.2) hr hk h.right

open private Rising Rising.congr bridge from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DCap

theorem extendLine {f : ℝ → ℝ} {R : ℝ} (hR : 0 < R) (h0 : f 0 = 0)
    (h : ∀ᶠ x in 𝓝 0, ContDiffAt ℝ ∞ f x ∧ 0 < deriv f x) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ x, 0 < deriv g x) ∧
      g =ᶠ[𝓝 0] f ∧ ∀ x, R ≤ |x| → g x = x := by
  have I (x : ℝ) : Rising id x := ⟨contDiffAt_id, by simp⟩
  obtain ⟨l,ll,lr,lp⟩ := bridge (f := id) (g := f) (neg_lt_zero.mpr hR)
    (by simpa [h0]) (Eventually.of_forall I) h
  have near : ∀ᶠ x in 𝓝 0, Rising l x := by
    filter_upwards [h,eventually_eventually_nhds.mpr (lr 0 le_rfl)] with x hx ex
    exact Rising.congr hx ex
  obtain ⟨g,gl,gr,gp⟩ := bridge (f := l) (g := id) hR
    (by rw [(lr 0 le_rfl).eq_of_nhds,h0]; exact hR) near (Eventually.of_forall I)
  have allg (x : ℝ) : Rising g x := by
    rcases le_total x 0 with hx|hx
    · apply Rising.congr _ (gl x hx)
      rcases le_total x (-R) with hu|hu
      · exact Rising.congr (I x) (ll x hu)
      exact lp x ⟨hu,hx⟩
    rcases le_total x R with hu|hu
    · exact gp x ⟨hx,hu⟩
    exact Rising.congr (I x) (gr x hu)
  refine ⟨g,contDiff_iff_contDiffAt.mpr fun x => (allg x).1, fun x => (allg x).2,
    (gl 0 le_rfl).trans (lr 0 le_rfl), fun x hx => ?_⟩
  rcases le_abs.mp hx with he|he
  · exact (gr x he).eq_of_nhds
  exact ((gl x (by linarith)).trans (ll x (by linarith))).eq_of_nhds


def Regular (f : Plane → ℝ) (p : Plane) : Prop :=
  ContDiffAt ℝ ∞ f p ∧ 0 < deriv (fun y => f (p.1,y)) p.2

theorem vertical_deriv {f : Plane → ℝ} {p : Plane} (h : ContDiffAt ℝ ∞ f p) :
    deriv (fun y => f (p.1,y)) p.2 = fderiv ℝ f p (0,1) := by
  have v : HasDerivAt (fun y => (p.1,y)) (0,1) p.2 :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
  exact (((h.differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt p.2 v).deriv

theorem regular_near {f : Plane → ℝ} {p : Plane}
    (h : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ f q)
    (d : 0 < deriv (fun y => f (p.1,y)) p.2) : ∀ᶠ q in 𝓝 p, Regular f q := by
  rw [vertical_deriv h.self_of_nhds] at d
  have c : ContinuousAt (fun q => fderiv ℝ f q (0,1)) p :=
    (h.self_of_nhds.continuousAt_fderiv (by simp)).clm_apply continuousAt_const
  filter_upwards [h,c.eventually (lt_mem_nhds d)] with q hq dq
  exact ⟨hq, by rw [vertical_deriv hq]; exact dq⟩

theorem regular_strip {f : Plane → ℝ} {R : ℝ}
    (h : ∀ y, ∀ᶠ q in 𝓝 ((0:ℝ),y), Regular f q)
    (fixed : ∀ p : Plane, R < |p.2| → f p = p.2) :
    ∀ᶠ x in 𝓝 (0:ℝ), ∀ y, Regular f (x,y) := by
  obtain ⟨u,v,ou,_,hu,hv,sub⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (0:ℝ))) (isCompact_Icc (a := -R) (b := R))
    (isOpen_interior (s := {q | Regular f q})) (by
      rintro ⟨x,y⟩ ⟨hx,_⟩
      change x = 0 at hx
      subst x
      exact mem_interior_iff_mem_nhds.mpr (h y))
  filter_upwards [ou.mem_nhds (hu (mem_singleton 0))] with x hx y
  by_cases hy : |y| ≤ R
  · exact interior_subset (s := {q | Regular f q}) (sub (show (x,y) ∈ u ×ˢ v from ⟨hx,hv (abs_le.mp hy)⟩))
  have e : f =ᶠ[𝓝 (x,y)] Prod.snd := by
    filter_upwards [(continuous_snd.abs.continuousAt (x := (x,y))).eventually
      (lt_mem_nhds (lt_of_not_ge hy))] with p hp
    exact fixed p hp
  have E : (fun t => f (x,t)) =ᶠ[𝓝 y] id :=
    e.comp_tendsto (continuousAt_const.prodMk_nhds continuousAt_id)
  refine ⟨contDiffAt_snd.congr_of_eventuallyEq e,?_⟩
  change 0 < deriv (fun t => f (x,t)) y
  rw [E.deriv_eq]
  simp

theorem bump_radius {P : ℝ → Prop} {R : ℝ} (hR : 0 < R) (h : ∀ᶠ y in 𝓝 0, P y) :
    ∃ w : ContDiffBump (0:ℝ), w.rOut < R ∧ ∀ y : ℝ, |y| ≤ w.rOut → P y := by
  obtain ⟨ε,he,sub⟩ := Metric.mem_nhds_iff.mp h
  obtain ⟨δ,hd,hle⟩ := exists_between (lt_min he hR)
  refine ⟨⟨δ/2,δ,by linarith,by linarith⟩,(lt_min_iff.mp hle).2,fun y hy => sub ?_⟩
  rw [Metric.mem_ball,Real.dist_eq,sub_zero]
  exact lt_of_le_of_lt hy (lt_min_iff.mp hle).1

theorem bump_off (w : ContDiffBump (0:ℝ)) {x : ℝ} (hx : w.rOut < |x|) :
    ∀ᶠ y in 𝓝 x, w y = 0 := by
  filter_upwards [continuous_abs.continuousAt.eventually (lt_mem_nhds hx)] with y hy
  exact w.zero_of_le_dist (by rw [Real.dist_eq,sub_zero]; exact hy.le)

structure Vertical (R : ℝ) (F : Plane → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ F
  pos : ∀ x y, 0 < deriv (fun t => F (x,t)) y
  fixed : ∀ x y, R ≤ |x| ∨ R ≤ |y| → F (x,y) = y

theorem extendVertical {f : Plane → ℝ} {g : ℝ → ℝ} {R : ℝ}
    (hR : 0 < R) (cg : ContDiff ℝ ∞ g) (dg : ∀ y, 0 < deriv g y)
    (eg : ∀ y, R ≤ |y| → g y = y)
    (cf : ∀ᶠ p in 𝓝 ((0,0) : Plane), ContDiffAt ℝ ∞ f p)
    (axis : ∀ᶠ y in 𝓝 (0:ℝ), f (0,y) = g y)
    {P : ℝ → Prop} (hp : ∀ᶠ x in 𝓝 0, P x) :
    ∃ F, Vertical R F ∧ F =ᶠ[𝓝 (0:Plane)] f ∧ (∀ y, F (0,y) = g y) ∧
      (∀ x, ¬ P x → ∀ y, F (x,y) = y) ∧
      (∀ x, f (x,0) = 0 → g 0 = 0 → F (x,0) = 0) := by
  obtain ⟨v,vr,hv⟩ := bump_radius hR
    (axis.and ((show ContinuousAt (fun y : ℝ => ((0:ℝ),y)) 0 from
      continuousAt_const.prodMk_nhds continuousAt_id).eventually cf.eventually_nhds))
  let H : Plane → ℝ := fun p => g p.2 + v p.2 * (f p - g p.2)
  have h0 (y : ℝ) : H (0,y) = g y := by
    by_cases hy : |y| ≤ v.rOut
    · simp [H,(hv y hy).1]
    simp [H,(bump_off v (lt_of_not_ge hy)).self_of_nhds]
  have outside (p : Plane) (hy : v.rOut < |p.2|) : H p = g p.2 := by
    simp [H,(bump_off v hy).self_of_nhds]
  have near (y : ℝ) : ∀ᶠ q in 𝓝 ((0:ℝ),y), Regular H q := by
    apply regular_near
    · by_cases hy : |y| ≤ v.rOut
      · filter_upwards [(hv y hy).2] with q hq
        have G := cg.contDiffAt.comp q (contDiffAt_snd (𝕜 := ℝ) (n := ∞))
        exact G.add ((v.contDiffAt.comp q contDiffAt_snd).mul (hq.sub G))
      filter_upwards [(continuous_snd.abs.continuousAt (x := ((0:ℝ),y))).eventually
        (lt_mem_nhds (lt_of_not_ge hy))] with q hq
      apply (cg.contDiffAt.comp q contDiffAt_snd).congr_of_eventuallyEq
      filter_upwards [continuous_snd.abs.continuousAt.eventually (lt_mem_nhds hq)] with p hp
      exact outside p hp
    · change 0 < deriv (fun t => H (0,t)) y
      rw [funext h0]
      exact dg y
  have fixH (p : Plane) (hy : R ≤ |p.2|) : H p = p.2 :=
    (outside p (vr.trans_le hy)).trans (eg _ hy)
  obtain ⟨w,wr,hwp⟩ := bump_radius hR (hp.and (regular_strip near fun p hq => fixH p hq.le))
  have hw := fun x hx => (hwp x hx).2
  let F : Plane → ℝ := fun p => p.2 + w p.1 * (H p - p.2)
  have off (p : Plane) (hp : w.rOut < |p.1|) : F p = p.2 := by
    simp [F,(bump_off w hp).self_of_nhds]
  refine ⟨F,⟨contDiff_iff_contDiffAt.mpr ?_,?_,?_⟩,?_,?_,?_,?_⟩
  · intro p
    rcases le_or_gt |p.1| w.rOut with hp|hp
    · exact contDiffAt_snd.add ((w.contDiffAt.comp p contDiffAt_fst).mul
        ((hw p.1 hp p.2).1.sub contDiffAt_snd))
    apply contDiffAt_snd.congr_of_eventuallyEq
    filter_upwards [continuous_fst.abs.continuousAt.eventually (lt_mem_nhds hp)] with q hq
    exact off q hq
  · intro x y
    rcases le_or_gt |x| w.rOut with hx|hx
    · obtain ⟨C,D⟩ := hw x hx y
      have d := ((C.comp y (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
        (by simp)).hasDerivAt
      have t := hasDerivAt_id' y
      change 0 < deriv (fun z => z + w x * (H (x,z) - z)) y
      have eq : HasDerivAt (fun z => z + w x * (H (x,z) - z))
          (1 + w x * (deriv (fun z => H (x,z)) y - 1)) y :=
        t.add ((d.sub t).const_mul (w x))
      rw [eq.deriv]
      change 0 < deriv (fun z => H (x,z)) y at D
      have a : 0 ≤ w x := w.nonneg
      have b : w x ≤ 1 := w.le_one
      rcases a.eq_or_lt with e|e
      · rw [← e]; norm_num
      nlinarith [mul_pos e D]
    rw [show (fun t => F (x,t)) = id from funext fun t => off (x,t) hx]
    simp
  · rintro x y (hx|hy)
    · exact off (x,y) (wr.trans_le hx)
    simp [F,fixH (x,y) hy]
  · filter_upwards [(continuous_fst.continuousAt (x := (0:Plane))).eventually w.eventuallyEq_one,
      (continuous_snd.continuousAt (x := (0:Plane))).eventually v.eventuallyEq_one] with p hp hq
    change w p.1 = 1 at hp
    change v p.2 = 1 at hq
    simp [F,H,hp,hq]
  · intro y
    have e : w 0 = 1 := w.eventuallyEq_one.eq_of_nhds
    simp [F,e,h0]
  · intro x hx y
    exact off (x,y) (lt_of_not_ge fun e => hx (hwp x e).1)
  · intro x hx hg
    simp [F,H,hx,hg]

variable {F : Plane → ℝ} {R : ℝ}

theorem Vertical.bijective (h : Vertical R F) (x : ℝ) :
    Function.Bijective (fun y => F (x,y)) := by
  refine ⟨(strictMono_of_deriv_pos (h.pos x)).injective,fun y => ?_⟩
  by_cases hy : R ≤ |y|
  · exact ⟨y,h.fixed _ _ (.inr hy)⟩
  obtain ⟨a,b⟩ := abs_lt.mp (lt_of_not_ge hy)
  have c : Continuous (fun t => F (x,t)) :=
    h.smooth.continuous.comp (continuous_const.prodMk continuous_id)
  obtain ⟨t,_,e⟩ := intermediate_value_Icc (a.trans b).le c.continuousOn
    (show y ∈ Icc (F (x,-R)) (F (x,R)) by
      rw [h.fixed _ _ (.inr (by rw [abs_neg]; exact le_abs_self _)),
        h.fixed _ _ (.inr (le_abs_self _))]
      exact ⟨a.le,b.le⟩)
  exact ⟨t,e⟩

def Vertical.slice (h : Vertical R F) (x : ℝ) : ℝ ≃ ℝ :=
  Equiv.ofBijective _ (h.bijective x)

def Vertical.back (h : Vertical R F) (p : Plane) := (h.slice p.1).symm p.2

theorem Vertical.undo (h : Vertical R F) (p : Plane) : F (p.1,h.back p) = p.2 :=
  (h.slice p.1).apply_symm_apply _

theorem Vertical.back_smooth (h : Vertical R F) : ContDiff ℝ ∞ h.back := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  let L := fun z : Plane × ℝ => F (z.1.1,z.2) - z.1.2
  have sm : ContDiff ℝ ∞ L :=
    (h.smooth.comp (contDiff_fst.fst.prodMk contDiff_snd)).sub contDiff_fst.snd
  let q := (p,h.back p)
  have c := sm.contDiffAt (x := q)
  have n : (∞ : ℕ∞ω) ≠ 0 := by simp
  have D : 0 < deriv (fun y => L (p,y)) (h.back p) := by
    unfold L
    dsimp only
    rw [deriv_sub_const]
    exact h.pos _ _
  have i : ((fderiv ℝ L q).comp (ContinuousLinearMap.inr ℝ Plane ℝ)).IsInvertible := by
    let a := deriv (fun y => L (p,y)) (h.back p)
    refine ⟨ContinuousLinearEquiv.smulLeft (Units.mk0 a D.ne'),ContinuousLinearMap.ext_ring ?_⟩
    change a * 1 = fderiv ℝ L q (0,1)
    rw [mul_one]
    exact ((c.differentiableAt n).hasFDerivAt.comp_hasDerivAt (h.back p)
      ((hasDerivAt_const (h.back p) p).prodMk (hasDerivAt_id' _))).deriv
  apply (c.contDiffAt_implicitFunction n i).congr_of_eventuallyEq
  filter_upwards [c.eventually_apply_implicitFunction n i] with z hz
  apply (h.bijective z.1).injective
  have e : L q = 0 := sub_eq_zero.mpr (h.undo p)
  exact (h.undo z).trans (sub_eq_zero.mp (hz.trans e)).symm

def Vertical.homeo (h : Vertical R F) : Plane ≃ₜ Plane where
  toFun p := (p.1,F p)
  invFun p := (p.1,h.back p)
  left_inv p := Prod.ext rfl ((h.slice p.1).symm_apply_apply p.2)
  right_inv p := Prod.ext rfl (h.undo p)
  continuous_toFun := continuous_fst.prodMk h.smooth.continuous
  continuous_invFun := continuous_fst.prodMk h.back_smooth.continuous

/-- Two extensions can share the positive half-axis even if their negative
germs differ. The common positive germ makes the splice smooth at zero. -/
theorem sharedAxis {f g : ℝ → ℝ} {R : ℝ} (hr : 0 < R)
    (hf : f 0 = 0) (hg : g 0 = 0)
    (cf : ∀ᶠ x in 𝓝 0, ContDiffAt ℝ ∞ f x ∧ 0 < deriv f x)
    (cg : ∀ᶠ x in 𝓝 0, ContDiffAt ℝ ∞ g x ∧ 0 < deriv g x)
    (eq : ∀ᶠ x in 𝓝 0, 0 ≤ x → f x = g x) :
    ∃ F G : ℝ → ℝ, (ContDiff ℝ ∞ F ∧ (∀ x, 0 < deriv F x) ∧
      F =ᶠ[𝓝 0] f ∧ ∀ x, R ≤ |x| → F x = x) ∧
      (ContDiff ℝ ∞ G ∧ (∀ x, 0 < deriv G x) ∧
      G =ᶠ[𝓝 0] g ∧ ∀ x, R ≤ |x| → G x = x) ∧ ∀ x, 0 ≤ x → F x = G x := by
  obtain ⟨F,cF,dF,eF,zF⟩ := extendLine hr hf cf
  obtain ⟨H,cH,dH,eH,zH⟩ := extendLine hr hg cg
  let G := fun x => if 0 ≤ x then F x else H x
  have e : G =ᶠ[𝓝 0] g := by
    filter_upwards [eq,eF,eH] with x ex ax bx
    unfold G
    split
    · exact ax.trans (ex ‹_›)
    · exact bx
  have reg (x : ℝ) : ContDiffAt ℝ ∞ G x ∧ 0 < deriv G x := by
    rcases lt_trichotomy x 0 with hx|hx|hx
    · have E : G =ᶠ[𝓝 x] H := by
        filter_upwards [gt_mem_nhds hx] with y hy
        exact ite_eq_right (not_le.mpr hy)
      exact ⟨cH.contDiffAt.congr_of_eventuallyEq E, E.deriv_eq.symm ▸ dH x⟩
    · subst x
      exact ⟨cg.self_of_nhds.1.congr_of_eventuallyEq e, e.deriv_eq.symm ▸ cg.self_of_nhds.2⟩
    have E : G =ᶠ[𝓝 x] F := by
      filter_upwards [lt_mem_nhds hx] with y hy
      exact ite_eq_left hy.le
    exact ⟨cF.contDiffAt.congr_of_eventuallyEq E,E.deriv_eq.symm ▸ dF x⟩
  exact ⟨F,G,⟨cF,dF,eF,zF⟩,⟨contDiff_iff_contDiffAt.mpr fun x => (reg x).1,
    fun x => (reg x).2,e,fun x h => by simp [G,zF x h,zH x h]⟩,fun x h => (ite_eq_left h).symm⟩

/-- After the vertical change, straighten the horizontal coordinate.
Subtract its trace on the wall so the extension fixes the full wall,
including the continuation past the free face. -/
theorem horizontal {A : Plane → ℝ} (hR : 0 < R)
    (cA : ∀ᶠ p in 𝓝 (0:Plane), ContDiffAt ℝ ∞ A p)
    (dA : 0 < deriv (fun x => A (x,0)) 0)
    (h : Vertical R F) (hf : F 0 = 0) :
    ∃ G, Vertical R G ∧ (∀ y, G (y,0) = 0) ∧
      ∀ᶠ p in 𝓝 (0:Plane), G (F p,p.1) = A p - A (0,p.2) := by
  let B := fun p : Plane => h.back (p.2,p.1)
  have cb : ContDiff ℝ ∞ B := h.back_smooth.comp (contDiff_snd.prodMk contDiff_fst)
  have eb : B 0 = 0 := by
    apply (h.bijective 0).injective
    exact (h.undo 0).trans hf.symm
  let K := fun p : Plane => A (p.2,B p) - A (0,B p)
  have ck : ∀ᶠ p in 𝓝 (0:Plane), ContDiffAt ℝ ∞ K p := by
    have t : Tendsto (fun p : Plane => (p.2,B p)) (𝓝 0) (𝓝 0) := by
      have d := (continuous_snd.prodMk cb.continuous).continuousAt (x := 0) |>.tendsto
      rw [eb] at d
      exact d
    have s : Tendsto (fun p : Plane => ((0:ℝ),B p)) (𝓝 0) (𝓝 0) := by
      simpa only [eb,Prod.mk_zero_zero] using
        ((continuous_const (y := (0:ℝ))).prodMk cb.continuous).continuousAt (x := 0) |>.tendsto
    filter_upwards [t.eventually cA,s.eventually cA] with p hp hq
    exact (hp.comp p (contDiffAt_snd.prodMk cb.contDiffAt)).sub
      (hq.comp p (contDiffAt_const.prodMk cb.contDiffAt))
  have dk : 0 < deriv (fun x => K (0,x)) 0 := by
    let b := fun x : ℝ => B (0,x)
    have db : HasDerivAt b (deriv b 0) 0 :=
      ((cb.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) 0).hasDerivAt
    have da : HasFDerivAt A (fderiv ℝ A 0) (0,b 0) := by
      rw [show b 0 = 0 from eb]
      exact (cA.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
    have i := hasDerivAt_id' (0:ℝ)
    have z := hasDerivAt_const (0:ℝ) (0:ℝ)
    have e : deriv (fun x => K (0,x)) 0 =
        fderiv ℝ A 0 (1,deriv b 0) - fderiv ℝ A 0 (0,deriv b 0) :=
      ((da.comp_hasDerivAt 0 (i.prodMk db)).sub (da.comp_hasDerivAt 0 (z.prodMk db))).deriv
    have da0 : HasFDerivAt A (fderiv ℝ A 0) ((fun x : ℝ => (x,(0:ℝ))) 0) :=
      (cA.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
    have e' : deriv (fun x => A (x,0)) 0 = fderiv ℝ A 0 (1,0) :=
      (da0.comp_hasDerivAt (f := fun x : ℝ => (x,(0:ℝ))) 0
        (i.prodMk z)).deriv
    rw [e,← map_sub,show ((1,deriv b 0) : Plane) - (0,deriv b 0) = (1,0) by simp,← e']
    exact dA
  have t : Tendsto (fun x : ℝ => ((0:ℝ),x)) (𝓝 0) (𝓝 0) :=
    continuousAt_const.prodMk_nhds continuousAt_id
  have axis : ∀ᶠ x in 𝓝 (0:ℝ), ContDiffAt ℝ ∞ (fun x => K (0,x)) x ∧
      0 < deriv (fun x => K (0,x)) x := by
    filter_upwards [t.eventually (regular_near ck dk)] with x hx
    exact ⟨hx.1.comp x (contDiffAt_const.prodMk contDiffAt_id),hx.2⟩
  obtain ⟨g,cg,dg,eg,zg⟩ := extendLine hR (by simp [K]) axis
  obtain ⟨G,hG,eG,_,_,zero⟩ := extendVertical hR cg dg zg ck eg.symm
    (Eventually.of_forall fun _ => True.intro)
  refine ⟨G,hG,fun y => zero y (by simp [K]) (by rw [eg.eq_of_nhds]; simp [K]),?_⟩
  have s : Tendsto (fun p : Plane => (F p,p.1)) (𝓝 0) (𝓝 0) := by
    have d := (h.smooth.continuous.prodMk continuous_fst).continuousAt (x := 0) |>.tendsto
    rw [hf] at d
    exact d
  filter_upwards [s.eventually eG] with p hp
  have e : B (F p,p.1) = p.2 := (h.slice p.1).symm_apply_apply _
  exact hp.trans (by simp [K,e])

structure Adjustment (R : ℝ) (e : Plane ≃ₜ Plane) : Prop where
  smooth : ContDiff ℝ ∞ e
  inverse : ContDiff ℝ ∞ e.symm
  fixed : ∀ p, p ∉ square R → e p = p
  side : ∀ p, (0 ≤ (e p).1 ↔ 0 ≤ p.1) ∧ ((e p).1 ≤ 0 ↔ p.1 ≤ 0)

theorem adjust {A B : Plane → ℝ} {g : ℝ → ℝ} {P : ℝ → Prop}
    (hR : 0 < R)
    (cA : ∀ᶠ p in 𝓝 (0:Plane), ContDiffAt ℝ ∞ A p)
    (cB : ∀ᶠ p in 𝓝 (0:Plane), ContDiffAt ℝ ∞ B p)
    (dA : 0 < deriv (fun x => A (x,0)) 0)
    (cg : ContDiff ℝ ∞ g) (dg : ∀ y, 0 < deriv g y)
    (eg : ∀ y, R ≤ |y| → g y = y) (zg : g 0 = 0)
    (axis : ∀ᶠ y in 𝓝 (0:ℝ), B (0,y) = g y)
    (free : ∀ᶠ x in 𝓝 (0:ℝ), P x → B (x,0) = 0) :
    ∃ e, Adjustment R e ∧ (∀ y, e (0,y) = (0,g y)) ∧
      (∀ x y, P x → (0 ≤ (e (x,y)).2 ↔ 0 ≤ y) ∧ ((e (x,y)).2 ≤ 0 ↔ y ≤ 0)) ∧
      ∀ᶠ p in 𝓝 (0:Plane), A (0,p.2) = 0 → e p = (A p,B p) := by
  obtain ⟨F,hF,ef,af,off,zero⟩ := extendVertical hR cg dg eg cB axis free
  obtain ⟨G,hG,ag,eq⟩ := horizontal hR cA dA hF ((af 0).trans zg)
  let s := Homeomorph.prodComm ℝ ℝ
  let e := hF.homeo.trans (s.trans (hG.homeo.trans s))
  have E (p : Plane) : e p = (G (F p,p.1),F p) := rfl
  refine ⟨e,⟨?_,?_,?_,?_⟩,?_,?_,?_⟩
  · exact (hG.smooth.comp (hF.smooth.prodMk contDiff_fst)).prodMk hF.smooth
  · have c := hG.back_smooth.comp (contDiff_snd.prodMk contDiff_fst)
    exact c.prodMk (hF.back_smooth.comp (c.prodMk contDiff_snd))
  · rintro ⟨x,y⟩ hp
    change ¬ (|x| < R ∧ |y| < R) at hp
    have a : R ≤ |x| ∨ R ≤ |y| := by simpa only [not_and_or,not_lt] using hp
    rw [E,hF.fixed x y a]
    exact Prod.ext (hG.fixed y x a.symm) rfl
  · intro p
    have m := strictMono_of_deriv_pos (hG.pos (F p))
    rw [E]
    exact ⟨by simpa only [ag] using m.le_iff_le (a := 0) (b := p.1),
      by simpa only [ag] using m.le_iff_le (a := p.1) (b := 0)⟩
  · intro y
    simp [E,ag,af]
  · intro x y hx
    have z : F (x,0) = 0 := by
      by_cases h : P x → B (x,0) = 0
      · exact zero x (h hx) zg
      exact off x h 0
    have m := strictMono_of_deriv_pos (hF.pos x)
    rw [E]
    exact ⟨by simpa only [z] using m.le_iff_le (a := 0) (b := y),
      by simpa only [z] using m.le_iff_le (a := y) (b := 0)⟩
  filter_upwards [eq,ef] with p hp hq hz
  rw [E,hp,hz,sub_zero,hq]

/-- Both model charts use an inward first coordinate here. The band chart
is reflected in its first parameter before applying this lemma. -/
structure CornerGerm (f : Plane → Plane) : Prop where
  center : f 0 = 0
  smooth : ∀ᶠ p in 𝓝 (0:Plane), ContDiffAt ℝ ∞ f p
  inward : ∀ᶠ t in 𝓝 (0:ℝ), 0 ≤ t → 0 ≤ (f (t,0)).1
  wall : ∀ᶠ t in 𝓝 (0:ℝ), 0 ≤ t → (f (0,t)).1 = 0 ∧ 0 ≤ (f (0,t)).2
  reverse : ∃ g : Plane → Plane, ContDiffAt ℝ ∞ g 0 ∧
    ∀ᶠ t in 𝓝 (0:ℝ), 0 ≤ t → g (f (t,0)) = (t,0) ∧ g (f (0,t)) = (0,t)

theorem right_deriv {f : ℝ → ℝ} (d : DifferentiableAt ℝ f 0) (e : f 0 = 0)
    (h : ∀ᶠ t in 𝓝 (0:ℝ), 0 ≤ t → 0 ≤ f t) : 0 ≤ deriv f 0 := by
  have l := hasDerivWithinAt_iff_tendsto_slope.mp
    (d.hasDerivAt.hasDerivWithinAt (s := Ici 0))
  rw [Ici_sdiff_left] at l
  apply ge_of_tendsto l
  filter_upwards [self_mem_nhdsWithin,h.filter_mono nhdsWithin_le_nhds] with t ht hp
  rw [slope_def_field,e,sub_zero,sub_zero]
  exact div_nonneg (hp (le_of_lt ht)) (le_of_lt ht)

theorem CornerGerm.positive {f : Plane → Plane} (h : CornerGerm f) :
    0 < deriv (fun x => (f (x,0)).1) 0 ∧ 0 < deriv (fun y => (f (0,y)).2) 0 := by
  obtain ⟨g,cg,inv⟩ := h.reverse
  let L := fderiv ℝ f 0
  let M := fderiv ℝ g 0
  have df : HasFDerivAt f L 0 := (h.smooth.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  have dg : HasFDerivAt g M (f 0) := h.center.symm ▸
    (cg.differentiableAt (by simp)).hasFDerivAt
  have i := hasDerivAt_id' (0:ℝ)
  have z := hasDerivAt_const (0:ℝ) (0:ℝ)
  have dx : HasDerivAt (fun t => f (t,0)) (L (1,0)) 0 :=
    df.comp_hasDerivAt (f := fun t : ℝ => (t,(0:ℝ))) 0 (i.prodMk z)
  have dy : HasDerivAt (fun t => f (0,t)) (L (0,1)) 0 :=
    df.comp_hasDerivAt (f := fun t : ℝ => ((0:ℝ),t)) 0 (z.prodMk i)
  have recover {a : ℝ → Plane} {v : Plane} (az : a 0 = 0)
      (d : HasDerivAt a v 0) (eq : ∀ᶠ t in 𝓝 (0:ℝ), 0 ≤ t → g (f (a t)) = a t) :
      M (L v) = v := by
    have de := (dg.comp 0 df).comp_hasDerivAt_of_eq 0 d az.symm
    apply (uniqueDiffWithinAt_Ici (0:ℝ)).eq_deriv _ _ d.hasDerivWithinAt
    apply de.hasDerivWithinAt.congr_of_eventuallyEq
    · filter_upwards [self_mem_nhdsWithin,eq.filter_mono nhdsWithin_le_nhds] with t ht he
      exact (he ht).symm
    exact (eq.self_of_nhds le_rfl).symm
  have ex := recover (a := fun x => (x,0)) rfl (i.prodMk z) (by filter_upwards [inv] with t ht h0; exact (ht h0).1)
  have ey := recover rfl (z.prodMk i) (by filter_upwards [inv] with t ht h0; exact (ht h0).2)
  have dy1 : HasDerivAt (fun t => (f (0,t)).1) (L (0,1)).1 0 :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 dy
  have dy2 : HasDerivAt (fun t => (f (0,t)).2) (L (0,1)).2 0 :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 dy
  have dx1 : HasDerivAt (fun t => (f (t,0)).1) (L (1,0)).1 0 :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 dx
  have w : (L (0,1)).1 = 0 := by
    apply (uniqueDiffWithinAt_Ici (0:ℝ)).eq_deriv _ _ z.hasDerivWithinAt
    apply dy1.hasDerivWithinAt.congr_of_eventuallyEq
    · filter_upwards [self_mem_nhdsWithin,h.wall.filter_mono nhdsWithin_le_nhds] with t ht he
      exact (he ht).1.symm
    exact (h.wall.self_of_nhds le_rfl).1.symm
  have u : 0 ≤ (L (1,0)).1 := by
    rw [← dx1.deriv]
    exact right_deriv dx1.differentiableAt (congrArg Prod.fst h.center) h.inward
  have v : 0 ≤ (L (0,1)).2 := by
    rw [← dy2.deriv]
    apply right_deriv dy2.differentiableAt (congrArg Prod.snd h.center)
    filter_upwards [h.wall] with t ht h0
    exact (ht h0).2
  rw [dx1.deriv,dy2.deriv]
  have vp : 0 < (L (0,1)).2 := by
    apply v.lt_of_ne
    intro e
    rw [show L (0,1) = 0 from Prod.ext w e.symm,map_zero] at ey
    exact zero_ne_one (congrArg Prod.snd ey)
  refine ⟨u.lt_of_ne ?_,vp⟩
  intro e
  let a := (L (1,0)).2 / (L (0,1)).2
  have ae : L (1,0) = a • L (0,1) := by
    apply Prod.ext
    · simp [w,← e]
    exact (div_mul_cancel₀ _ vp.ne').symm
  rw [ae,map_smul,ey] at ex
  simpa using congrArg Prod.fst ex

theorem CornerGerm.axis {f : Plane → Plane} (h : CornerGerm f) :
    ∀ᶠ y in 𝓝 (0:ℝ), ContDiffAt ℝ ∞ (fun t => (f (0,t)).2) y ∧
      0 < deriv (fun t => (f (0,t)).2) y := by
  have t : Tendsto (fun x : ℝ => ((0:ℝ),x)) (𝓝 0) (𝓝 0) :=
    continuousAt_const.prodMk_nhds continuousAt_id
  have r : ∀ᶠ p in 𝓝 (0:Plane), Regular (fun p => (f p).2) p :=
    regular_near (h.smooth.mono fun _ hp => hp.snd) h.positive.2
  filter_upwards [t.eventually r] with y hy
  exact ⟨hy.1.comp y (contDiffAt_const.prodMk contDiffAt_id),hy.2⟩

structure Matched (R : ℝ) (l k : Plane ≃ₜ Plane) : Prop where
  left : Adjustment R l
  right : Adjustment R k
  wall : ∀ y : ℝ, 0 ≤ y → l (0,y) = k (0,y)
  origin : k 0 = 0
  free : ∀ x y, 0 ≤ x → (0 ≤ (k (x,y)).2 ↔ 0 ≤ y) ∧ ((k (x,y)).2 ≤ 0 ↔ y ≤ 0)

/-- Simultaneously realize the two coordinate changes, with support in any
prescribed open square, preserving the wall identification everywhere. -/
theorem extendCorners {f g : Plane → Plane} (hr : 0 < R)
    (hf : CornerGerm f) (hg : CornerGerm g)
    (wall : ∀ᶠ y in 𝓝 (0:ℝ), (f (0,y)).1 = 0)
    (free : ∀ᶠ x in 𝓝 (0:ℝ), 0 ≤ x → (g (x,0)).2 = 0)
    (meet : ∀ᶠ y in 𝓝 (0:ℝ), 0 ≤ y → (f (0,y)).2 = (g (0,y)).2) :
    ∃ l k, Matched R l k ∧ l =ᶠ[𝓝 (0:Plane)] f ∧
      ∀ᶠ p in 𝓝 (0:Plane), 0 ≤ p.2 → k p = g p := by
  obtain ⟨F,G,⟨cF,dF,eF,zF⟩,⟨cG,dG,eG,zG⟩,eq⟩ :=
    sharedAxis hr (congrArg Prod.snd hf.center) (congrArg Prod.snd hg.center)
      hf.axis hg.axis meet
  have a : F 0 = 0 := eF.eq_of_nhds.trans (congrArg Prod.snd hf.center)
  have b : G 0 = 0 := eG.eq_of_nhds.trans (congrArg Prod.snd hg.center)
  obtain ⟨l,hl,wl,_,el⟩ := adjust (A := fun p => (f p).1) (B := fun p => (f p).2)
    (P := fun _ => False) hr (hf.smooth.mono fun _ hp => hp.fst)
    (hf.smooth.mono fun _ hp => hp.snd) hf.positive.1 cF dF zF a eF.symm
    (Eventually.of_forall fun _ => False.elim)
  obtain ⟨k,hk,wk,fr,ek⟩ := adjust (A := fun p => (g p).1) (B := fun p => (g p).2)
    (P := fun x => 0 ≤ x) hr (hg.smooth.mono fun _ hp => hp.fst)
    (hg.smooth.mono fun _ hp => hp.snd) hg.positive.1 cG dG zG b eG.symm free
  refine ⟨l,k,⟨hl,hk,fun y hy => by rw [wl,wk,eq y hy],
    (wk 0).trans (Prod.ext rfl b),fr⟩,?_,?_⟩
  · filter_upwards [el,(continuous_snd.continuousAt (x := (0:Plane))).eventually wall] with p hp hz
    exact hp hz
  filter_upwards [ek,(continuous_snd.continuousAt (x := (0:Plane))).eventually hg.wall] with p hp hz h
  exact hp (hz h).1

open ModelData
local instance signFinite : Finite (Sphere 1) := by
  let i := fun x : Sphere 1 => x.val 0
  have s : range i ⊆ ({1,-1} : Set ℝ) := by
    rintro _ ⟨x,rfl⟩
    exact eq_or_eq_neg_of_sq_eq_sq _ _ (by simpa only [one_pow] using sign_sq x)
  have inj : Function.Injective i := by
    intro x y e
    apply Subtype.ext
    ext j
    fin_cases j
    exact e
  let : Finite (range i) := (((finite_singleton _).insert _).subset s).to_subtype
  exact Finite.of_injective (Set.rangeFactorization i) (Set.rangeFactorization_injective.mpr inj)


structure LocalPlots {T : Type*} [TopologicalSpace T] (Q : Plots T) : Prop where
  cont : ∀ {n} {s : Set (Euclidean n)} {f : s → T} {x}, Q s f x → ContinuousAt f x
  cong : ∀ {n} {s : Set (Euclidean n)} {f g : s → T} {x},
    f =ᶠ[𝓝 x] g → (Q s f x ↔ Q s g x)

theorem handleLocal : LocalPlots (handlePlots 1 1) := by
  constructor
  · rintro n s f x ⟨U,o,m,F,c,e⟩
    have t := ((c.continuousOn.continuousAt (o.mem_nhds m)).comp
      (continuous_subtype_val.continuousAt (x := x))).congr e
    exact (IsInducing.subtypeVal.continuousAt_iff.mpr t.fst).prodMk_nhds
      (IsInducing.subtypeVal.continuousAt_iff.mpr t.snd)
  · intro n s f g x e
    constructor
    · rintro ⟨U,o,m,F,c,t⟩
      exact ⟨U,o,m,F,c,t.trans (e.fun_comp _)⟩
    · rintro ⟨U,o,m,F,c,t⟩
      exact ⟨U,o,m,F,c,t.trans (e.symm.fun_comp _)⟩

theorem bodyLocal (W : Body.{u} 2) : LocalPlots (charts W.smooth) :=
  ⟨fun h => h.1,fun e => DGlue.chartsCongr W.smooth e⟩

theorem patch {T : Type u} [TopologicalSpace T] [T2Space T]
    {U : Type*} [TopologicalSpace U] {Q : Plots T} {B : Plots U}
    (localQ : LocalPlots Q) {j : U → T} (hj : openProduct B Q j)
    (e : U ≃ₜ U) (he : ∀ p, matchesAt B B e p)
    {K : Set U} (ck : IsCompact K) (fixed : ∀ p, p ∉ K → e p = p) :
    ∃ E : T ≃ₜ T, (∀ p, matchesAt Q Q E p) ∧
      (∀ p, E (j p) = j (e p)) ∧ (∀ x, x ∉ range j → E x = x) := by
  classical
  let i := Equiv.ofInjective j hj.1.injective
  let F := (show Equiv.Perm U from e.toEquiv).extendDomain i
  have on (p : U) : F (j p) = j (e p) := (show Equiv.Perm U from e.toEquiv).extendDomain_apply_image i p
  have off (x) (hx : x ∉ range j) : F x = x := (show Equiv.Perm U from e.toEquiv).extendDomain_apply_not_subtype i hx
  have near (x) (hx : x ∉ range j) : F =ᶠ[𝓝 x] id := by
    filter_upwards [(ck.image hj.1.continuous).isClosed.isOpen_compl.mem_nhds
      (show x ∉ j '' K from fun h => hx (image_subset_range _ _ h))] with y hy
    by_cases m : y ∈ range j
    · obtain ⟨p,rfl⟩ := m
      rw [on,fixed p (fun h => hy ⟨p,h,rfl⟩)]
      rfl
    exact off _ m
  have cf : Continuous F := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases m : x ∈ range j
    · obtain ⟨p,rfl⟩ := m
      apply hj.1.continuousAt_iff.mp
      rw [show F ∘ j = j ∘ e from funext on]
      exact (hj.1.continuous.comp e.continuous).continuousAt
    exact continuousAt_id.congr (near _ m).symm
  have ci : Continuous F.symm := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases m : x ∈ range j
    · obtain ⟨p,rfl⟩ := m
      apply hj.1.continuousAt_iff.mp
      have back : F.symm ∘ j = j ∘ e.symm := by
        ext1 t
        apply F.injective
        simp only [Function.comp_apply,F.apply_symm_apply,on,e.apply_symm_apply]
      rw [back]
      exact (hj.1.continuous.comp e.symm.continuous).continuousAt
    apply continuousAt_id.congr
    filter_upwards [near _ m] with y hy
    exact F.eq_symm_apply.mpr hy
  let E : T ≃ₜ T := ⟨F,cf,ci⟩
  refine ⟨E,?_,on,off⟩
  intro p n s f x hx
  have back (h : Q s (E ∘ f) x) : ContinuousAt f x :=
    E.isEmbedding.isInducing.continuousAt_iff.mpr (localQ.cont h)
  by_cases c : ContinuousAt f x
  · by_cases m : f x ∈ range j
    · obtain ⟨a,ha⟩ := m
      let : Nonempty U := ⟨a⟩
      let g := Function.invFun j ∘ f
      have eq : j ∘ g =ᶠ[𝓝 x] f :=
        (c.eventually (hj.1.isOpen_range.eventually_mem ⟨a,ha⟩)).mono fun _ h => Function.invFun_eq h
      have last : j ∘ (e ∘ g) =ᶠ[𝓝 x] E ∘ f :=
        (show j ∘ (e ∘ g) =ᶠ[𝓝 x] E ∘ (j ∘ g) from Eventually.of_forall fun y => (on (g y)).symm).trans (eq.fun_comp E)
      exact (localQ.cong eq).symm.trans ((hj.2 _ n s g x rfl).symm.trans
        ((he _ n s g x rfl).trans ((hj.2 _ n s (e ∘ g) x rfl).trans (localQ.cong last))))
    exact (localQ.cong (show E ∘ f =ᶠ[𝓝 x] f from c.eventually (near _ m))).symm
  exact iff_of_false (fun h => c (localQ.cont h)) (fun h => c (back h))

abbrev Corners := Rim 1 1

theorem seam_cont {D : Set Plane} {n} {s : Set (Euclidean n)}
    {f : s → Corners × D} {x} (h : seamPlots 1 1 D s f x) : ContinuousAt f x := by
  obtain ⟨U,o,m,F,c,e⟩ := h
  have t := ((c.continuousOn.continuousAt (o.mem_nhds m)).comp
    (continuous_subtype_val.continuousAt (x := x))).congr e
  exact ((IsInducing.subtypeVal.continuousAt_iff.mpr t.fst).prodMk_nhds
    (IsInducing.subtypeVal.continuousAt_iff.mpr t.snd.fst)).prodMk_nhds
      (IsInducing.subtypeVal.continuousAt_iff.mpr t.snd.snd)

theorem seam_post {D : Set Plane} {n} {s : Set (Euclidean n)}
    {f g : s → Corners × D} {x} (h : seamPlots 1 1 D s f x)
    {e : Corners → Plane ≃ₜ Plane} (c : ∀ r, ContDiff ℝ ∞ (e r))
    (eq : ∀ y, (g y).1 = (f y).1 ∧ (g y).2.val = e (f y).1 (f y).2.val) :
    seamPlots 1 1 D s g x := by
  have i : ∀ᶠ y in 𝓝 x, (f y).1 = (f x).1 :=
    (seam_cont h).fst.eventually ((isOpen_discrete {(f x).1}).eventually_mem rfl)
  obtain ⟨U,o,m,F,C,H⟩ := h
  refine ⟨U,o,m,fun y => ((F y).1,(F y).2.1,e (f x).1 (F y).2.2),
    C.fst.prodMk (C.snd.fst.prodMk ((c _).comp_contDiffOn C.snd.snd)),?_⟩
  filter_upwards [i,H] with y hy hF
  change F y.val = ((f y).1.1.val,(f y).1.2.val,(f y).2.val) at hF
  simp only [Function.comp_apply,hF,(eq y).1,(eq y).2,hy]

theorem seam_change {D : Set Plane} (e : Corners → Plane ≃ₜ Plane)
    (c : ∀ r, ContDiff ℝ ∞ (e r)) (b : ∀ r, ContDiff ℝ ∞ (e r).symm)
    (m : ∀ r p, e r p ∈ D ↔ p ∈ D) :
    ∃ E : Corners × D ≃ₜ Corners × D, (∀ p, matchesAt (seamPlots 1 1 D) (seamPlots 1 1 D) E p) ∧
      ∀ p, (E p).1 = p.1 ∧ (E p).2.val = e p.1 p.2.val := by
  let f := fun p : Corners × D => (p.1, (⟨e p.1 p.2.val,(m _ _).mpr p.2.property⟩ : D))
  let g := fun p : Corners × D => (p.1, (⟨(e p.1).symm p.2.val,(m _ _).mp
    (by rw [Homeomorph.apply_symm_apply]; exact p.2.property)⟩ : D))
  have cont (k : Corners × D → Corners × D) (l : Corners → Plane ≃ₜ Plane)
      (a : ∀ p, (k p).1 = p.1) (b : ∀ p, (k p).2.val = l p.1 p.2.val) : Continuous k := by
    apply continuous_iff_continuousAt.mpr
    intro p
    have i : ∀ᶠ y in 𝓝 p, y.1 = p.1 :=
      continuous_fst.continuousAt.eventually ((isOpen_discrete {p.1}).eventually_mem rfl)
    have C : ContinuousAt (Prod.fst ∘ k) p := continuousAt_fst.congr (Eventually.of_forall fun y => (a y).symm)
    refine C.prodMk_nhds (show ContinuousAt (Prod.snd ∘ k) p from ?_)
    apply IsInducing.subtypeVal.continuousAt_iff.mpr
    apply ((l p.1).continuous.comp continuous_snd.subtype_val).continuousAt.congr
    filter_upwards [i] with y hy
    exact (by rw [← hy]; exact (b y).symm)
  let E : Corners × D ≃ₜ Corners × D :=
    { toFun := f
      invFun := g
      left_inv := fun p => Prod.ext rfl (Subtype.ext ((e p.1).symm_apply_apply _))
      right_inv := fun p => Prod.ext rfl (Subtype.ext ((e p.1).apply_symm_apply _))
      continuous_toFun := cont f e (fun _ => rfl) (fun _ => rfl)
      continuous_invFun := cont g (fun r => (e r).symm) (fun _ => rfl) (fun _ => rfl) }
  refine ⟨E,?_,fun _ => ⟨rfl,rfl⟩⟩
  intro p n s a x _
  exact ⟨fun h => seam_post h c (fun _ => ⟨rfl,rfl⟩),
    fun h => seam_post h (e := fun r => (e r).symm) b
      (fun y => ⟨rfl,((e (a y).1).symm_apply_apply _).symm⟩)⟩

def closedSquare (R : ℝ) := Icc (-R) R ×ˢ Icc (-R) R

theorem patchCorners {T : Type u} [TopologicalSpace T] [T2Space T]
    {D : Set Plane} {Q : Plots T} (localQ : LocalPlots Q)
    {j : Corners × D → T} (hj : openProduct (seamPlots 1 1 D) Q j)
    (ck : IsCompact (D ∩ closedSquare R))
    (e : Corners → Plane ≃ₜ Plane)
    (c : ∀ r, ContDiff ℝ ∞ (e r)) (b : ∀ r, ContDiff ℝ ∞ (e r).symm)
    (m : ∀ r p, e r p ∈ D ↔ p ∈ D)
    (fixed : ∀ r p, p ∉ square R → e r p = p) :
    ∃ E : T ≃ₜ T, (∀ p, matchesAt Q Q E p) ∧
      (∀ r (p q : D), e r p.val = q.val → E (j (r,p)) = j (r,q)) ∧
      (∀ x, x ∉ range j → E x = x) := by
  obtain ⟨L,hL,eq⟩ := seam_change e c b m
  let S : Set D := {p | p.val ∈ closedSquare R}
  have cs : IsCompact S := by
    apply IsEmbedding.subtypeVal.isCompact_iff.mpr
    suffices Subtype.val '' S = D ∩ closedSquare R by rwa [this]
    ext p
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x.property,hx⟩
    exact fun hp => ⟨⟨p,hp.1⟩,hp.2,rfl⟩
  have fix : ∀ p, p ∉ (univ : Set Corners) ×ˢ S → L p = p := by
    intro p hp
    refine Prod.ext (eq p).1 (Subtype.ext ((eq p).2.trans (fixed _ _ ?_)))
    exact fun h => hp ⟨trivial,abs_le.mp h.1.le,abs_le.mp h.2.le⟩
  obtain ⟨E,hE,on,off⟩ := patch localQ hj L hL (isCompact_univ.prod cs) fix
  refine ⟨E,hE,?_,off⟩
  intro r p q h
  rw [on]
  exact congrArg j (Prod.ext (eq _).1 (Subtype.ext ((eq (r,p)).2.trans h)))

theorem sq_iff (p : Plane) (t : ℝ) : p ∈ square t ↔ dist p 0 < t := by
  rw [Prod.dist_eq,max_lt_iff]
  simp [square]

theorem Adjustment.square_iff {e : Plane ≃ₜ Plane} (h : Adjustment R e)
    {s : ℝ} (lt : R < s) (p : Plane) : e p ∈ square s ↔ p ∈ square s := by
  have mono : square R ⊆ square s := fun _ hp => ⟨hp.1.trans lt,hp.2.trans lt⟩
  by_cases hp : p ∈ square R
  · have he : e p ∈ square R := by
      by_contra n
      exact n ((e.injective (h.fixed (e p) n)).symm ▸ hp)
    exact iff_of_true (mono he) (mono hp)
  rw [h.fixed _ hp]

def flip : Plane ≃ₜ Plane :=
  { toFun p := (-p.1,p.2)
    invFun p := (-p.1,p.2)
    left_inv p := by simp
    right_inv p := by simp
    continuous_toFun := continuous_fst.neg.prodMk continuous_snd
    continuous_invFun := continuous_fst.neg.prodMk continuous_snd }

theorem flip_flip (p : Plane) : flip (flip p) = p := flip.symm_apply_apply p
theorem flip_square (p : Plane) (s : ℝ) : flip p ∈ square s ↔ p ∈ square s := by
  change (|-p.1| < s ∧ |p.2| < s) ↔ _
  rw [abs_neg]
  rfl

def reflected (e : Plane ≃ₜ Plane) := flip.trans (e.trans flip)

variable {l k : Plane ≃ₜ Plane} {s : ℝ}

theorem Matched.left_mem (h : Matched R l k) (lt : R < s) (p : Plane) :
    l p ∈ leftHalf s ↔ p ∈ leftHalf s :=
  and_congr (h.left.square_iff lt p) (h.left.side p).1

theorem Matched.right_mem (h : Matched R l k) (lt : R < s) (p : Plane) :
    reflected k p ∈ quadrant s ↔ p ∈ quadrant s := by
  change (flip (k (flip p)) ∈ square s ∧ -(k (flip p)).1 ≤ 0 ∧ 0 ≤ (k (flip p)).2) ↔
    p ∈ square s ∧ p.1 ≤ 0 ∧ 0 ≤ p.2
  rw [flip_square,h.right.square_iff lt,flip_square,neg_nonpos,(h.right.side _).1]
  change (_ ∧ 0 ≤ -p.1 ∧ _) ↔ _
  rw [neg_nonneg]
  exact and_congr_right fun _ => and_congr_right fun hp => (h.free (-p.1) p.2 (neg_nonneg.mpr hp)).1

theorem Matched.right_wall (h : Matched R l k) (p : Plane) :
    (reflected k p).1 = 0 ↔ p.1 = 0 := by
  change -(k (flip p)).1 = 0 ↔ _
  rw [neg_eq_zero,le_antisymm_iff,(h.right.side _).1,(h.right.side _).2,← le_antisymm_iff]
  exact neg_eq_zero

theorem Matched.right_free (h : Matched R l k) (p : Plane) (hp : p.1 ≤ 0) :
    (reflected k p).2 = 0 ↔ p.2 = 0 := by
  have a := h.free (-p.1) p.2 (neg_nonneg.mpr hp)
  exact (le_antisymm_iff.trans (and_congr a.2 a.1)).trans le_antisymm_iff.symm

theorem Matched.agree (h : Matched R l k) (p : Plane) (hx : p.1 = 0) (hy : 0 ≤ p.2) :
    l p = reflected k p := by
  have e : flip p = p := Prod.ext (by change -p.1 = _; simp [hx]) rfl
  have w : l p = k p := by
    convert h.wall p.2 hy using 2 <;> exact Prod.ext hx rfl
  have z := (h.right_wall p).mpr hx
  change -(k (flip p)).1 = 0 at z
  rw [e,neg_eq_zero] at z
  change l p = flip (k (flip p))
  rw [e,w]
  exact Prod.ext (by change (k p).1 = -(k p).1; simp [z]) rfl

theorem compactCuts (lt : R < s) :
    IsCompact (leftHalf s ∩ closedSquare R) ∧ IsCompact (quadrant s ∩ closedSquare R) := by
  have sub : closedSquare R ⊆ square s :=
    fun _ h => ⟨(abs_le.mpr h.1).trans_lt lt,(abs_le.mpr h.2).trans_lt lt⟩
  have c : IsCompact (closedSquare R) := isCompact_Icc.prod isCompact_Icc
  have t (B : Set Plane) (b : IsClosed B) : IsCompact ((square s ∩ B) ∩ closedSquare R) := by
    rw [inter_assoc,inter_eq_self_of_subset_right (inter_subset_right.trans sub)]
    exact c.inter_left b
  exact ⟨t _ (isClosed_le continuous_const continuous_fst),
    t _ ((isClosed_le continuous_fst continuous_const).inter
      (isClosed_le continuous_const continuous_snd))⟩

variable {W Y : Body.{u} 2} {a : Wall 1 1 → W.X} (A : Attachment W Y a)

theorem wall_inj : Function.Injective (@wall 1 1) := by
  intro p q h
  exact Prod.ext (Subtype.ext (congrArg (fun t : Handle 1 1 => t.1.val) h)) (congrArg (fun t : Handle 1 1 => t.2) h)

theorem common (r : Corners) (p : leftHalf A.rounding.radius)
    (q : quadrant A.rounding.radius) (e : p.val = q.val) :
    A.old (A.rounding.left (r,p)) = A.block (A.rounding.right (r,q)) := by
  rw [A.rounding.oldChart,A.rounding.blockChart]
  exact congrArg A.rounding.chart (Prod.ext rfl (congrArg A.rounding.change (Subtype.ext e)))

theorem centers (r : Corners) (p : leftHalf A.rounding.radius) (hp : p.val = 0) :
    A.rounding.left (r,p) = a (rim r) := by
  let q : quadrant A.rounding.radius := ⟨p.val,p.property.1,by rw [hp]; exact ⟨le_rfl,le_rfl⟩⟩
  apply A.oldEmb.injective
  rw [common A r p q rfl,A.rounding.center (r,q) hp]
  exact ((A.meet _ _).mpr ⟨rim r,rfl,rfl⟩).symm

theorem smallSupport : ∃ R : ℝ, 0 < R ∧ R < A.rounding.radius ∧
    ∀ r (p : leftHalf A.rounding.radius), p.val ∈ square R →
      ∀ z, A.rounding.left (r,p) = a z → wall z ∈ range A.rounding.right := by
  have hr := A.rounding.pos.trans A.rounding.small
  let p : leftHalf A.rounding.radius := ⟨0,by
    exact ⟨(sq_iff _ _).mpr (by simpa),le_rfl⟩⟩
  let q : quadrant A.rounding.radius := ⟨0,p.property.1,le_rfl,le_rfl⟩
  have hw : Continuous (@wall 1 1) :=
    ((continuous_fst.subtype_val).subtype_mk _).prodMk continuous_snd
  have neigh (r : Corners) : ∀ᶠ t in 𝓝 p, ∀ z,
      A.rounding.left (r,t) = a z → wall z ∈ range A.rounding.right := by
    have near := (A.rounding.rightProduct.1.isOpen_range.preimage hw).mem_nhds
      (show rim r ∈ wall ⁻¹' range A.rounding.right from ⟨(r,q),A.rounding.center _ rfl⟩)
    obtain ⟨S,hS,hs⟩ := (A.foot.2.2.1.isInducing.nhds_eq_comap (rim r) ▸ near :
      wall ⁻¹' range A.rounding.right ∈ comap a (𝓝 (a (rim r))))
    have h : Continuous (fun t => A.rounding.left (r,t)) :=
      A.rounding.leftProduct.1.continuous.comp (continuous_const.prodMk continuous_id)
    rw [← centers A r p rfl] at hS
    filter_upwards [h.continuousAt.eventually hS] with t ht z e
    exact hs (show a z ∈ S from e ▸ ht)
  obtain ⟨ε,he,sub⟩ := Metric.mem_nhds_iff.mp (eventually_all.mpr neigh)
  obtain ⟨R,hR,hlt⟩ := exists_between (lt_min hr he)
  refine ⟨R,hR,(lt_min_iff.mp hlt).1,fun r t ht => ?_⟩
  exact sub (show t ∈ Metric.ball p ε from ((sq_iff _ _).mp ht).trans (lt_min_iff.mp hlt).2) r

structure Installed (D : W.X ≃ₜ W.X) (K : Handle 1 1 ≃ₜ Handle 1 1)
    (L H : Corners → Plane ≃ₜ Plane) : Prop where
  disk : ∀ p, matchesAt (charts W.smooth) (charts W.smooth) D p
  band : ∀ p, matchesAt (handlePlots 1 1) (handlePlots 1 1) K p
  left : ∀ r (p q : leftHalf A.rounding.radius), L r p.val = q.val →
    D (A.rounding.left (r,p)) = A.rounding.left (r,q)
  right : ∀ r (p q : quadrant A.rounding.radius), reflected (H r) p.val = q.val →
    K (A.rounding.right (r,p)) = A.rounding.right (r,q)
  offLeft : ∀ x, x ∉ range A.rounding.left → D x = x
  offRight : ∀ x, x ∉ range A.rounding.right → K x = x

theorem install {L H : Corners → Plane ≃ₜ Plane}
    (M : ∀ r, Matched R (L r) (H r)) (lt : R < A.rounding.radius) :
    ∃ D K, Installed A D K L H := by
  let : T2Space W.X := W.smooth.topologicalManifold.hausdorff
  obtain ⟨D,hd,dl,doff⟩ := patchCorners (bodyLocal W) A.rounding.leftProduct
    (compactCuts lt).1 L (fun r => (M r).left.smooth) (fun r => (M r).left.inverse)
    (fun r => (M r).left_mem lt) (fun r => (M r).left.fixed)
  have cf : ContDiff ℝ ∞ flip := contDiff_fst.neg.prodMk contDiff_snd
  obtain ⟨K,hk,kr,koff⟩ := patchCorners handleLocal A.rounding.rightProduct
    (compactCuts lt).2 (fun r => reflected (H r))
    (fun r => cf.comp ((M r).right.smooth.comp cf))
    (fun r => cf.comp ((M r).right.inverse.comp cf))
    (fun r => (M r).right_mem lt) (by
      intro r p hp
      change flip (H r (flip p)) = p
      rw [(M r).right.fixed _ (mt (flip_square p R).mp hp),flip_flip])
  exact ⟨D,K,hd,hk,dl,kr,doff,koff⟩

theorem inv_match {T : Type*} [TopologicalSpace T] {Q : Plots T} {e : T ≃ₜ T}
    (h : ∀ p, matchesAt Q Q e p) (p) : matchesAt Q Q e.symm p := by
  intro n s f x _
  have t := h _ n s (e.symm ∘ f) x rfl
  rw [show e ∘ (e.symm ∘ f) = f from funext fun _ => e.apply_symm_apply _] at t
  exact t.symm

theorem inv_image {T : Type*} [TopologicalSpace T] {e : T ≃ₜ T} {S : Set T}
    (h : ∀ p, e p ∈ S ↔ p ∈ S) : e.symm '' S = S := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact (h _).mp (by simpa using hy)
  exact fun hx => ⟨e x,(h _).mpr hx,e.symm_apply_apply _⟩

variable {A} {D : W.X ≃ₜ W.X} {K : Handle 1 1 ≃ₜ Handle 1 1}
  {L H : Corners → Plane ≃ₜ Plane}

theorem Installed.seam (I : Installed A D K L H)
    (M : ∀ r, Matched R (L r) (H r)) (lt : R < A.rounding.radius)
    (near : ∀ r (p : leftHalf A.rounding.radius), p.val ∈ square R →
      ∀ z, A.rounding.left (r,p) = a z → wall z ∈ range A.rounding.right)
    (z : Wall 1 1) : A.old (D (a z)) = A.block (K (wall z)) := by
  by_cases hz : wall z ∈ range A.rounding.right
  · obtain ⟨⟨r,q⟩,eq⟩ := hz
    have x := (A.rounding.rightWall (r,q)).mp ⟨z,eq.symm⟩
    let p : leftHalf A.rounding.radius := ⟨q.val,q.property.1,x.ge⟩
    have l : A.rounding.left (r,p) = a z := A.oldEmb.injective
      ((common A r p q rfl).trans ((congrArg A.block eq).trans
        ((A.meet _ _).mpr ⟨z,rfl,rfl⟩).symm))
    let p' : leftHalf A.rounding.radius := ⟨L r p.val,((M r).left_mem lt _).mpr p.property⟩
    let q' : quadrant A.rounding.radius :=
      ⟨reflected (H r) q.val,((M r).right_mem lt _).mpr q.property⟩
    rw [← l,← eq,I.left r p p' rfl,I.right r q q' rfl]
    exact common A r _ _ ((M r).agree q.val x q.property.2.2)
  rw [I.offRight _ hz]
  suffices D (a z) = a z by rw [this]; exact (A.meet _ _).mpr ⟨z,rfl,rfl⟩
  by_cases h : a z ∈ range A.rounding.left
  · obtain ⟨⟨r,p⟩,e⟩ := h
    have n : p.val ∉ square R := fun hp => hz (near r p hp z e)
    rw [← e]
    exact I.left r p p ((M r).left.fixed _ n)
  exact I.offLeft _ h

theorem Installed.boundary (I : Installed A D K L H)
    (M : ∀ r, Matched R (L r) (H r)) (lt : R < A.rounding.radius)
    (x : W.X) : D x ∈ boundary W.smooth ↔ x ∈ boundary W.smooth := by
  by_cases h : x ∈ range A.rounding.left
  · obtain ⟨⟨r,p⟩,rfl⟩ := h
    let q : leftHalf A.rounding.radius := ⟨L r p.val,((M r).left_mem lt _).mpr p.property⟩
    rw [I.left r p q rfl,A.rounding.leftFace,A.rounding.leftFace]
    have t := (M r).left.side p.val
    exact le_antisymm_iff.trans ((and_congr t.2 t.1).trans le_antisymm_iff.symm)
  rw [I.offLeft _ h]

theorem Installed.faces (I : Installed A D K L H)
    (M : ∀ r, Matched R (L r) (H r)) (lt : R < A.rounding.radius)
    (x : Handle 1 1) : (K x ∈ range wall ↔ x ∈ range wall) ∧
      (K x ∈ freeFace 1 1 ↔ x ∈ freeFace 1 1) := by
  by_cases h : x ∈ range A.rounding.right
  · obtain ⟨⟨r,p⟩,rfl⟩ := h
    let q : quadrant A.rounding.radius :=
      ⟨reflected (H r) p.val,((M r).right_mem lt _).mpr p.property⟩
    rw [I.right r p q rfl,A.rounding.rightWall,A.rounding.rightWall,
      A.rounding.rightFree,A.rounding.rightFree]
    exact ⟨(M r).right_wall _,(M r).right_free _ p.property.2.1⟩
  simp [I.offRight _ h]

/-- Local model expressed in the actual chart coordinates. -/
structure ModelGerms (A : Attachment W Y a) (b : Prop) [Decidable b]
    (d : Disk 2 ≃ₜ W.X) (r : Corners) (f g : Plane → Plane) : Prop where
  left : CornerGerm f
  right : CornerGerm g
  wall : ∀ᶠ y in 𝓝 (0:ℝ), (f (0,y)).1 = 0
  free : ∀ᶠ x in 𝓝 (0:ℝ), 0 ≤ x → (g (x,0)).2 = 0
  meet : ∀ᶠ y in 𝓝 (0:ℝ), 0 ≤ y → (f (0,y)).2 = (g (0,y)).2
  disk : ∀ᶠ p in 𝓝 (0:Plane), 0 ≤ p.1 → ∀ q : leftHalf A.rounding.radius,
    q.val = f p → (d.symm (A.rounding.left (r,q))).val = diskVec b r p.1 p.2
  band : ∀ᶠ p in 𝓝 (0:Plane), 0 ≤ p.1 → 0 ≤ p.2 → ∀ q : quadrant A.rounding.radius,
    q.val = flip (g p) → let z := A.rounding.right (r,q)
    (z.1.val,z.2.val) = bandVec r (-p.1) p.2

theorem fit_of_germs (A : Attachment W Y a) (b : Prop) [Decidable b]
    (d : Disk 2 ≃ₜ W.X) (hd : Param W d) (foot : ∀ z, d (standard b z) = a z)
    (germs : ∀ r, ∃ f g, ModelGerms A b d r f g) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < min A.rounding.radius (1/100) ∧
      ∃ d' k, Fitted A b ρ d' k := by
  obtain ⟨R,hr,lt,near⟩ := smallSupport A
  choose f g h using germs
  choose L H M dl dr using fun r =>
    extendCorners hr (h r).left (h r).right (h r).wall (h r).free (h r).meet
  obtain ⟨D,K,I⟩ := install A M lt
  let d' := d.trans D.symm
  have good : ∀ᶠ p in 𝓝 (0:Plane), ∀ r,
      L r p = f r p ∧ (0 ≤ p.2 → H r p = g r p) ∧
      (0 ≤ p.1 → ∀ q : leftHalf A.rounding.radius, q.val = f r p →
        (d.symm (A.rounding.left (r,q))).val = diskVec b r p.1 p.2) ∧
      (0 ≤ p.1 → 0 ≤ p.2 → ∀ q : quadrant A.rounding.radius, q.val = flip (g r p) →
        let z := A.rounding.right (r,q)
        (z.1.val,z.2.val) = bandVec r (-p.1) p.2) :=
    eventually_all.mpr fun r => (dl r).and ((dr r).and ((h r).disk.and (h r).band))
  obtain ⟨ε,he,sub⟩ := Metric.mem_nhds_iff.mp good
  obtain ⟨ρ,hρ,hh⟩ := exists_between (lt_min (lt_min (hr.trans lt)
    (by norm_num : (0:ℝ) < 1/100)) he)
  refine ⟨ρ,hρ,(lt_min_iff.mp hh).1,d',K.symm,⟨⟨?_,?_⟩,inv_match I.band,
    inv_image (fun x => (I.faces M lt x).1),inv_image (fun x => (I.faces M lt x).2),?_,?_,?_⟩⟩
  · intro p n s u x e
    exact (hd.1 p n s u x e).trans (inv_match I.disk _ n s (d ∘ u) x rfl)
  · intro p
    rw [← I.boundary M lt]
    change D (D.symm (d p)) ∈ _ ↔ _
    rw [D.apply_symm_apply]
    exact hd.2 _
  · intro z w
    change D.symm (d (standard b z)) = a w ↔ K.symm (wall z) = wall w
    rw [foot,D.symm_apply_eq,K.symm_apply_eq,← A.oldEmb.injective.eq_iff,
      I.seam M lt near w,← A.blockEmb.injective.eq_iff]
    rw [(A.meet _ _).mpr ⟨z,rfl,rfl⟩]
  · intro r p hp
    have u := sub (show p.val ∈ Metric.ball (0:Plane) ε from
      ((sq_iff _ _).mp hp).trans (lt_min_iff.mp hh).2) r
    let q : leftHalf A.rounding.radius := ⟨L r p.val,((M r).left_mem lt _).mpr p.property⟩
    change (d.symm (D _)).val = _
    rw [I.left r p q rfl]
    exact u.2.2.1 p.property.2 q u.1
  intro r p hp
  have u := sub (show flip p.val ∈ Metric.ball (0:Plane) ε from
    ((sq_iff _ _).mp ((flip_square _ _).mpr hp)).trans (lt_min_iff.mp hh).2) r
  let q : quadrant A.rounding.radius :=
    ⟨reflected (H r) p.val,((M r).right_mem lt _).mpr p.property⟩
  have t := u.2.2.2 (neg_nonneg.mpr p.property.2.1) p.property.2.2 q
    (congrArg flip (u.2.1 p.property.2.2))
  change ((K (A.rounding.right (r,p))).1.val,(K (A.rounding.right (r,p))).2.val) = _
  rw [I.right r p q rfl]
  change _ = bandVec r (- -p.val.1) p.val.2 at t
  rwa [neg_neg] at t

section Reading
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def pack (p : Plane) : Euclidean 2 := ![p.1,p.2]
def unpack (z : Euclidean 2) : Plane := (z 0,z 1)

theorem pack_smooth : ContDiff ℝ ∞ pack := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact contDiff_fst
  exact contDiff_snd

theorem unpack_smooth : ContDiff ℝ ∞ unpack :=
  by unfold unpack; fun_prop

def SmoothNear (M : Plane → E) := ∀ᶠ p in 𝓝 (0:Plane), ContDiffAt ℝ ∞ M p

theorem readAmbient {U : Set (Euclidean 2)} (h0 : pack 0 ∈ U)
    {f : U → E} (h : ambient id U f ⟨pack 0,h0⟩) :
    ∃ F : Plane → E, SmoothNear F ∧
      ∀ᶠ p in 𝓝 (0:Plane), ∀ hp : pack p ∈ U, F p = f ⟨pack p,hp⟩ := by
  obtain ⟨V,o,m,g,c,e⟩ := h
  refine ⟨g ∘ pack,?_,?_⟩
  · filter_upwards [pack_smooth.continuous.continuousAt.eventually (o.eventually_mem m)] with p hp
    exact (c.contDiffAt (o.mem_nhds hp)).comp p pack_smooth.contDiffAt
  obtain ⟨S,hS,hs⟩ := (IsInducing.subtypeVal.nhds_eq_comap (⟨pack 0,h0⟩ : U) ▸ e :
    {x : U | g x.val = f x} ∈ comap Subtype.val (𝓝 (pack 0)))
  filter_upwards [pack_smooth.continuous.continuousAt.eventually hS] with p hp h
  exact hs (show (⟨pack p,h⟩ : U) ∈ Subtype.val ⁻¹' S from hp)

theorem plotModel {M : Plane → E} (c : SmoothNear M)
    {U : Set (Euclidean 2)} (h0 : pack 0 ∈ U) :
    ambient id U (fun x => M (unpack x.val)) ⟨pack 0,h0⟩ := by
  obtain ⟨S,sub,o,m⟩ := mem_nhds_iff.mp c
  refine ⟨unpack ⁻¹' S,o.preimage unpack_smooth.continuous,m,M ∘ unpack,?_,
    Eventually.of_forall fun _ => rfl⟩
  intro x hx
  exact ((show ContDiffAt ℝ ∞ M (unpack x) from sub hx).comp x
    unpack_smooth.contDiffAt).contDiffWithinAt

variable {T : Type u} [TopologicalSpace T] {D : Set Plane}
    {j : Corners × D → T} {i : T → E} {r : Corners}

structure ReadChart (j : Corners × D → T) (i : T → E) : Prop where
  emb : IsEmbedding i
  openRange : IsOpenEmbedding j
  plots : ∀ {n} (s : Set (Euclidean n)) (f : s → Corners × D) (x : s),
    seamPlots 1 1 D s f x ↔ ambient i s (j ∘ f) x

theorem ReadChart.forward (h : ReadChart j i) (h0 : (0:Plane) ∈ D) (r : Corners) :
    ∃ F : Plane → E, SmoothNear F ∧
      ∀ᶠ p in 𝓝 (0:Plane), ∀ hp : p ∈ D, F p = i (j (r,⟨p,hp⟩)) := by
  let U := unpack ⁻¹' D
  let a : U → Corners × D := fun x => (r,⟨unpack x.val,x.property⟩)
  have hz : pack 0 ∈ U := h0
  have t : seamPlots 1 1 D U a ⟨pack 0,hz⟩ :=
    ⟨univ,isOpen_univ,trivial,fun y => (r.1.val,r.2.val,unpack y),
      (contDiff_const.prodMk (contDiff_const.prodMk unpack_smooth)).contDiffOn,
      Eventually.of_forall fun _ => rfl⟩
  exact readAmbient hz (f := i ∘ j ∘ a) ((h.plots _ _ _).mp t)

theorem ReadChart.read (h : ReadChart j i) (h0 : (0:Plane) ∈ D)
    {M : Plane → E} (c : SmoothNear M) (z : M 0 = i (j (r,⟨0,h0⟩)))
    {P : Plane → Prop} (valid : ∀ᶠ p in 𝓝 (0:Plane), P p → M p ∈ range i) :
    ∃ f : Plane → Plane, SmoothNear f ∧ f 0 = 0 ∧
      ∀ᶠ p in 𝓝 (0:Plane), P p → ∃ hp : f p ∈ D, i (j (r,⟨f p,hp⟩)) = M p := by
  let U : Set (Euclidean 2) := {x | ∃ q : D, i (j (r,q)) = M (unpack x)}
  have hz : pack 0 ∈ U := ⟨⟨0,h0⟩,z.symm⟩
  have ex (x : U) : ∃ q : D, i (j (r,q)) = M (unpack x.val) := x.property
  choose q eq using ex
  let a : U → Corners × D := fun x => (r,q x)
  have t : ambient i U (j ∘ a) ⟨pack 0,hz⟩ := by
    obtain ⟨V,o,m,g,b,e⟩ := plotModel c hz
    exact ⟨V,o,m,g,b,e.trans (Eventually.of_forall fun x => (eq x).symm)⟩
  obtain ⟨V,o,m,g,b,e⟩ := (h.plots _ _ _).mpr t
  have u : ambient id U (fun x => (q x).val) ⟨pack 0,hz⟩ :=
    ⟨V,o,m,fun y => (g y).2.2,b.snd.snd,e.mono fun _ he => congrArg (fun z => z.2.2) he⟩
  obtain ⟨f,cf,ef⟩ := readAmbient hz u
  refine ⟨f,cf,?_,?_⟩
  · rw [ef.self_of_nhds hz]
    have a := h.openRange.injective (h.emb.injective ((eq ⟨pack 0,hz⟩).trans z))
    exact congrArg (fun x : Corners × D => x.2.val) a
  have O := h.openRange.isOpenMap ({r} ×ˢ (univ : Set D))
    ((isOpen_discrete _).prod isOpen_univ)
  have near := O.mem_nhds (show j (r,⟨0,h0⟩) ∈ _ from ⟨(r,⟨0,h0⟩),⟨rfl,trivial⟩,rfl⟩)
  rw [h.emb.isInducing.nhds_eq_comap] at near
  obtain ⟨S,hs,sub⟩ := near
  rw [← z] at hs
  filter_upwards [ef,valid,c.self_of_nhds.continuousAt.eventually hs] with p ep vp sp hp
  obtain ⟨x,hx⟩ := vp hp
  obtain ⟨⟨s,y⟩,⟨es,_⟩,e'⟩ := sub (show i x ∈ S from hx.symm ▸ sp)
  change s = r at es
  subst s
  have mem : pack p ∈ U := ⟨y,(congrArg i e').trans hx⟩
  have w := ep mem
  rw [w]
  exact ⟨(q ⟨pack p,mem⟩).property,eq _⟩

def PosQuad (p : Plane) := 0 ≤ p.1 ∧ 0 ≤ p.2

theorem ReadChart.reverse (h : ReadChart j i) (h0 : (0:Plane) ∈ D)
    {M : Plane → E} {N : E → Plane}
    (c : ContDiffAt ℝ ∞ N (M 0))
    (undo : ∀ᶠ p in 𝓝 (0:Plane), N (M p) = p)
    {f : Plane → Plane} (cf : SmoothNear f) (zf : f 0 = 0)
    (eq : ∀ᶠ p in 𝓝 (0:Plane), PosQuad p → ∃ hp : f p ∈ D,
      i (j (r,⟨f p,hp⟩)) = M p) :
    ∃ g : Plane → Plane, ContDiffAt ℝ ∞ g 0 ∧
      ∀ᶠ t in 𝓝 (0:ℝ), 0 ≤ t → g (f (t,0)) = (t,0) ∧ g (f (0,t)) = (0,t) := by
  obtain ⟨F,cF,eF⟩ := h.forward h0 r
  have tf : Tendsto f (𝓝 0) (𝓝 0) := by simpa only [zf] using cf.self_of_nhds.continuousAt.tendsto
  have e : ∀ᶠ p in 𝓝 (0:Plane), PosQuad p → F (f p) = M p := by
    filter_upwards [eq,tf.eventually eF] with p hp ep a
    obtain ⟨m,t⟩ := hp a
    exact (ep m).trans t
  have z := e.self_of_nhds ⟨le_rfl,le_rfl⟩
  rw [zf] at z
  rw [← z] at c
  refine ⟨N ∘ F,c.comp 0 cF.self_of_nhds,?_⟩
  have x : Tendsto (fun t : ℝ => (t,(0:ℝ))) (𝓝 0) (𝓝 0) :=
    continuousAt_id.prodMk_nhds continuousAt_const
  have y : Tendsto (fun t : ℝ => ((0:ℝ),t)) (𝓝 0) (𝓝 0) :=
    continuousAt_const.prodMk_nhds continuousAt_id
  filter_upwards [x.eventually (e.and undo),y.eventually (e.and undo)] with t a b ht
  exact ⟨(congrArg N (a.1 ⟨ht,le_rfl⟩)).trans a.2,(congrArg N (b.1 ⟨le_rfl,ht⟩)).trans b.2⟩

end Reading

def diskRead (d : Disk 2 ≃ₜ W.X) (x : W.X) := (d.symm x).val
def bandRead (x : Handle 1 1) := (x.1.val,x.2.val)

theorem diskChart (A : Attachment W Y a) {d : Disk 2 ≃ₜ W.X} (hd : Param W d) :
    ReadChart A.rounding.left (diskRead d) := by
  refine ⟨IsEmbedding.subtypeVal.comp d.symm.isEmbedding,A.rounding.leftProduct.1,?_⟩
  intro n s f x
  have t := hd.1 _ n s (d.symm ∘ (A.rounding.left ∘ f)) x rfl
  rw [show d ∘ (d.symm ∘ (A.rounding.left ∘ f)) = A.rounding.left ∘ f from
    funext fun _ => d.apply_symm_apply _] at t
  exact (A.rounding.leftProduct.2 _ n s f x rfl).trans t.symm

theorem bandChart (A : Attachment W Y a) : ReadChart A.rounding.right bandRead :=
  ⟨IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal,A.rounding.rightProduct.1,
    fun _ _ _ => A.rounding.rightProduct.2 _ _ _ _ _ rfl⟩

def diskModel (b : Prop) [Decidable b] (r : Corners) (p : Plane) :=
  diskVec b r p.1 p.2
def bandModel (r : Corners) (p : Plane) := bandVec r (-p.1) p.2
def diskBack (x : V 2) : Plane := (1-(x 0)^2-(x 1)^2,c^2-(x 1)^2)
def bandBack (r : Corners) (x : V 1 × V 1) : Plane :=
  let v := c^2-(c*x.2 0)^2
  let X' := 2 - r.1.val 0 * x.1 0 * (2-Real.sqrt (1-(c*x.2 0)^2))
  (X'^2-(1-c^2+v),v)


theorem small : ∀ᶠ p in 𝓝 (0:Plane), p ∈ square (1/100) := by
  filter_upwards [Metric.ball_mem_nhds (0:Plane) (by norm_num : (0:ℝ) < 1/100)] with p hp
  exact (sq_iff _ _).mpr hp

theorem zsq (r : Corners) {v : ℝ} (hv : |v| < 1/100) :
    Z (r.2.val 0) v ^ 2 = c^2-v := by
  rw [Z,mul_pow,sign_sq,one_mul,Real.sq_sqrt]
  unfold c
  linarith [(abs_lt.mp hv).2]

theorem xsq {u v : ℝ} (hu : |u| < 1/100) (hv : |v| < 1/100) :
    X u v ^ 2 = 1-c^2+v-u := by
  rw [X,Real.sq_sqrt]
  unfold c
  linarith [(abs_lt.mp hu).2,(abs_lt.mp hv).1]

theorem disk_smooth (b : Prop) [Decidable b] (r : Corners) : SmoothNear (diskModel b r) := by
  filter_upwards [small] with p hp
  have a : 1-c^2+p.2-p.1 ≠ 0 := by
    unfold c
    linarith [(abs_lt.mp hp.1).2,(abs_lt.mp hp.2).1]
  have z : c^2-p.2 ≠ 0 := by unfold c; linarith [(abs_lt.mp hp.2).2]
  apply PiLp.contDiff_toLp.contDiffAt.comp p
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i
  · change ContDiffAt ℝ ∞ (fun t : Plane => r.1.val 0 * Real.sqrt (1-c^2+t.2-t.1)) p
    fun_prop (disch := assumption)
  change ContDiffAt ℝ ∞ (fun t : Plane => σ b (r.1.val 0) *
    (r.2.val 0 * Real.sqrt (c^2-t.2))) p
  fun_prop (disch := assumption)

theorem disk_facts (b : Prop) [Decidable b] (r : Corners) {p : Plane}
    (hp : p ∈ square (1/100)) : diskBack (diskModel b r p) = p ∧
      ‖diskModel b r p‖^2 = 1-p.1 := by
  have e : ‖diskModel b r p‖^2 = (diskModel b r p 0)^2+(diskModel b r p 1)^2 := by
    simp [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
  rw [e,diskBack]
  change (1-(r.1.val 0 * X p.1 p.2)^2-(σ b (r.1.val 0)*Z (r.2.val 0) p.2)^2,
    c^2-(σ b (r.1.val 0)*Z (r.2.val 0) p.2)^2) = p ∧
    (r.1.val 0 * X p.1 p.2)^2 + (σ b (r.1.val 0)*Z (r.2.val 0) p.2)^2 = _
  rw [mul_pow,mul_pow,sign_sq,σ_sq,xsq hp.1 hp.2,zsq r hp.2]
  exact ⟨Prod.ext (by dsimp; ring) (by dsimp; ring),by ring⟩

theorem disk_back_smooth : ContDiff ℝ ∞ diskBack := by
  have h (i : Fin 2) : ContDiff ℝ ∞ (fun x : V 2 => x i) :=
    (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 2 => ℝ) i).contDiff
  exact ((contDiff_const.sub ((h 0).pow 2)).sub ((h 1).pow 2)).prodMk
    (contDiff_const.sub ((h 1).pow 2))

def root (r : Corners) (v : ℝ) := Real.sqrt (1-Z (r.2.val 0) v ^ 2)

theorem root_eq (r : Corners) {v : ℝ} (hv : |v| < 1/100) :
    root r v = X 0 v := by
  unfold root X
  rw [zsq r hv]
  congr 1
  ring

theorem root_lt (r : Corners) {v : ℝ} (hv : |v| < 1/100) : root r v < 2 := by
  rw [root_eq r hv]
  have h := xsq (u := 0) (by norm_num) hv
  unfold c at h
  nlinarith [(abs_lt.mp hv).2]

theorem band_smooth (r : Corners) : SmoothNear (bandModel r) := by
  filter_upwards [small] with p hp
  have a : 1-c^2+p.2- -p.1 ≠ 0 := by
    unfold c
    linarith [(abs_lt.mp hp.1).1,(abs_lt.mp hp.2).1]
  have z : c^2-p.2 ≠ 0 := by unfold c; linarith [(abs_lt.mp hp.2).2]
  have b : 1-Z (r.2.val 0) p.2 ^ 2 ≠ 0 := by
    rw [zsq r hp.2]
    unfold c
    linarith [(abs_lt.mp hp.2).1]
  have d := (sub_pos.mpr (root_lt r hp.2)).ne'
  have zz : ContDiffAt ℝ ∞ (fun t : Plane => Z (r.2.val 0) t.2) p := by
    unfold Z
    fun_prop (disch := assumption)
  have xx : ContDiffAt ℝ ∞ (fun t : Plane => X (-t.1) t.2) p := by
    unfold X
    fun_prop (disch := assumption)
  have rr : ContDiffAt ℝ ∞ (fun t : Plane => root r t.2) p :=
    (contDiffAt_const.sub (zz.pow 2)).sqrt b
  unfold bandModel bandVec
  dsimp only
  apply ContDiffAt.prodMk
  · apply PiLp.contDiff_toLp.contDiffAt.comp p
    apply contDiffAt_pi.mpr
    intro i
    fin_cases i
    exact (contDiffAt_const.mul (contDiffAt_const.sub xx)).div (contDiffAt_const.sub rr) d
  apply PiLp.contDiff_toLp.contDiffAt.comp p
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i
  exact zz.div_const _

theorem scaled (r : Corners) (p : Plane) :
    c * (bandModel r p).2 0 = Z (r.2.val 0) p.2 := by
  change c * (Z _ _ / c) = _
  rw [mul_div_cancel₀ _ (by norm_num [c] : c ≠ 0)]

theorem band_back_smooth (r : Corners) : ContDiffAt ℝ ∞ (bandBack r) (bandModel r 0) := by
  have h : ContDiff ℝ ∞ (fun x : V 1 => x 0) :=
    (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 1 => ℝ) 0).contDiff
  have t : ContDiff ℝ ∞ (fun x : V 1 × V 1 => (c*x.2 0)^2) :=
    (contDiff_const.mul (h.comp contDiff_snd)).pow 2
  have b : 1-(c*(bandModel r 0).2 0)^2 ≠ 0 := by
    rw [scaled,zsq r (by norm_num)]
    norm_num [c]
  have u := (contDiffAt_const.sub t.contDiffAt).sqrt b
  have v : ContDiffAt ℝ ∞ (fun x : V 1 × V 1 => c^2-(c*x.2 0)^2) (bandModel r 0) :=
    contDiffAt_const.sub t.contDiffAt
  exact (((contDiffAt_const.sub ((contDiffAt_const.mul (h.comp contDiff_fst).contDiffAt).mul
    (contDiffAt_const.sub u))).pow 2).sub (contDiffAt_const.add v)).prodMk v

theorem band_undo (r : Corners) : ∀ᶠ p in 𝓝 (0:Plane), bandBack r (bandModel r p) = p := by
  filter_upwards [small] with p hp
  have h : r.1.val 0 * (bandModel r p).1 0 * (2-root r p.2) = 2-X (-p.1) p.2 := by
    change r.1.val 0 * (r.1.val 0 * (2-X (-p.1) p.2) / (2-root r p.2)) * _ = _
    rw [mul_assoc,div_mul_cancel₀ _ (sub_pos.mpr (root_lt r hp.2)).ne',← mul_assoc,
      ← sq,sign_sq,one_mul]
  unfold bandBack
  dsimp only
  rw [scaled]
  unfold root at h
  rw [h,sub_sub_cancel,zsq r hp.2,xsq (by rw [abs_neg]; exact hp.1) hp.2]
  exact Prod.ext (by dsimp; ring) (by dsimp; ring)

theorem one_norm (x : V 1) : ‖x‖^2 = (x 0)^2 := by
  simp [EuclideanSpace.real_norm_sq_eq]

theorem band_bounds (r : Corners) {p : Plane} (hp : p ∈ square (1/100)) (a : PosQuad p) :
    ‖(bandModel r p).1‖ ≤ 1 ∧ ‖(bandModel r p).2‖ ≤ 1 := by
  have h0 := xsq (u := 0) (by norm_num) hp.2
  have h1 := xsq (u := -p.1) (by rw [abs_neg]; exact hp.1) hp.2
  have h2 : root r p.2 ≤ X (-p.1) p.2 := by
    rw [root_eq r hp.2]
    exact Real.sqrt_le_sqrt (by linarith [a.1])
  have h3 : X (-p.1) p.2 ≤ 2 := by
    unfold c at h1
    nlinarith [(abs_lt.mp hp.1).2,(abs_lt.mp hp.2).2]
  constructor
  · have e := one_norm (bandModel r p).1
    change ‖(bandModel r p).1‖^2 =
      (r.1.val 0 * (2-X (-p.1) p.2) / (2-root r p.2))^2 at e
    rw [div_pow,mul_pow,sign_sq,one_mul] at e
    have t : ‖(bandModel r p).1‖^2 ≤ 1 := by
      rw [e,div_le_iff₀ (sq_pos_of_pos (sub_pos.mpr (root_lt r hp.2))),one_mul]
      exact pow_le_pow_left₀ (by linarith) (by linarith) _
    nlinarith
  have e := one_norm (bandModel r p).2
  change ‖(bandModel r p).2‖^2 = (Z (r.2.val 0) p.2 / c)^2 at e
  rw [div_pow,zsq r hp.2] at e
  have t : ‖(bandModel r p).2‖^2 ≤ 1 := by
    rw [e,div_le_iff₀ (by norm_num [c] : 0 < c^2),one_mul]
    exact sub_le_self _ a.2
  nlinarith

theorem band_free (r : Corners) (t : ℝ) : ‖(bandModel r (t,0)).2‖ = 1 := by
  have e := one_norm (bandModel r (t,0)).2
  change ‖(bandModel r (t,0)).2‖^2 = (Z (r.2.val 0) 0 / c)^2 at e
  rw [div_pow,zsq r (by norm_num),sub_zero,div_self (by norm_num [c])] at e
  nlinarith [norm_nonneg (bandModel r (t,0)).2]

theorem wall_values (b : Prop) [Decidable b] (r : Corners) {t : ℝ}
    (ht : |t| < 1/100) (a : 0 ≤ t) :
    ∃ z : Wall 1 1, (standard b z).val = diskModel b r (0,t) ∧
      bandRead (wall z) = bandModel r (0,t) := by
  have h := (band_bounds r (p := (0,t)) ⟨by norm_num,ht⟩ ⟨le_rfl,a⟩).2
  let z : Wall 1 1 := (r.1,⟨(bandModel r (0,t)).2,h⟩)
  have e : c * z.2.val 0 = Z (r.2.val 0) t := scaled r (0,t)
  refine ⟨z,?_,Prod.ext ?_ rfl⟩
  · change (!₂[r.1.val 0 * Real.sqrt (1-c^2*(z.2.val 0)^2),σ b (r.1.val 0)*c*z.2.val 0] :
      V 2) = !₂[r.1.val 0 * X 0 t,σ b (r.1.val 0)*Z (r.2.val 0) t]
    rw [← mul_pow,e,mul_assoc,e,← root_eq r ht]
    rfl
  ext i
  fin_cases i
  change r.1.val 0 = r.1.val 0 * (2-X (-0) t) / (2-root r t)
  rw [neg_zero,← root_eq r ht,mul_div_cancel_right₀ _ (sub_pos.mpr (root_lt r ht)).ne']

theorem model_zero (b : Prop) [Decidable b] (r : Corners) :
    (standard b (rim r)).val = diskModel b r 0 ∧
      bandRead (wall (rim r)) = bandModel r 0 := by
  obtain ⟨z,hz,e⟩ := wall_values b r (t := 0) (by norm_num) le_rfl
  have t : (bandModel r 0).2 = r.2.val := by
    ext i
    fin_cases i
    change r.2.val 0 * Real.sqrt (c^2-0) / c = r.2.val 0
    rw [sub_zero,Real.sqrt_sq (by norm_num [c] : 0 ≤ c),mul_div_cancel_right₀ _ (by norm_num [c])]
  have u : (bandModel r 0).1 = r.1.val := by
    ext i
    fin_cases i
    change r.1.val 0 * (2-X (-0) 0) / (2-root r 0) = r.1.val 0
    rw [neg_zero,← root_eq r (by norm_num),mul_div_cancel_right₀ _
      (sub_pos.mpr (root_lt r (by norm_num))).ne']
  have e' : bandRead (wall (rim r)) = bandModel r 0 := Prod.ext u.symm t.symm
  have a : z = rim r := wall_inj (Prod.ext (Subtype.ext (congrArg Prod.fst (e.trans e'.symm)))
    (Subtype.ext (congrArg Prod.snd (e.trans e'.symm))))
  subst z
  exact ⟨hz,e'⟩

variable (A : Attachment W Y a) (b : Prop) [Decidable b] (d : Disk 2 ≃ₜ W.X)
  (r : Corners)

def leftZero : leftHalf A.rounding.radius :=
  ⟨0,(sq_iff _ _).mpr (by rw [dist_self]; exact A.rounding.pos.trans A.rounding.small),le_rfl⟩
def rightZero : quadrant A.rounding.radius :=
  ⟨0,(leftZero A).property.1,le_rfl,le_rfl⟩

def LeftEq (f : Plane → Plane) :=
  ∀ᶠ p in 𝓝 (0:Plane), 0 ≤ p.1 → ∃ hp : f p ∈ leftHalf A.rounding.radius,
    diskRead d (A.rounding.left (r,⟨f p,hp⟩)) = diskModel b r p

def RightEq (g : Plane → Plane) :=
  ∀ᶠ p in 𝓝 (0:Plane), PosQuad p → ∃ hp : g p ∈ quadrant A.rounding.radius,
    bandRead (A.rounding.right (r,⟨g p,hp⟩)) = bandModel r p

theorem readLeft (hd : Param W d) (foot : ∀ z, d (standard b z) = a z) :
    ∃ f, SmoothNear f ∧ f 0 = 0 ∧ LeftEq A b d r f := by
  apply (diskChart A hd).read (r := r) (leftZero A).property (disk_smooth b r)
  · change diskModel b r 0 = (d.symm (A.rounding.left (r,leftZero A))).val
    rw [centers A r _ rfl,← foot,d.symm_apply_apply]
    exact (model_zero b r).1.symm
  filter_upwards [small] with p hp h
  have h' : ‖diskModel b r p‖ ≤ 1 := by
    change 0 ≤ p.1 at h
    nlinarith [(disk_facts b r hp).2]
  exact ⟨d ⟨_,h'⟩,congrArg Subtype.val (d.symm_apply_apply _)⟩

theorem readRight :
    ∃ g, SmoothNear g ∧ g 0 = 0 ∧ RightEq A r g := by
  apply (bandChart A).read (r := r) (rightZero A).property (band_smooth r)
  · change bandModel r 0 = bandRead (A.rounding.right (r,rightZero A))
    rw [A.rounding.center _ rfl]
    exact (model_zero True r).2.symm
  filter_upwards [small] with p hp h
  obtain ⟨l,k⟩ := band_bounds r hp h
  exact ⟨(⟨_,l⟩,⟨_,k⟩),rfl⟩

theorem alongX : Tendsto (fun t : ℝ => (t,(0:ℝ))) (𝓝 0) (𝓝 0) :=
  continuousAt_id.prodMk_nhds continuousAt_const

theorem alongY : Tendsto (fun t : ℝ => ((0:ℝ),t)) (𝓝 0) (𝓝 0) :=
  continuousAt_const.prodMk_nhds continuousAt_id

theorem leftWall (hd : Param W d) {f} (e : LeftEq A b d r f) :
    ∀ᶠ t in 𝓝 (0:ℝ), (f (0,t)).1 = 0 := by
  filter_upwards [alongY.eventually e,alongY.eventually small] with t he hp
  obtain ⟨m,em⟩ := he le_rfl
  let p : leftHalf A.rounding.radius := ⟨_,m⟩
  apply (A.rounding.leftFace (r,p)).mp
  rw [← d.apply_symm_apply (A.rounding.left (r,p)),hd.2]
  change ‖diskRead d (A.rounding.left (r,p))‖ = 1
  rw [em]
  have a := (disk_facts b r hp).2
  change ‖diskModel b r (0,t)‖^2 = 1-0 at a
  nlinarith [norm_nonneg (diskModel b r (0,t))]

theorem jointWall (foot : ∀ z, d (standard b z) = a z)
    {f g} (e : LeftEq A b d r f) (h : RightEq A r g) :
    ∀ᶠ t in 𝓝 (0:ℝ), 0 ≤ t → f (0,t) = g (0,t) := by
  filter_upwards [alongY.eventually e,alongY.eventually h,alongY.eventually small] with t he hg hp ht
  obtain ⟨m,em⟩ := he le_rfl
  obtain ⟨n,en⟩ := hg ⟨le_rfl,ht⟩
  obtain ⟨z,u,v⟩ := wall_values b r hp.2 ht
  let p : leftHalf A.rounding.radius := ⟨_,m⟩
  let q : quadrant A.rounding.radius := ⟨_,n⟩
  have a1 : a z = A.rounding.left (r,p) := by
    rw [← foot]
    apply d.symm.injective
    rw [d.symm_apply_apply]
    exact Subtype.ext (u.trans em.symm)
  have a2 : wall z = A.rounding.right (r,q) := (bandChart A).emb.injective (v.trans en.symm)
  have both := (A.meet _ _).mpr ⟨z,a1,a2⟩
  rw [A.rounding.oldChart,A.rounding.blockChart] at both
  exact congrArg Subtype.val (A.rounding.change.injective
    (congrArg Prod.snd (A.rounding.product.1.injective both)))

theorem modelGerms (hd : Param W d) (foot : ∀ z, d (standard b z) = a z) :
    ∃ f g, ModelGerms A b d r f g := by
  obtain ⟨f,cf,zf,ef⟩ := readLeft A b d r hd foot
  obtain ⟨g,cg,zg,eg⟩ := readRight A r
  have w := leftWall A b d r hd ef
  have j := jointWall A b d r foot ef eg
  have revf := (diskChart A hd).reverse (r := r) (leftZero A).property
    (M := diskModel b r) (N := diskBack) disk_back_smooth.contDiffAt
    (small.mono fun _ hp => (disk_facts b r hp).1) cf zf
    (Eventually.mono ef fun _ h a => h a.1)
  have revg := (bandChart A).reverse (r := r) (rightZero A).property
    (band_back_smooth r) (band_undo r) cg zg eg
  have wf : ∀ᶠ t in 𝓝 (0:ℝ), 0 ≤ t → (f (0,t)).1 = 0 ∧ 0 ≤ (f (0,t)).2 := by
    filter_upwards [w,j,alongY.eventually eg] with t wt jt et ht
    obtain ⟨m,_⟩ := et ⟨le_rfl,ht⟩
    exact ⟨wt,by rw [jt ht]; exact m.2.2⟩
  have cflip : ContDiff ℝ ∞ flip := contDiff_fst.neg.prodMk contDiff_snd
  refine ⟨f,flip ∘ g,⟨zf,cf,?_,wf,revf⟩,⟨?_,?_,?_,?_,?_⟩,w,?_,?_,?_,?_⟩
  · filter_upwards [alongX.eventually ef] with t ht a
    obtain ⟨m,_⟩ := ht a
    exact m.2
  · rw [Function.comp_apply,zg]
    exact Prod.ext (neg_zero) rfl
  · exact Eventually.mono cg fun p hp => cflip.contDiffAt.comp p hp
  · filter_upwards [alongX.eventually eg] with t ht a
    obtain ⟨m,_⟩ := ht ⟨a,le_rfl⟩
    exact neg_nonneg.mpr m.2.1
  · filter_upwards [wf,j] with t wt jt ht
    change -(g (0,t)).1 = 0 ∧ 0 ≤ (g (0,t)).2
    rw [← jt ht,neg_eq_zero]
    exact wt ht
  · obtain ⟨G,cG,iG⟩ := revg
    refine ⟨G ∘ flip,?_,?_⟩
    · have t : flip 0 = 0 := Prod.ext neg_zero rfl
      apply ContDiffAt.comp _ _ cflip.contDiffAt
      rw [t]
      exact cG
    simpa only [Function.comp_apply,flip_flip] using iG
  · filter_upwards [alongX.eventually eg] with t ht a
    obtain ⟨m,h⟩ := ht ⟨a,le_rfl⟩
    let q : quadrant A.rounding.radius := ⟨_,m⟩
    apply (A.rounding.rightFree (r,q)).mp
    change ‖(bandRead (A.rounding.right (r,q))).2‖ = 1
    rw [h]
    exact band_free r t
  · filter_upwards [j] with t ht a
    change (f (0,t)).2 = (g (0,t)).2
    exact congrArg Prod.snd (ht a)
  · filter_upwards [ef] with p hp a q eq
    obtain ⟨m,h⟩ := hp a
    rw [show q = ⟨f p,m⟩ from Subtype.ext eq]
    exact h
  filter_upwards [eg] with p hp a a' q eq
  obtain ⟨m,h⟩ := hp ⟨a,a'⟩
  rw [Function.comp_apply,flip_flip] at eq
  rw [show q = ⟨g p,m⟩ from Subtype.ext eq]
  exact h

theorem fitCorners : fitCornersType.{u} := by
  intro W Y a A b dec d hd foot
  exact fit_of_germs A b d hd foot (fun r => modelGerms A b d r hd foot)

end JointTopology.Bands.Fitting
