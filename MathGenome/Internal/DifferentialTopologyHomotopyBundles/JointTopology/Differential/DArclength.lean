import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DArclength
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.WeakWhitney
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace JointTopology.DArclength
open Arc Filter Topology Set SmoothManifolds
noncomputable section
universe u
variable {M : Type u} [TopologicalSpace M] {A : Atlas M}
variable {c d : ℝ → M} {t : ℝ}

structure Frames (A : Atlas M) : Prop where
  cover : ∀ p, ∃ e ∈ A, p ∈ e.target
  straight : ∀ e ∈ A, ∀ t ∈ e.source, Straight A e t

lemma affine (hc : Straight A c t) (b k u : ℝ) (hk : |k| = 1) (ht : b+k*u = t) :
    Straight A (fun s => c (b+k*s)) u := by
  subst t
  intro e he h
  obtain ⟨x,y,hy,H⟩ := hc e he h
  refine ⟨x+y*b,y*k,by rw [abs_mul,hy,hk,one_mul], ?_⟩
  have ht : ContinuousAt (fun s : ℝ => b+k*s) u := by fun_prop
  filter_upwards [ht.eventually H] with s hs
  rw [show x+y*b+y*k*s = x+y*(b+k*s) by ring]
  exact hs

lemma Straight_congr (hc : Straight A c t) (h : c =ᶠ[𝓝 t] d) : Straight A d t := by
  intro e he hd
  obtain ⟨b,k,hk,H⟩ := hc e he (h.eq_of_nhds.symm ▸ hd)
  refine ⟨b,k,hk,?_⟩
  filter_upwards [H,h] with s hs hsd
  exact ⟨hs.1, hsd.symm.trans hs.2⟩

lemma cont (F : Frames A) (hc : Straight A c t) : ContinuousAt c t := by
  obtain ⟨e,he,h⟩ := F.cover (c t)
  obtain ⟨b,k,_,H⟩ := hc e he h
  exact ((e.continuousAt H.self_of_nhds.1).comp (f := fun s : ℝ => b+k*s)
    (show ContinuousAt (fun s : ℝ => b+k*s) t by fun_prop)).congr
      (H.mono fun _ hs => hs.2.symm)

variable [T2Space M]
lemma unique (F : Frames A) {I : Set ℝ} (hI : IsPreconnected I)
    (hc : ∀ s ∈ I, Straight A c s) (hd : ∀ s ∈ I, Straight A d s)
    (ht : t ∈ I) (h : c =ᶠ[𝓝 t] d) :
    ∀ s ∈ I, c =ᶠ[𝓝 s] d := by
  let U := {s | c =ᶠ[𝓝 s] d}
  have ho : IsOpen U := isOpen_iff_mem_nhds.mpr fun _ hu =>
    Filter.EventuallyEq.eventuallyEq_nhds hu
  change I ⊆ U
  apply hI.subset_of_closure_inter_subset ho ⟨t,ht,h⟩
  rintro x ⟨hx,hi⟩
  have fr : ∃ᶠ s in 𝓝 x, c =ᶠ[𝓝 s] d := mem_closure_iff_frequently.mp hx
  have eq := tendsto_nhds_unique_of_frequently_eq (cont F (hc x hi)).tendsto
    (cont F (hd x hi)).tendsto (fr.mono fun _ hs => hs.eq_of_nhds)
  obtain ⟨e,he,hm⟩ := F.cover (c x)
  obtain ⟨b,k,_,H⟩ := hc x hi e he hm
  obtain ⟨a,l,_,G⟩ := hd x hi e he (eq ▸ hm)
  obtain ⟨y,hy,h₁,h₂⟩ := (fr.and_eventually
    (H.eventually_nhds.and G.eventually_nhds)).exists
  have E : (fun z => b+k*z) =ᶠ[𝓝 y] fun z => a+l*z := by
    filter_upwards [hy,h₁,h₂] with z hz hz₁ hz₂
    exact e.injOn hz₁.1 hz₂.1 (hz₁.2.symm.trans (hz.trans hz₂.2))
  have kl : k = l := by simpa using E.deriv_eq
  subst l
  have ba : b = a := add_right_cancel E.eq_of_nhds
  subst a
  change c =ᶠ[𝓝 x] d
  filter_upwards [H,G] with s hs gs
  exact hs.2.trans gs.2.symm

omit [T2Space M] in
lemma local_line {e : OpenPartialHomeomorph ℝ M} (he : e ∈ A)
    (hc : Straight A c t) (hm : c t ∈ e.target) :
    ∃ b k : ℝ, |k| = 1 ∧ b+k*t = e.symm (c t) ∧ c =ᶠ[𝓝 t] fun s => e (b+k*s) := by
  obtain ⟨b,k,hk,H⟩ := hc e he hm
  refine ⟨b,k,hk,?_,H.mono fun _ hs => hs.2⟩
  rw [H.self_of_nhds.2, e.left_inv H.self_of_nhds.1]

omit [T2Space M] in
lemma segment (F : Frames A) {e : OpenPartialHomeomorph ℝ M} (he : e ∈ A)
    {b k : ℝ} (hk : |k| = 1) (ht : b+k*t ∈ e.source) {u : ℝ}
    (hu : ∀ z ∈ uIcc (b+k*t) (b+k*u), z ∈ e.source) :
    ∃ I : Set ℝ, IsOpen I ∧ IsPreconnected I ∧ t ∈ I ∧ u ∈ I ∧
      ∀ s ∈ I, Straight A (fun z => e (b+k*z)) s := by
  let V := (fun z => b+k*z) ⁻¹' e.source
  have hv : IsOpen V := e.open_source.preimage (by fun_prop)
  refine ⟨connectedComponentIn V t, hv.connectedComponentIn, isPreconnected_connectedComponentIn,
    mem_connectedComponentIn ht, ?_, fun s hs =>
      affine (F.straight e he _ (connectedComponentIn_subset V t hs)) b k s hk rfl⟩
  apply isPreconnected_uIcc.subset_connectedComponentIn left_mem_uIcc _ right_mem_uIcc
  intro z hz
  apply hu
  exact (show Convex ℝ (uIcc (b+k*t) (b+k*u)) from convex_uIcc _ _).affine_preimage
    (show ℝ →ᵃ[ℝ] ℝ from (AffineMap.const ℝ ℝ b) + k • AffineMap.id ℝ ℝ) |>.ordConnected
    |>.uIcc_subset left_mem_uIcc right_mem_uIcc hz

lemma onto [ConnectedSpace M] (F : Frames A) (hc : Trajectory A c) :
    Function.Surjective c := by
  have aux : ∀ p ∈ closure (range c), range c ∈ 𝓝 p := by
    intro p hp
    obtain ⟨e,he,hm⟩ := F.cover p
    obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp (e.open_source.mem_nhds (e.map_target hm))
    have near : ∀ᶠ q in 𝓝 p, q ∈ e.target ∧ e.symm q ∈ Metric.ball (e.symm p) δ :=
      (e.open_target.eventually_mem hm).and
        ((e.symm.continuousAt hm).eventually (Metric.ball_mem_nhds _ hδ))
    obtain ⟨_,⟨t,rfl⟩,ht,hb⟩ := ((mem_closure_iff_frequently.mp hp).and_eventually near).exists
    obtain ⟨b,k,hk,eq,H⟩ := local_line he (hc t) ht
    have kn : k ≠ 0 := by intro h; simp [h] at hk
    filter_upwards [near] with q hq
    let u := (e.symm q - b)/k
    have eu : b+k*u = e.symm q := by rw [show k*u = _ from mul_div_cancel₀ _ kn]; ring
    obtain ⟨I,_,hi,ti,ui,hd⟩ := segment F he hk (eq.symm ▸ e.map_target ht) (u := u)
      (by rw [eq,eu]; exact (convex_ball _ _).ordConnected.uIcc_subset hb hq.2 |>.trans hsub)
    refine ⟨u, (unique F hi (fun s _ => hc s) hd ti H u ui).eq_of_nhds.trans ?_⟩
    exact (congrArg e eu).trans (e.right_inv hq.1)
  have cl : IsClopen (range c) :=
    ⟨isClosed_of_closure_subset fun p hp => mem_of_mem_nhds (aux p hp),
      isOpen_iff_mem_nhds.mpr fun p hp => aux p (subset_closure hp)⟩
  exact range_eq_univ.mp (cl.eq_univ (range_nonempty c))

def Patch (A : Atlas M) (g : ℝ → M) (I : Set ℝ) (c : ℝ → M) : Prop :=
  IsOpen I ∧ IsPreconnected I ∧ 0 ∈ I ∧ c =ᶠ[𝓝 0] g ∧ ∀ t ∈ I, Straight A c t

lemma extend (F : Frames A) {g : ℝ → M} {I J : Set ℝ}
    (h : Patch A g I c) (ho : IsOpen J) (hj : IsPreconnected J)
    (hd : ∀ s ∈ J, Straight A d s) (hi : t ∈ I) (ht : t ∈ J) (eq : c =ᶠ[𝓝 t] d) :
    ∃ w, Patch A g (I ∪ J) w := by
  classical
  let w := I.piecewise c d
  have wi : ∀ s ∈ I, w =ᶠ[𝓝 s] c := fun _ hs =>
    (h.1.eventually_mem hs).mono fun _ hz => piecewise_eq_of_mem I c d hz
  refine ⟨w,h.1.union ho, h.2.1.union t hi ht hj, Or.inl h.2.2.1,
    (wi _ h.2.2.1).trans h.2.2.2.1, ?_⟩
  rintro s (hs|hs)
  · exact Straight_congr (h.2.2.2.2 _ hs) (wi s hs).symm
  apply Straight_congr (hd s hs)
  filter_upwards [ho.eventually_mem hs] with z hz
  by_cases H : z ∈ I
  · have e := unique F (h.2.1.ordConnected.inter hj.ordConnected).isPreconnected
      (fun x hx => h.2.2.2.2 x hx.1) (fun x hx => hd x hx.2) ⟨hi,ht⟩ eq z ⟨H,hz⟩
    exact e.eq_of_nhds.symm.trans (wi z H).eq_of_nhds.symm
  · simp [w,H]

/-- Glue the solutions with a fixed germ on the union of all their open intervals. -/
lemma maximal (F : Frames A) {g : ℝ → M} (h : ∃ I, Patch A g I g) :
    ∃ I c, Patch A g I c ∧ ∀ J d, Patch A g J d → J ⊆ I := by
  classical
  let B := {I | ∃ c, Patch A g I c}
  let U := ⋃₀ B
  have hh : ∀ x ∈ U, ∃ c, ∃ I, Patch A g I c ∧ x ∈ I := by
    rintro x ⟨I,⟨c,hc⟩,hx⟩
    exact ⟨c,I,hc,hx⟩
  let w := fun x => if h : x ∈ U then (hh x h).choose x else g x
  have agree : ∀ I c, Patch A g I c → ∀ x ∈ I, w =ᶠ[𝓝 x] c := by
    intro I c hc x hx
    filter_upwards [hc.1.eventually_mem hx] with z hz
    have hu : z ∈ U := ⟨I,⟨c,hc⟩,hz⟩
    simp only [w,dite_eq_left hu]
    obtain ⟨J,hj,hzj⟩ := (hh z hu).choose_spec
    exact (unique F (hj.2.1.ordConnected.inter hc.2.1.ordConnected).isPreconnected
      (fun s hs => hj.2.2.2.2 s hs.1) (fun s hs => hc.2.2.2.2 s hs.2)
      ⟨hj.2.2.1,hc.2.2.1⟩ (hj.2.2.2.1.trans hc.2.2.2.1.symm) z ⟨hzj,hz⟩).eq_of_nhds
  obtain ⟨I,hi⟩ := h
  refine ⟨U,w,⟨isOpen_sUnion (by rintro J ⟨d,hd⟩; exact hd.1),
    isPreconnected_sUnion 0 B (by rintro J ⟨d,hd⟩; exact hd.2.2.1)
      (by rintro J ⟨d,hd⟩; exact hd.2.1),
    ⟨I,⟨g,hi⟩,hi.2.2.1⟩,agree I g hi 0 hi.2.2.1,?_⟩,
    fun J d hd _ hx => ⟨J,⟨d,hd⟩,hx⟩⟩
  rintro x ⟨J,⟨d,hd⟩,hx⟩
  exact Straight_congr (hd.2.2.2.2 x hx) (agree J d hd x hx).symm

/-- Properness and the derivative bound give a cluster point above each finite
endpoint. A single straight segment from a nearby time then crosses the endpoint. -/
lemma complete (F : Frames A) (r : M → ℝ) (hp : IsProper r)
    (bound : ∀ w : ℝ → M, ∀ s, Straight A w s →
      DifferentiableAt ℝ (r ∘ w) s ∧ ‖deriv (r ∘ w) s‖ ≤ 1)
    {g : ℝ → M} (h : ∃ I, Patch A g I g) :
    ∃! c, Trajectory A c ∧ c =ᶠ[𝓝 0] g := by
  obtain ⟨I,w,hw,hmax⟩ := maximal F h
  have closed : IsClosed I := by
    apply isClosed_of_closure_subset
    intro x hx
    have := mem_closure_iff_nhdsWithin_neBot.mp hx
    have hc := hp _ (isCompact_closedBall (r (w 0)) (‖x‖+1))
    have hb : ∀ᶠ s in 𝓝[I] x, w s ∈ r ⁻¹' Metric.closedBall (r (w 0)) (‖x‖+1) := by
      filter_upwards [self_mem_nhdsWithin, (continuous_norm.continuousAt
        (x := x) |>.continuousWithinAt (s := I)).eventually
          (gt_mem_nhds (show ‖x‖ < ‖x‖+1 by linarith))] with s hs hn
      change ‖s‖ < _ at hn
      have B := hw.2.1.convex.norm_image_sub_le_of_norm_deriv_le
        (fun z hz => (bound w z (hw.2.2.2.2 z hz)).1)
        (fun z hz => (bound w z (hw.2.2.2.2 z hz)).2) hw.2.2.1 hs
      simp only [Function.comp_apply,sub_zero,one_mul] at B
      exact Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact B.trans hn.le)
    obtain ⟨p,_,hcl⟩ := hc.exists_mapClusterPt (u := w) (f := 𝓝[I] x)
      (le_principal_iff.mpr hb)
    obtain ⟨e,he,hm⟩ := F.cover p
    obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp (e.open_source.mem_nhds (e.map_target hm))
    have near : ∀ᶠ q in 𝓝 p, q ∈ e.target ∧ dist (e.symm q) (e.symm p) < δ/2 :=
      (e.open_target.eventually_mem hm).and
        ((e.symm.continuousAt hm).eventually (Metric.ball_mem_nhds _ (half_pos hδ)))
    obtain ⟨t,⟨ht,htb⟩,hi,hd⟩ := ((hcl.frequently near).and_eventually
      (Filter.Eventually.and (show ∀ᶠ t in 𝓝[I] x, t ∈ I from self_mem_nhdsWithin) (mem_nhdsWithin_of_mem_nhds
        (Metric.ball_mem_nhds x (half_pos hδ)) : ∀ᶠ t in 𝓝[I] x, t ∈ Metric.ball x (δ/2)))).exists
    obtain ⟨b,k,hk,eq,H⟩ := local_line he (hw.2.2.2.2 t hi) ht
    have dx : dist (b+k*x) (b+k*t) < δ/2 := by
      rw [dist_eq_norm,add_sub_add_left_eq_sub,← mul_sub,norm_mul,Real.norm_eq_abs k,hk,one_mul,
        ← dist_eq_norm,dist_comm]
      exact hd
    rw [eq] at dx
    have hb' : b+k*x ∈ Metric.ball (e.symm p) δ :=
      lt_of_le_of_lt (dist_triangle _ (e.symm (w t)) _) (by linarith)
    obtain ⟨J,ho,hj,tj,xj,hsol⟩ := segment F he hk (eq.symm ▸ e.map_target ht) (u := x)
      (by rw [eq]; exact ((convex_ball _ _).ordConnected.uIcc_subset
        (show e.symm (w t) ∈ Metric.ball (e.symm p) δ from by
          rw [Metric.mem_ball]; linarith) hb').trans hsub)
    obtain ⟨d,hd'⟩ := extend F hw ho hj hsol hi tj H
    exact hmax _ d hd' (Or.inr xj)
  have hall := (show IsClopen I from ⟨closed,hw.1⟩).eq_univ ⟨0,hw.2.2.1⟩
  have sol : Trajectory A w := fun t => hw.2.2.2.2 t (hall.symm ▸ mem_univ t)
  refine ⟨w,⟨sol,hw.2.2.2.1⟩,?_⟩
  rintro d ⟨hd,eq⟩
  exact funext fun s => (unique F isPreconnected_univ (fun z _ => hd z) (fun z _ => sol z)
    (mem_univ 0) (eq.trans hw.2.2.2.1.symm) s (mem_univ s)).eq_of_nhds

variable {f : M → Euclidean 3} {a : ModelKind} {S : Manifold 1 a M}
open scoped ContDiff
omit [TopologicalSpace M] [T2Space M] in
lemma smoothRadius (h : ContDiffAt ℝ ∞ (f ∘ c) t) : ContDiffAt ℝ ∞ (radius f ∘ c) t := by
  unfold radius Function.comp
  exact ContDiffAt.sum fun i _ => (contDiffAt_pi.mp h i).pow 2

lemma flow [ConnectedSpace M] (F : Frames A) (hp : IsProper (radius f))
    (hc : ∀ e ∈ A, Chart S f e) : CompleteFlow A := by
  constructor
  · intro e he t ht k hk
    let g := fun s => e (t+k*s)
    obtain ⟨I,ho,hi,hz,_,hs⟩ := segment F he (b := t) (t := 0) (u := 0) hk
      (by simpa using ht) (by simpa using ht)
    refine complete F (radius f) hp ?_ (g := g) ⟨I,ho,hi,hz,.rfl,hs⟩
    intro w s hw
    obtain ⟨d,hd,hm⟩ := F.cover (w s)
    obtain ⟨b,l,hl,eq,H⟩ := local_line hd hw hm
    obtain ⟨_,sm,_,bd⟩ := hc d hd _ (show b+l*s ∈ d.source from eq.symm ▸ d.map_target hm)
    have D : HasDerivAt (fun z => b+l*z) l s := by
      simpa using (((hasDerivAt_id' s).const_mul l).const_add b)
    have E : HasDerivAt (radius f ∘ w) (deriv (radius f ∘ d) (b+l*s) * l) s :=
      (((smoothRadius sm).differentiableAt (by simp)).hasDerivAt.comp (h₂ := radius f ∘ d) s D).congr_of_eventuallyEq
        (H.mono fun _ h => congrArg (radius f) h)
    exact ⟨E.differentiableAt,by rw [E.deriv,Real.norm_eq_abs,abs_mul,hl,mul_one]; exact bd⟩
  · intro w hw
    refine ⟨onto F hw, fun h t => ?_⟩
    simpa only [one_mul] using affine (hw (h+t)) h 1 t (by simp) (by simp)


omit [TopologicalSpace M] [T2Space M] in
lemma energy_change {w : ℝ → ℝ} (h : ContDiffAt ℝ ∞ (f ∘ d) (w t))
    (hw : DifferentiableAt ℝ w t) (eq : c =ᶠ[𝓝 t] d ∘ w) :
    energy f c t = energy f d (w t) * deriv w t ^ 2 := by
  have H (g : M → ℝ) (hg : ContDiffAt ℝ ∞ (g ∘ d) (w t)) :
      deriv (g ∘ c) t = deriv (g ∘ d) (w t) * deriv w t :=
    (((hg.differentiableAt (by simp)).hasDerivAt.comp t hw.hasDerivAt).congr_of_eventuallyEq
      (eq.mono fun _ he => congrArg g he) : HasDerivAt (g ∘ c) _ t).deriv
  unfold energy
  rw [H _ (smoothRadius h),add_mul,Finset.sum_mul,mul_pow]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (· ^ 2) (H (fun p => f p i) (contDiffAt_pi.mp h i)) |>.trans (mul_pow _ _ _)

lemma inverseChart {g : ℝ → ℝ} (hg : ContDiffAt ℝ ∞ g t) (hn : deriv g t ≠ 0) :
    ∃ j : OpenPartialHomeomorph ℝ ℝ, t ∈ j.source ∧ (j : ℝ → ℝ) = g := by
  have hd := (hg.differentiableAt (by simp)).hasDerivAt.hasFDerivAt_equiv hn
  exact ⟨hg.toOpenPartialHomeomorph g hd (by simp),
    hg.mem_toOpenPartialHomeomorph_source hd (by simp),rfl⟩

lemma smoothFactor {u w : ℝ → ℝ} (hw : ContinuousAt w t)
    (hu : ContDiffAt ℝ ∞ u (w t)) (hn : deriv u (w t) ≠ 0)
    (h : ContDiffAt ℝ ∞ (u ∘ w) t) : ContDiffAt ℝ ∞ w t := by
  obtain ⟨j,hj,rfl⟩ := inverseChart hu hn
  have sm : ContDiffAt ℝ ∞ j.symm (j (w t)) := by
    apply j.contDiffAt_symm_deriv hn (j.map_source hj)
    · rw [j.left_inv hj]; exact (hu.differentiableAt (by simp)).hasDerivAt
    · rwa [j.left_inv hj]
  apply (sm.comp t (f := (j : ℝ → ℝ) ∘ w) h).congr_of_eventuallyEq
  filter_upwards [hw.eventually (j.open_source.eventually_mem hj)] with s hs
  exact (j.left_inv hs).symm

omit [T2Space M] in
lemma derivSmooth {g : ℝ → ℝ} {U : Set ℝ} (ho : IsOpen U)
    (h : ∀ s ∈ U, ContDiffAt ℝ ∞ g s) (ht : t ∈ U) :
    ContDiffAt ℝ ∞ (deriv g) t := by
  have hd : ContDiffOn ℝ ∞ g U := fun s hs => (h s hs).contDiffWithinAt
  exact (hd.deriv_of_isOpen ho (m := ∞) (by simp)).contDiffAt (ho.mem_nhds ht)

lemma rigid {w : ℝ → ℝ} {U : Set ℝ} (ho : IsOpen U) (ht : t ∈ U)
    (h : ∀ s ∈ U, ContDiffAt ℝ ∞ w s ∧ deriv w s ^ 2 = 1) :
    ∃ b k : ℝ, |k| = 1 ∧ w =ᶠ[𝓝 t] fun s => b+k*s := by
  let k := deriv w t
  let b := w t - k*t
  have hk : k^2 = 1 := (h t ht).2
  have ha : |k| = 1 := by rcases sq_eq_one_iff.mp hk with h|h <;> simp [h]
  have hd := (derivSmooth ho (fun s hs => (h s hs).1) ht).continuousAt
  have he : ∀ᶠ s in 𝓝 t, s ∈ U ∧ deriv w s = k := by
    filter_upwards [ho.eventually_mem ht, hd.eventually (Metric.ball_mem_nhds _ zero_lt_one)]
      with s hs hb
    refine ⟨hs,?_⟩
    change dist (deriv w s) k < 1 at hb
    rw [Real.dist_eq] at hb
    rcases sq_eq_one_iff.mp (h s hs).2 with e|e <;>
      rcases sq_eq_one_iff.mp hk with l|l <;> simp [e,l] at hb ⊢ <;> norm_num at hb
  obtain ⟨δ,hδ,hs⟩ := Metric.mem_nhds_iff.mp he
  have D (s : ℝ) : HasDerivAt (fun z => b+k*z) k s := by
    simpa using (((hasDerivAt_id' s).const_mul k).const_add b)
  have eq : EqOn w (fun s => b+k*s) (Metric.ball t δ) :=
    Metric.isOpen_ball.eqOn_of_deriv_eq (convex_ball _ _).isPreconnected
      (fun z hz => ((h z (hs hz).1).1.differentiableAt (by simp)).differentiableWithinAt)
      (fun z _ => (D z).differentiableAt.differentiableWithinAt)
      (fun z hz => (hs hz).2.trans (D z).deriv.symm) (Metric.mem_ball_self hδ)
      (by dsimp [b]; ring)
  exact ⟨b,k,ha,eq.eventuallyEq_of_mem (Metric.ball_mem_nhds _ hδ)⟩

def Regular (f : M → Euclidean 3) (c : ℝ → M) (t : ℝ) : Prop :=
  ∃ i, deriv (fun s => f (c s) i) t ≠ 0

def charts (S : Manifold 1 a M) (f : M → Euclidean 3) : Atlas M :=
  {e | Chart S f e ∧ ∀ t ∈ e.source, Regular f e t}

omit [T2Space M] in
lemma transitions {e : OpenPartialHomeomorph ℝ M} (he : e ∈ charts S f)
    (ht : t ∈ e.source) : Straight (charts S f) e t := by
  intro d hd hm
  let w := d.symm ∘ e
  let U := e.source ∩ e ⁻¹' d.target
  have ho : IsOpen U := e.isOpen_inter_preimage d.open_target
  have H : ∀ s ∈ U, ContDiffAt ℝ ∞ w s ∧ deriv w s ^ 2 = 1 := by
    intro s hs
    have hw : ContinuousAt w s := (d.symm.continuousAt hs.2).comp (e.continuousAt hs.1)
    have eq : e =ᶠ[𝓝 s] (d : ℝ → M) ∘ w :=
      (ho.eventually_mem hs).mono fun _ hz => (d.right_inv hz.2).symm
    have hds := d.map_target hs.2
    obtain ⟨i,hi⟩ := hd.2 _ hds
    obtain ⟨_,sm,ed,_⟩ := hd.1 _ hds
    obtain ⟨_,sn,ee,_⟩ := he.1 s hs.1
    have sw := smoothFactor hw (u := fun z => f (d z) i) (contDiffAt_pi.mp sm i) hi
      ((contDiffAt_pi.mp sn i).congr_of_eventuallyEq
        (eq.symm.mono fun _ h => congrArg (fun p => f p i) h))
    have E := energy_change (w := w) sm (sw.differentiableAt (by simp)) eq
    refine ⟨sw,?_⟩
    change energy f d (w s) = 1 at ed
    rw [ee,ed,one_mul] at E
    exact E.symm
  obtain ⟨b,k,hk,eq⟩ := rigid ho (show t ∈ U from ⟨ht,hm⟩) H
  refine ⟨b,k,hk,?_⟩
  filter_upwards [eq,ho.eventually_mem ⟨ht,hm⟩] with z hz hs
  rw [← hz]
  exact ⟨d.map_target hs.2,(d.right_inv hs.2).symm⟩

/-- Scalar coordinate of a one-dimensional chart, on the ambient interior. -/
def scalar (d : ModelChart 1 a M) : OpenPartialHomeomorph M ℝ :=
  (InteriorInverse.ambientChart d).trans
    (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).toHomeomorph.toOpenPartialHomeomorph

omit [T2Space M] in
lemma scalar_regular (hf : GoodProjectionData.IsEuclideanImmersion S f)
    {d : ModelChart 1 a M} (hd : d ∈ S.smoothStructure.val)
    (ht : t ∈ (scalar d).target) :
    ContDiffAt ℝ ∞ (f ∘ (scalar d).symm) t ∧ Regular f (scalar d).symm t := by
  let e := scalar d
  let p := e.symm t
  have hp : p ∈ d.source := (e.map_target ht).1.1
  obtain ⟨U,ho,hu,g,hg,eq⟩ := (hf.1 p).2 d hd hp
  have sm := hg.contDiffAt (ho.mem_nhds hu)
  have G := (sm.differentiableAt (by simp)).hasFDerivAt
  have hinj := hf.2 d hd p hp
  rw [FiniteRegularity.coordinateDerivative_eq d f p hp _ ⟨g,G,eq⟩] at hinj
  let L := (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm
  have idL (x : M) : L (e x) = (d x).val := L.apply_symm_apply _
  have htL : L t = (d p).val := by
    have h := idL p
    rw [show e p = t from e.right_inv ht] at h
    exact h
  have heq : f ∘ e.symm =ᶠ[𝓝 t] g ∘ L := by
    filter_upwards [(e.symm.continuousAt ht).eventually eq,e.open_target.eventually_mem ht]
      with z hz h
    change f (e.symm z) = g (L z)
    rw [← hz,← idL,e.right_inv h]
  dsimp only at sm G hinj
  rw [← htL] at sm G hinj
  refine ⟨(sm.comp t L.contDiff.contDiffAt).congr_of_eventuallyEq heq,?_⟩
  have hL : HasDerivAt L (L 1) t := L.toContinuousLinearMap.hasFDerivAt.hasDerivAt
  have D : HasDerivAt (f ∘ e.symm) (fderiv ℝ g (L t) (L 1)) t :=
    (G.comp_hasDerivAt t hL).congr_of_eventuallyEq heq
  by_contra! H
  have zero : fderiv ℝ g (L t) (L 1) = 0 := by
    funext i
    by_contra ne
    apply H
    exact ⟨i, fun he => ne ((hasDerivAt_pi.mp D i).deriv.symm.trans he)⟩
  have h := L.injective (hinj (zero.trans (map_zero _).symm) |>.trans (map_zero L).symm)
  exact one_ne_zero h

omit [T2Space M] in
lemma speed {e : OpenPartialHomeomorph ℝ M}
    (h : ∀ s ∈ e.source, ContDiffAt ℝ ∞ (f ∘ e) s ∧ Regular f e s)
    (ht : t ∈ e.source) :
    0 < energy f e t ∧ ContDiffAt ℝ ∞ (fun s => √(energy f e s)) t := by
  obtain ⟨i,hi⟩ := (h t ht).2
  have pos : 0 < energy f e t :=
    add_pos_of_pos_of_nonneg (Finset.sum_pos' (fun _ _ => sq_nonneg _)
      ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero hi⟩) (sq_nonneg _)
  refine ⟨pos,ContDiffAt.sqrt (f := energy f e) ?_ pos.ne'⟩
  unfold energy
  apply ContDiffAt.add
  · apply ContDiffAt.sum
    intro j _
    exact (derivSmooth e.open_source (fun s hs => contDiffAt_pi.mp (h s hs).1 j) ht).pow 2
  · exact (derivSmooth e.open_source (fun s hs => smoothRadius (h s hs).1) ht).pow 2

lemma primitive {v : ℝ → ℝ} {U : Set ℝ} (ho : IsOpen U) (ht : t ∈ U)
    (hv : ∀ x ∈ U, ContDiffAt ℝ ∞ v x ∧ 0 < v x) :
    ∃ j : OpenPartialHomeomorph ℝ ℝ, t ∈ j.source ∧ j.source ⊆ U ∧
      ∀ s ∈ j.target, ContDiffAt ℝ ∞ j.symm s ∧ HasDerivAt j.symm (v (j.symm s))⁻¹ s := by
  let V := connectedComponentIn U t
  have op : IsOpen V := ho.connectedComponentIn
  have tv : t ∈ V := mem_connectedComponentIn ht
  have sub : V ⊆ U := connectedComponentIn_subset U t
  let g := fun y => ∫ x in t..y, v x
  have sm : ContDiffOn ℝ ∞ v V := fun x hx => (hv x (sub hx)).1.contDiffWithinAt
  have D : ∀ y ∈ V, HasDerivAt g (v y) y := by
    intro y hy
    exact intervalIntegral.integral_hasDerivAt_right
      (sm.continuousOn.mono (isPreconnected_connectedComponentIn.ordConnected.uIcc_subset tv hy)
        |>.intervalIntegrable)
      (sm.continuousOn.stronglyMeasurableAtFilter op y hy) (hv y (sub hy)).1.continuousAt
  have sg : ContDiffOn ℝ ∞ g V := by
    have H := (contDiffOn_succ_iff_deriv_of_isOpen (n := ∞) (f := g) (𝕜 := ℝ) op).mpr
      ⟨fun y hy => (D y hy).differentiableAt.differentiableWithinAt,by simp,
        sm.congr fun y hy => (D y hy).deriv⟩
    simpa using H
  obtain ⟨j,hj,eq⟩ := inverseChart (sg.contDiffAt (op.mem_nhds tv))
    (by rw [(D t tv).deriv]; exact (hv _ ht).2.ne')
  let J := j.restrOpen V op
  refine ⟨J,⟨hj,tv⟩,fun _ h => sub h.2,?_⟩
  intro s hs
  have hx : J.symm s ∈ V := (J.map_target hs).2
  have dn : v (J.symm s) ≠ 0 := (hv _ (sub hx)).2.ne'
  have eq' : (J : ℝ → ℝ) = g := eq
  have dj : HasDerivAt J (v (J.symm s)) (J.symm s) := eq'.symm ▸ D _ hx
  exact ⟨J.contDiffAt_symm_deriv dn hs dj (by rw [eq']; exact sg.contDiffAt (op.mem_nhds hx)),
    J.hasDerivAt_symm hs dn dj⟩

omit [T2Space M] in
lemma cover (hf : GoodProjectionData.IsEuclideanImmersion S f) (hb : IsBoundaryless S)
    (p : M) : ∃ e ∈ charts S f, p ∈ e.target := by
  obtain ⟨d,hd,hp⟩ := S.smoothStructure.property.1.1 p
  have hi : (d p).val ∈ interior (ModelData.modelSet 1 a) := by
    by_contra h
    have h' : p ∈ boundary S :=
      ⟨d,hd,hp,(mem_modelFace_iff_not_mem_interior _).mpr h⟩
    rw [show boundary S = ∅ from hb] at h'
    exact h'
  let e := (scalar d).symm
  have hpe : p ∈ e.target := ⟨⟨hp,hi⟩,mem_univ _⟩
  let v := fun x => √(energy f e x)
  have reg : ∀ x ∈ e.source, ContDiffAt ℝ ∞ (f ∘ e) x ∧ Regular f e x :=
    fun _ hx => scalar_regular hf hd hx
  have hv : ∀ x ∈ e.source, ContDiffAt ℝ ∞ v x ∧ 0 < v x :=
    fun _ hx => ⟨(speed reg hx).2,Real.sqrt_pos.mpr (speed reg hx).1⟩
  obtain ⟨j,hj,sub,D⟩ := primitive e.open_source (e.map_target hpe) hv
  let z := j.symm.trans e
  have data : ∀ y ∈ z.source, ContDiffAt ℝ ∞ j.symm y ∧
      HasDerivAt j.symm (v (j.symm y))⁻¹ y ∧ (v (j.symm y))⁻¹ ≠ 0 := by
    intro y hy
    exact ⟨(D y hy.1).1,(D y hy.1).2,inv_ne_zero (hv _ hy.2).2.ne'⟩
  refine ⟨z,⟨?_,?_⟩,hpe,hj⟩
  · intro y hy
    obtain ⟨sm,dj,nj⟩ := data y hy
    have sn := (reg _ hy.2).1
    have E : energy f z y = 1 := by
      have eq : energy f z y = energy f e (j.symm y) * deriv j.symm y ^ 2 :=
        energy_change (w := j.symm) sn dj.differentiableAt .rfl
      rw [eq,dj.deriv,inv_pow]
      unfold v
      rw [Real.sq_sqrt (speed (t := j.symm y) reg hy.2).1.le,mul_inv_cancel₀ (speed (t := j.symm y) reg hy.2).1.ne']
    refine ⟨⟨d,hd,(e.map_source hy.2).1.1,?_⟩,sn.comp y sm,E,?_⟩
    · have eq : (fun x => (d (z x)).val 0) =ᶠ[𝓝 y] j.symm := by
        filter_upwards [z.open_source.eventually_mem hy] with x hx
        exact e.left_inv hx.2
      exact ⟨sm.congr_of_eventuallyEq eq,by rw [eq.deriv_eq,dj.deriv]; exact nj⟩
    · unfold energy at E
      have H : 0 ≤ ∑ i, deriv (fun s => f (z s) i) y ^ 2 :=
        Finset.sum_nonneg (fun _ _ => sq_nonneg _)
      exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩
  · intro y hy
    obtain ⟨_,dj,nj⟩ := data y hy
    obtain ⟨sn,i,hi⟩ := reg _ hy.2
    have dd := ((contDiffAt_pi.mp sn i).differentiableAt (by simp)).hasDerivAt
    exact ⟨i, (dd.comp y dj).deriv.symm ▸ mul_ne_zero hi nj⟩

omit [T2Space M] in
lemma proper_radius (hp : IsProper f) : IsProper (radius f) := by
  intro K hK
  let r := fun x : Euclidean 3 => ∑ i, x i ^ 2
  apply hp (r ⁻¹' K)
  obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hK.isBounded
  apply (isCompact_closedBall (0 : Euclidean 3) (√R)).of_isClosed_subset
    (hK.isClosed.preimage (show Continuous r by unfold r; fun_prop))
  intro x hx
  have h := hR hx
  rw [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs] at h
  rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  intro i
  rw [Real.norm_eq_abs,← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt ((Finset.single_le_sum (f := fun i => x i ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans ((le_abs_self (r x)).trans h))


omit [T2Space M] in
/-- In the representation by complete unit trajectories the flow is translation.
In a fixed sheet of a unit tangent chart, varying the starting coordinate by
δ varies the entire trajectory by the time shift δ/k. In particular the
dependence on initial position and time is locally affine in flow charts. -/
lemma unitFlow (h : CompleteFlow A) :
    ∃ Φ : ℝ → {c // Trajectory A c} → {c // Trajectory A c},
      (∀ c, Φ 0 c = c) ∧ (∀ s t c, Φ s (Φ t c) = Φ (t+s) c) ∧
      (∀ t c u, (Φ t c).val u = c.val (t+u)) ∧
      ∀ e ∈ A, ∀ x ∈ e.source, ∀ k : ℝ, |k| = 1 →
        ∀ c : {c // Trajectory A c}, (∀ᶠ s in 𝓝 0, c.val s = e (x+k*s)) →
        ∀ᶠ y in 𝓝 x, ∀ d : {c // Trajectory A c},
          (∀ᶠ s in 𝓝 0, d.val s = e (y+k*s)) → d = Φ ((y-x)/k) c := by
  let Φ := fun (t : ℝ) (c : {c // Trajectory A c}) =>
    (⟨fun u => c.val (t+u), (h.2 c.val c.property).2 t⟩ : {c // Trajectory A c})
  refine ⟨Φ,fun c => Subtype.ext (funext fun u => congrArg c.val (zero_add u)),
    fun s t c => Subtype.ext (funext fun u => congrArg c.val (add_assoc t s u).symm),
    fun _ _ _ => rfl,?_⟩
  intro e he x hx k hk c hc
  have kn : k ≠ 0 := by intro eq; simp [eq] at hk
  have tend : Tendsto (fun y : ℝ => (y-x)/k) (𝓝 x) (𝓝 0) := by
    simpa using (show ContinuousAt (fun y : ℝ => (y-x)/k) x by fun_prop).tendsto
  filter_upwards [e.open_source.eventually_mem hx,tend.eventually hc.eventually_nhds] with y hy H
  intro d hd
  apply Subtype.ext
  apply (h.1 e he y hy k hk).unique ⟨d.property,hd⟩
  refine ⟨(Φ _ c).property,?_⟩
  have ht : Tendsto (fun s : ℝ => (y-x)/k+s) (𝓝 0) (𝓝 ((y-x)/k)) := by
    simpa using (show ContinuousAt (fun s : ℝ => (y-x)/k+s) 0 by fun_prop).tendsto
  filter_upwards [ht.eventually H] with s hs
  exact hs.trans (congrArg e (by
    rw [mul_add,mul_div_cancel₀ _ kn]
    ring))

theorem arclength : Arc.arclengthType.{u} := by
  intro a M _ _ S hb
  let := S.topologicalManifold.hausdorff
  obtain ⟨f,hf,hi,hp,hh⟩ := ProperWhitney.exists_proper_embedding S
  let T := RegularLevels.standardEuclideanManifold 3
  have hT := RegularLevels.standardEuclideanManifold_standard 3
  have him := WeakWhitney.toSmoothImmersion S T f hT hf
  have F : Frames (charts S f) := ⟨cover hf hb,fun _ he _ ht => transitions he ht⟩
  exact ⟨T,hT,f,⟨him.1,hi,him.2,hh⟩,hp,proper_radius hp,charts S f,F.cover,
    fun e he => ⟨he.1,F.straight e he⟩,flow F (proper_radius hp) (fun _ he => he.1)⟩

end
end JointTopology.DArclength
