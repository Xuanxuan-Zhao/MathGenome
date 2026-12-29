import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.LaxCompatibility
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.LaxMatrices
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.LinearContinuation
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.LinearAlgebra.Matrix.ToLin

open Set Metric Filter Topology
namespace JointExpansions.AN14
noncomputable section
namespace Compat
abbrev V := Fin 2 → ℂ
abbrev M := Matrix (Fin 2) (Fin 2) ℂ
abbrev Z := ℂ × ℂ

lemma box {t x : ℂ} {P : Z → Prop} (h : ∀ᶠ z in 𝓝 (t,x), P z) :
    ∃ r > 0, ∀ s ∈ ball t r, ∀ y ∈ ball x r, P (s,y) := by
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp h
  rw [← ball_prod_same] at sub
  exact ⟨r,hr,fun _ hs _ hy => sub ⟨hs,hy⟩⟩

def dt (W : Z → V) (z : Z) := deriv (fun s => W (s,z.2)) z.1

lemma time {W : Z → V} {z : Z} (h : DifferentiableAt ℂ W z) :
    HasDerivAt (fun s => W (s,z.2)) (dt W z) z.1 :=
  (h.comp z.1 (show DifferentiableAt ℂ (fun s => (s,z.2)) z.1 by fun_prop)).hasDerivAt

/-- Differentiate the locally uniformly convergent x-slopes in t. -/
lemma mixed {W G : Z → V} {t x : ℂ}
    (h : ∀ᶠ z in 𝓝 (t,x), DifferentiableAt ℂ W z ∧ ContinuousAt G z ∧
      HasDerivAt (fun y => W (z.1,y)) (G z) z.2) :
    HasDerivAt (fun y => dt W (t,y)) (dt G (t,x)) x := by
  obtain ⟨r,hr,H⟩ := box h
  have hx := mem_ball_self (x := x) hr
  let F := fun y s => (y-x)⁻¹ • (W (s,y) - W (s,x))
  have d (y) (hy : y ∈ ball x r) (s) (hs : s ∈ ball t r) :
      HasDerivAt (F y) ((y-x)⁻¹ • (dt W (s,y) - dt W (s,x))) s :=
    ((time (H s hs y hy).1).sub (time (z := (s,x)) (H s hs x hx).1)).const_smul (y-x)⁻¹
  have df : ∀ᶠ y in 𝓝[≠] x, DifferentiableOn ℂ (F y) (ball t r) := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hr)] with y hy
    exact fun s hs => (d y hy s hs).differentiableAt.differentiableWithinAt
  have lim : TendstoLocallyUniformlyOn F (fun s => G (s,x)) (𝓝[≠] x) (ball t r) := by
    apply Metric.tendstoLocallyUniformlyOn_iff.mpr
    intro ε he u hu
    have c := (H u hu x hx).2.1
    have cc : ContinuousAt (fun z : Z => G z - G (z.1,x)) (u,x) :=
      c.sub (c.comp (f := fun z : Z => (z.1,x)) (show ContinuousAt (fun z : Z => (z.1,x)) (u,x) by fun_prop))
    have ev : ∀ᶠ z : Z in 𝓝 (u,x), z.1 ∈ ball t r ∧ z.2 ∈ ball x r ∧
        ‖G z - G (z.1,x)‖ < ε/2 :=
      by
        filter_upwards [continuousAt_fst.preimage_mem_nhds (isOpen_ball.mem_nhds hu),
          continuousAt_snd.preimage_mem_nhds (ball_mem_nhds x hr),
          cc.norm.eventually (gt_mem_nhds (show ‖G (u,x) - G (u,x)‖ < ε/2 by simp [half_pos he]))] with z h1 h2 h3
        exact ⟨h1,h2,h3⟩
    obtain ⟨a,ha,k⟩ := box ev
    refine ⟨ball u a,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ ha),?_⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x ha), self_mem_nhdsWithin]
      with y hy hn s hs
    have ax := mem_ball_self (x := x) ha
    have b := (convex_ball x a).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun w => W (s,w) - (w-x) • G (s,x)) (f' := fun w => G (s,w) - G (s,x))
      (fun w hw => by
        have dw := (H s (k s hs w hw).1 w (k s hs w hw).2.1).2.2
        simpa only [one_smul] using
          (dw.fun_sub (((hasDerivAt_id' w).sub_const x).smul_const (G (s,x)))).hasDerivWithinAt)
      (fun w hw => (k s hs w hw).2.2.le) ax hy
    have ne := sub_ne_zero.mpr (show y ≠ x from hn)
    simp only [sub_self,zero_smul,sub_zero] at b
    rw [dist_comm,dist_eq_norm]
    change ‖(y-x)⁻¹ • (W (s,y) - W (s,x)) - G (s,x)‖ < ε
    rw [← inv_smul_smul₀ ne (G (s,x)), ← smul_sub, norm_smul, norm_inv,
      inv_mul_lt_iff₀ (norm_pos_iff.mpr ne)]
    rw [sub_right_comm]
    exact b.trans_lt (by rw [mul_comm]; exact mul_lt_mul_of_pos_left (half_lt_self he) (norm_pos_iff.mpr ne))
  apply hasDerivAt_iff_tendsto_slope.mpr
  apply ((lim.deriv df isOpen_ball).tendsto_at (mem_ball_self hr)).congr'
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hr)] with y hy
  rw [Function.comp_apply, (d y hy t (mem_ball_self hr)).deriv, slope_def_module]

def act : (Fin 2 → V) →L[ℂ] V →L[ℂ] V :=
  LinearMap.toContinuousLinearMap
    { toFun := fun m => (Matrix.of m).mulVecLin.toContinuousLinearMap
      map_add' := by intros; ext v i; exact congrFun (Matrix.add_mulVec _ _ v) i
      map_smul' := by intro c m; ext v i; exact congrFun (Matrix.smul_mulVec c (Matrix.of m) v) i }

def op (m : M) := act (fun i j => m i j)
lemma apply_op (m : M) (v : V) : op m v = m.mulVec v := rfl

def Reg (A : Z → M) (z : Z) :=
  ∀ i j, DifferentiableAt ℂ (fun w => A w i j) z

lemma Reg.diff {A : Z → M} {z : Z} (h : Reg A z) :
    DifferentiableAt ℂ (fun w => op (A w)) z := by
  have d : DifferentiableAt ℂ (fun w i j => A w i j) z :=
    differentiableAt_pi.mpr fun i => differentiableAt_pi.mpr (h i)
  exact act.differentiableAt.comp z d

def dm (f : ℂ → M) (x : ℂ) : M := Matrix.of fun i j => deriv (fun y => f y i j) x

lemma d_op {f : ℂ → M} {x : ℂ} (h : ∀ i j, DifferentiableAt ℂ (fun y => f y i j) x) :
    HasDerivAt (fun y => op (f y)) (op (dm f x)) x := by
  have d : HasDerivAt (fun y i j => f y i j) (fun i j => dm f x i j) x :=
    hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => (h i j).hasDerivAt
  exact act.hasFDerivAt.comp_hasDerivAt x d

variable {q p : ℂ → ℂ}

def A (q p : ℂ → ℂ) (z : Z) := laxAI q p z.2 z.1
def B (q p : ℂ → ℂ) (z : Z) := laxBI q p z.2 z.1
def Ordinary (q p : ℂ → ℂ) (z : Z) :=
  DifferentiableAt ℂ q z.1 ∧ DifferentiableAt ℂ p z.1 ∧ laxRI q z.2 z.1 ≠ 0

set_option maxHeartbeats 1000000 in
lemma regular {z : Z} (h : Ordinary q p z) : Reg (A q p) z ∧ Reg (B q p) z := by
  obtain ⟨hq,hp,hr⟩ := h
  have dq : DifferentiableAt ℂ (fun w : Z => q w.1) z := hq.comp z differentiableAt_fst
  have dp : DifferentiableAt ℂ (fun w : Z => p w.1) z := hp.comp z differentiableAt_fst
  have dr : DifferentiableAt ℂ (fun w : Z => laxRI q w.2 w.1) z :=
    differentiableAt_snd.sub dq
  have dQ : DifferentiableAt ℂ (fun w : Z => laxQI q p w.2 w.1) z := by
    unfold laxQI hamiltonianI Specs.JointExpansions.AN14.hamiltonianI
    fun_prop
  have hn := mul_ne_zero (two_ne_zero (α := ℂ)) hr
  constructor <;> intro i j <;> fin_cases i <;> fin_cases j <;>
    simp [-one_div,A,B,laxAI,laxBI] <;> fun_prop (disch := assumption)

def defect (q p : ℂ → ℂ) (W : Z → V) (z : Z) := dt W z - op (B q p z) (W z)

def Spectral (q p : ℂ → ℂ) (W : Z → V) (z : Z) :=
  Ordinary q p z ∧ DifferentiableAt ℂ W z ∧
    HasDerivAt (fun y => W (z.1,y)) (op (A q p z) (W z)) z.2

lemma defect_deriv {W : Z → V} {t x : ℂ}
    (h : ∀ᶠ z in 𝓝 (t,x), Spectral q p W z) :
    HasDerivAt (fun y => defect q p W (t,y))
      (op (A q p (t,x)) (defect q p W (t,x)) - (laxCurvatureI q p x t).mulVec (W (t,x))) x := by
  obtain ⟨ho,hw,dx⟩ := h.self_of_nhds
  obtain ⟨ha,hb⟩ := regular ho
  have da := d_op (f := fun s => A q p (s,x)) (x := t) fun i j =>
    (ha i j).comp (f := fun s => (s,x)) t (show DifferentiableAt ℂ (fun s => (s,x)) t by fun_prop)
  have db := d_op (f := fun y => B q p (t,y)) (x := x) fun i j =>
    (hb i j).comp (f := fun y => (t,y)) x (show DifferentiableAt ℂ (fun y => (t,y)) x by fun_prop)
  have m := mixed (W := W) (G := fun z => op (A q p z) (W z)) (t := t) (x := x) (by
    filter_upwards [h] with z hz
    exact ⟨hz.2.1,((regular hz.1).1.diff.clm_apply hz.2.1).continuousAt,hz.2.2⟩)
  unfold dt at m
  rw [(da.clm_apply (time hw)).deriv] at m
  have e : laxCurvatureI q p x t =
      dm (fun y => B q p (t,y)) x - dm (fun s => A q p (s,x)) t +
      B q p (t,x) * A q p (t,x) - A q p (t,x) * B q p (t,x) := rfl
  rw [e]
  convert m.fun_sub (db.clm_apply dx) using 1 <;> try rfl
  simp only [defect, apply_op, Matrix.mulVec_sub, Matrix.sub_mulVec, Matrix.add_mulVec,
    Matrix.mulVec_mulVec]
  abel

lemma necessary {W : Z → V} {t x : ℂ}
    (h : ∀ᶠ z in 𝓝 (t,x), Spectral q p W z ∧
       HasDerivAt (fun s => W (s,z.2)) (op (B q p z) (W z)) z.1) :
    (laxCurvatureI q p x t).mulVec (W (t,x)) = 0 := by
  have d := defect_deriv (h.mono fun _ hz => hz.1)
  have e : (fun y => defect q p W (t,y)) =ᶠ[𝓝 x] (fun _ => 0) := by
    have c : ContinuousAt (fun y => (t,y)) x := by fun_prop
    filter_upwards [c.eventually h] with y hy
    exact sub_eq_zero.mpr hy.2.deriv
  have k := d.unique ((hasDerivAt_const x (0 : V)).congr_of_eventuallyEq e)
  have ez : defect q p W (t,x) = 0 := e.eq_of_nhds
  simpa [ez] using k

lemma construct {t x : ℂ} {r : ℝ} (hr : 0 < r)
    (h : ∀ s ∈ ball t r, ∀ y ∈ ball x r, Ordinary q p (s,y) ∧ laxCurvatureI q p y s = 0)
    (v : V) :
    ∃ W : Z → V, W (t,x) = v ∧ ∀ᶠ z in 𝓝 (t,x), Spectral q p W z ∧
       HasDerivAt (fun s => W (s,z.2)) (op (B q p z) (W z)) z.1 := by
  have ht := mem_ball_self (x := t) hr
  have hx := mem_ball_self (x := x) hr
  have o : IsOpen (ball t r ×ˢ ball x r) := isOpen_ball.prod isOpen_ball
  have bt : DifferentiableOn ℂ (fun z : Z => op (B q p (z.2,x))) (univ ×ˢ ball t r) := by
    intro z hz
    exact (((regular (h z.2 hz.2 x hx).1).2.diff).comp (f := fun w : Z => (w.2,x)) z
      (by fun_prop)).differentiableWithinAt
  obtain ⟨Y,hy,iy⟩ := Linear.disk isOpen_univ ht bt (differentiableOn_const v)
  let b := fun s => Y (0,s)
  have db (s) (hs : s ∈ ball t r) : HasDerivAt b (op (B q p (s,x)) (b s)) s :=
    hy.2 0 (mem_univ _) s hs
  have ax : DifferentiableOn ℂ (fun z => op (A q p z)) (ball t r ×ˢ ball x r) :=
    fun z hz => (regular (h z.1 hz.1 z.2 hz.2).1).1.diff.differentiableWithinAt
  obtain ⟨W,hw,iw⟩ := Linear.disk isOpen_ball hx ax
    (show DifferentiableOn ℂ b (ball t r) from
      fun s hs => (db s hs).differentiableAt.differentiableWithinAt)
  have sp (z : Z) (hz : z ∈ ball t r ×ˢ ball x r) : Spectral q p W z :=
    ⟨(h _ hz.1 _ hz.2).1,hw.1.differentiableAt (o.mem_nhds hz),hw.2 _ hz.1 _ hz.2⟩
  refine ⟨W,(iw t ht).trans (iy 0 (mem_univ _)),?_⟩
  filter_upwards [o.mem_nhds (show (t,x) ∈ ball t r ×ˢ ball x r from ⟨ht,hx⟩)] with z hz
  obtain ⟨s,y⟩ := z
  obtain ⟨hs,hy'⟩ := hz
  refine ⟨sp (s,y) ⟨hs,hy'⟩,?_⟩
  let C := fun w => op (A q p (s,w))
  have cc : ContinuousOn C (ball x r) :=
    ax.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hm => ⟨hs,hm⟩)
  have ini : defect q p W (s,x) = 0 := by
    have e : (fun u => W (u,x)) =ᶠ[𝓝 s] b :=
      eventually_of_mem (isOpen_ball.mem_nhds hs) iw
    unfold defect dt
    dsimp only
    rw [((db s hs).congr_of_eventuallyEq e).deriv, iw s hs, sub_self]
  have dd (w) (hm : w ∈ ball x r) :
      HasDerivAt (fun u => defect q p W (s,u)) (C w (defect q p W (s,w))) w := by
    have d := defect_deriv (q := q) (p := p) (W := W) (t := s) (x := w)
      (eventually_of_mem (o.mem_nhds ⟨hs,hm⟩) sp)
    rw [(h s hs w hm).2,Matrix.zero_mulVec,sub_zero] at d
    exact d
  have eq : defect q p W (s,y) = 0 :=
    Linear.unique (Z := fun _ => 0) isOpen_ball (convex_ball _ _).isPreconnected cc hx dd
      (fun w _ => by rw [map_zero]; exact hasDerivAt_const w _) ini hy'
  rw [← sub_eq_zero.mp eq]
  exact time (sp (s,y) ⟨hs,hy'⟩).2.1

end Compat

open Compat

set_option maxHeartbeats 1600000 in
theorem laxCompatibilityI : Specs.JointExpansions.AN14.laxCompatibilityIType := by
  intro q p D ho hd
  constructor
  · intro sol z hz
    obtain ⟨t,x⟩ := z
    ext i j
    obtain ⟨W,init,hw⟩ := sol (t,x) hz (Pi.single j 1)
    have k := necessary (W := W) (q := q) (p := p) (t := t) (x := x) (by
      filter_upwards [ho.mem_nhds hz,hw] with w h1 h2
      exact ⟨⟨hd w h1,h2.1,h2.2.1⟩,h2.2.2⟩)
    rw [init,Matrix.mulVec_single_one] at k
    exact congrFun k i
  · intro flat z hz v
    obtain ⟨t,x⟩ := z
    obtain ⟨r,hr,sub⟩ := box (t := t) (x := x) (P := fun w => w ∈ D) (ho.mem_nhds hz)
    obtain ⟨W,init,hw⟩ := construct (t := t) (x := x) (q := q) (p := p) hr (fun s hs y hy =>
      ⟨hd (s,y) (sub s hs y hy),flat (s,y) (sub s hs y hy)⟩) v
    exact ⟨W,init,hw.mono fun _ h => ⟨h.1.2.1,h.1.2.2,h.2⟩⟩

end
end JointExpansions.AN14
