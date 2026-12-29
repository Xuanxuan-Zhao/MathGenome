import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.C06_AVERAGED_OSCILLATOR
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.C06_AVERAGING
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace JointExpansions.AN15.Duffing
open Set Real Averaging

def field (γ k t : ℝ) (x : Plane) : Plane :=
  let d := 2*γ*(rot t x).2 + k*(rot t x).1^3
  (d * sin t, -d * cos t)

def avg (γ k : ℝ) (x : Plane) : Plane :=
  let w := 3*k/8*(x.1^2+x.2^2)
  (-γ*x.1+w*x.2, -γ*x.2-w*x.1)

private def prim (A B C D E F G H t : ℝ) : ℝ :=
  (B-A)/2 * (sin t*cos t) + C/2 * sin t^2 +
  F/4 * sin t^4 + (-G/4) * cos t^4 +
  ((-5*D+3*E+H)/8) * (sin t^3*cos t) +
  ((-3*D+5*E-H)/8) * (sin t*cos t^3) +
  ((A+B)/2+(3*D+3*E+H)/8) * t

set_option maxHeartbeats 800000 in
private lemma dprim (A B C D E F G H t : ℝ) :
    HasDerivAt (prim A B C D E F G H)
      (A*sin t^2+B*cos t^2+C*sin t*cos t+D*sin t^4+E*cos t^4+
        F*sin t^3*cos t+G*sin t*cos t^3+H*sin t^2*cos t^2) t := by
  have s := hasDerivAt_sin t
  have c := hasDerivAt_cos t
  have h := (((((((s.fun_mul c).const_mul ((B-A)/2)).add
    ((s.fun_pow 2).const_mul (C/2))).add ((s.fun_pow 4).const_mul (F/4))).add
    ((c.fun_pow 4).const_mul (-G/4))).add
    (((s.fun_pow 3).fun_mul c).const_mul ((-5*D+3*E+H)/8))).add
    ((s.fun_mul (c.fun_pow 3)).const_mul ((-3*D+5*E-H)/8))).add
    ((hasDerivAt_id' t).const_mul ((A+B)/2+(3*D+3*E+H)/8))
  convert h using 1 <;> try rfl
  linear_combination ((A+B)/2+(3*D+3*E+H)/8*(sin t^2+cos t^2+1)) *
    sin_sq_add_cos_sq t

set_option maxHeartbeats 1000000 in
lemma field_mean (γ k : ℝ) (x : Plane) : mean (2*π) (field γ k) x = avg γ k x := by
  obtain ⟨a,b⟩ := x
  let u := prim (-2*γ*a) 0 (2*γ*b) (k*b^3) 0 (3*k*a*b^2) (k*a^3) (3*k*a^2*b)
  let v := prim 0 (-2*γ*b) (2*γ*a) 0 (-k*a^3) (-k*b^3) (-3*k*a^2*b) (-3*k*a*b^2)
  have hd (t : ℝ) : HasDerivAt (fun s => (u s,v s)) (field γ k t (a,b)) t := by
    convert (dprim (-2*γ*a) 0 (2*γ*b) (k*b^3) 0 (3*k*a*b^2) (k*a^3) (3*k*a^2*b) t).prodMk
      (dprim 0 (-2*γ*b) (2*γ*a) 0 (-k*a^3) (-k*b^3) (-3*k*a^2*b) (-3*k*a*b^2) t) using 1
    ext <;> simp only [field, rot] <;> ring
  have hc : Continuous (fun t => field γ k t (a,b)) := by unfold field rot; fun_prop
  unfold mean
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (hc.intervalIntegrable _ _)]
  have hp := pi_pos
  ext <;> simp [u,v,prim,avg,sin_two_pi,cos_two_pi] <;> field_simp <;> ring

set_option maxHeartbeats 1000000 in
lemma smoothData (γ k : ℝ) :
    ∃ d, Data (2*π) univ (field γ k) ∧ Joint univ d ∧ Spatial univ (field γ k) d := by
  refine ⟨fun t => fderiv ℝ (field γ k t), ⟨?_,?_⟩,?_,?_⟩
  · unfold Joint field rot
    fun_prop
  · intro x _ t
    simp [field, rot, sin_add_two_pi, cos_add_two_pi]
  · have h : ContDiff ℝ 1 (Function.uncurry
        (fun p : Plane × ℝ => field γ k p.2)) := by
      unfold Function.uncurry field rot
      fun_prop
    have hd : Continuous (fun p : Plane × ℝ => fderiv ℝ (field γ k p.2) p.1) :=
      (ContDiff.fderiv (f := fun p : Plane × ℝ => field γ k p.2) (g := Prod.fst)
        h (contDiff_fst (n := 0)) (by simp)).continuous
    unfold Joint
    have hh := hd.comp (show Continuous (fun p : ↥(Set.univ : Set Plane) × ℝ => (p.1.val,p.2)) by fun_prop)
    exact hh
  · intro t x _
    have h : ContDiff ℝ 1 (field γ k t) := by unfold field rot; fun_prop
    exact (h.differentiable_one x).hasFDerivAt

def slow (γ k : ℝ) (x : Plane) (t : ℝ) : Plane :=
  exp (-γ*t) • rot (phase γ k x t) x

lemma radius (t : ℝ) (x : Plane) :
    (rot t x).1^2 + (rot t x).2^2 = x.1^2 + x.2^2 := by
  simp only [rot]
  linear_combination (x.1^2+x.2^2) * sin_sq_add_cos_sq t

set_option maxHeartbeats 600000 in
lemma slow_deriv (γ k : ℝ) (x : Plane) (t : ℝ) :
    HasDerivAt (slow γ k x) (avg γ k (slow γ k x t)) t := by
  have hc : Continuous (fun u : ℝ => exp (-2*γ*u)) := by fun_prop
  have hp : HasDerivAt (phase γ k x) (3*k/8*(x.1^2+x.2^2)*exp (-2*γ*t)) t :=
    (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_mul _
  have he := ((hasDerivAt_id' t).const_mul (-γ)).exp
  have hq := (hp.cos.const_mul x.1).add (hp.sin.const_mul x.2)
  have hv := (hp.sin.const_mul (-x.1)).add (hp.cos.const_mul x.2)
  have hr : (slow γ k x t).1^2 + (slow γ k x t).2^2 =
      (x.1^2+x.2^2)*exp (-2*γ*t) := by
    rw [show -2*γ*t = -γ*t + -γ*t by ring, exp_add,
      ← radius (phase γ k x t) x]
    simp only [slow, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  unfold avg
  rw [hr]
  convert (he.fun_mul hq).prodMk (he.fun_mul hv) using 1 <;> try rfl
  ext <;> simp [slow,rot] <;> ring

lemma rotate_deriv {S : Set ℝ} {z : ℝ → Plane} {t D : ℝ}
    (h : HasDerivWithinAt z (D*sin t, -D*cos t) S t) :
    HasDerivWithinAt (fun u => rot u (z u))
      ((rot t (z t)).2, -(rot t (z t)).1 - D) S t := by
  have a : HasDerivWithinAt (fun u => (z u).1) (D*sin t) S t :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t h
  have b : HasDerivWithinAt (fun u => (z u).2) (-D*cos t) S t :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t h
  have s := (hasDerivAt_sin t).hasDerivWithinAt (s := S)
  have c := (hasDerivAt_cos t).hasDerivWithinAt (s := S)
  convert ((a.fun_mul c).add (b.fun_mul s)).prodMk
    ((a.neg.fun_mul s).add (b.fun_mul c)) using 1 <;> try rfl
  ext <;> simp only [rot, Pi.neg_apply]
  · ring
  · linear_combination D * sin_sq_add_cos_sq t

lemma rot_bound (t : ℝ) (x : Plane) : ‖rot t x‖ ≤ 2 * ‖x‖ := by
  have aux (a b c d : ℝ) (ha : |a| ≤ ‖x‖) (hb : |b| ≤ ‖x‖)
      (hc : |c| ≤ 1) (hd : |d| ≤ 1) : |a*c+b*d| ≤ 2 * ‖x‖ := by
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul, two_mul]
    exact add_le_add ((mul_le_of_le_one_right (abs_nonneg a) hc).trans ha)
      ((mul_le_of_le_one_right (abs_nonneg b) hd).trans hb)
  have ha : |x.1| ≤ ‖x‖ := by simp [Prod.norm_def]
  have hb : |x.2| ≤ ‖x‖ := by simp [Prod.norm_def]
  rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs]
  exact ⟨aux _ _ _ _ ha hb (abs_cos_le_one t) (abs_sin_le_one t),
    aux (-x.1) _ _ _ (by rwa [abs_neg]) hb (abs_sin_le_one t) (abs_cos_le_one t)⟩

theorem duffing : duffingExpected := by
  intro γ k x T _ hT
  obtain ⟨d,hf,hd,hs⟩ := smoothData γ k
  have hy : ODE.C1OnInterval 0 T (slow γ k x)
      (fun t => mean (2*π) (field γ k) (slow γ k x t)) := by
    simp only [field_mean]
    have hc : Continuous (slow γ k x) :=
      continuous_iff_continuousAt.mpr fun t => (slow_deriv γ k x t).continuousAt
    exact ⟨((show Continuous (avg γ k) by unfold avg; fun_prop).comp hc).continuousOn,
      fun t _ => (slow_deriv γ k x t).hasDerivWithinAt⟩
  obtain ⟨C,δ,hC,hδ,h⟩ := averaging (2*π) T 0 univ (field γ k) d
    (fun _ _ _ => 0) (slow γ k x) (by positivity) hT.le isOpen_univ hf hd hs
    ⟨1,0,0,one_pos,fun ε _ => ⟨continuousOn_const, fun t _ => by simp⟩⟩
    (fun _ _ => mem_univ _) hy
  refine ⟨2*C,δ,by positivity,hδ,?_⟩
  intro ε hε
  have h0 : slow γ k x 0 = x := by simp [slow,phase,rot]
  obtain ⟨z,⟨ht,hz,_,hz'⟩,_,herr⟩ := h ε hε x (by simp [h0])
  have hc : ContinuousOn z (Icc 0 (T/ε)) := fun t ht' => (hz' t ht').continuousWithinAt
  refine ⟨fun t => rot t (z t), ⟨ht, by simp [hz,rot], ?_, ?_⟩, ?_⟩
  · unfold rot
    fun_prop
  · intro t ht'
    apply rotate_deriv
    have hh := hz' t ht'
    simp only [smul_zero, add_zero, field, Prod.smul_mk, smul_eq_mul] at hh
    convert hh using 1
    ext <;> simp <;> ring
  · intro t ht'
    have he : rot t (z t) - exp (-γ*(ε*t)) • rot (t + phase γ k x (ε*t)) x =
        rot t (z t - slow γ k x (ε*t)) := by
      ext <;> simp [slow,rot,sin_add,cos_add] <;> ring
    rw [he, mul_assoc]
    exact (rot_bound _ _).trans (mul_le_mul_of_nonneg_left (herr t ht') (by norm_num))

end JointExpansions.AN15.Duffing
