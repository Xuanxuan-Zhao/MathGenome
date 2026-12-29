import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.DegenerateV
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.LinearContinuation
import Mathlib.Tactic.FieldSimp

open Set Filter Topology Metric
noncomputable section
namespace JointExpansions.AN14.Painleve
private theorem extendSystem {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (L : E →L[ℂ] E) (a : ℂ) (f : ℂ → E)
    (hf : ∀ᶠ z in 𝓝 a, HasDerivAt f (L (f z)) z) :
    ∃ g : ℂ → E, g =ᶠ[𝓝 a] f ∧ ∀ z, HasDerivAt g (L (g z)) z := by
  let D := fun z : ℂ => ball a (dist z a + 1)
  have ha (z) : a ∈ D z := mem_ball_self (by positivity)
  have hz (z) : z ∈ D z := mem_ball.mpr (by linarith)
  have ex (z : ℂ) : ∃ g : ℂ → E, g a = f a ∧
      ∀ w ∈ D z, HasDerivAt g (L (g w)) w := by
    obtain ⟨Y,hY,h0⟩ := Linear.disk (V := (univ : Set ℂ))
      (A := fun _ => L) (b := fun _ => f a) isOpen_univ (ha z)
      (differentiableOn_const _) (differentiableOn_const _)
    exact ⟨fun w => Y (0,w), h0 0 trivial, hY.2 0 trivial⟩
  choose Y h0 hY using ex
  let g := fun z => Y z z
  have agree (z) : EqOn g (Y z) (D z) := by
    intro w hw
    exact Linear.unique (A := fun _ => L) (U := D w ∩ D z)
      (isOpen_ball.inter isOpen_ball)
      (((convex_ball a _).inter (convex_ball a _)).isPreconnected)
      continuousOn_const ⟨ha w, ha z⟩ (fun x hx => hY w x hx.1)
      (fun x hx => hY z x hx.2) ((h0 w).trans (h0 z).symm) ⟨hz w, hw⟩
  have dg (z) : HasDerivAt g (L (g z)) z :=
    (hY z z (hz z)).congr_of_eventuallyEq
      (eventually_of_mem (isOpen_ball.mem_nhds (hz z)) (fun _ h => agree z h))
  obtain ⟨r,hr,hs⟩ := Metric.eventually_nhds_iff.mp hf
  refine ⟨g, ?_, dg⟩
  exact eventually_of_mem (ball_mem_nhds a hr) fun z h =>
    Linear.unique (A := fun _ => L) isOpen_ball (convex_ball a r).isPreconnected
      continuousOn_const (mem_ball_self hr) (fun x _ => dg x)
      (fun x hx => hs hx) (h0 a) h

private theorem extendAffine (a k b : ℂ) (v : ℂ → ℂ)
    (hv : ∀ᶠ z in 𝓝 a, HasDerivAt v (deriv v z) z ∧
      HasDerivAt (deriv v) (k*v z+b) z) :
    ∃ u : ℂ → ℂ, u =ᶠ[𝓝 a] v ∧ (∀ z, AnalyticAt ℂ u z) ∧
      ∀ z, deriv (deriv u) z = k*u z+b := by
  let X := ContinuousLinearMap.fst ℂ ℂ (ℂ × ℂ)
  let T := ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ)
  let V := (ContinuousLinearMap.fst ℂ ℂ ℂ).comp T
  let W := (ContinuousLinearMap.snd ℂ ℂ ℂ).comp T
  let L := V.prod ((k • X + b • W).prod (0 : ℂ × ℂ × ℂ →L[ℂ] ℂ))
  obtain ⟨g,hg,dg⟩ := extendSystem L a (fun z => (v z, deriv v z, 1)) (by
    filter_upwards [hv] with z h
    change HasDerivAt _ (deriv v z, k*v z+b*1, (0 : ℂ)) z
    rw [mul_one]
    exact h.1.prodMk (h.2.prodMk (hasDerivAt_const z (1 : ℂ))))
  have dx (z) : HasDerivAt (X ∘ g) (V (g z)) z :=
    X.hasFDerivAt.comp_hasDerivAt z (dg z)
  have dw (z) : HasDerivAt (W ∘ g) 0 z :=
    W.hasFDerivAt.comp_hasDerivAt z (dg z)
  have hw (z) : W (g z) = 1 := by
    have e := is_const_of_deriv_eq_zero (fun t => (dw t).differentiableAt)
      (fun t => (dw t).deriv) z a
    change W (g z) = W (g a) at e
    rw [e, hg.eq_of_nhds]
    rfl
  refine ⟨X ∘ g, hg.mono fun z h => congrArg X h,
    Differentiable.analyticAt (fun z => (dx z).differentiableAt), fun z => ?_⟩
  have dv : HasDerivAt (V ∘ g) (k*X (g z)+b*W (g z)) z :=
    V.hasFDerivAt.comp_hasDerivAt z (dg z)
  rw [show deriv (X ∘ g) = V ∘ g from funext fun t => (dx t).deriv,
    dv.deriv, hw, mul_one]
  rfl

private def acc (p : Parameters) (x z : ℂ) :=
  (1/(2*x)+1/(x-1))*z^2 + (x-1)^2*(p.α*x+p.β/x)

private def energy (p : Parameters) (x z : ℂ) :=
  z^2/(x*(x-1)^2) - 2*p.α*x + 2*p.β/x

private theorem liftV (p : Parameters) (a : ℂ) (y : ℂ → ℂ)
    (hg : p.γ = 0) (hd : p.δ = 0) (hy : RegularAt .V p (Complex.exp a) y) :
    let f := y ∘ Complex.exp
    ∀ᶠ t in 𝓝 a, f t ≠ 0 ∧ f t - 1 ≠ 0 ∧ HasDerivAt f (deriv f t) t ∧
      HasDerivAt (deriv f) (acc p (f t) (deriv f t)) t := by
  intro f
  have H := (Complex.continuous_exp.continuousAt (x := a)).eventually
    (hy.1.eventually_analyticAt.and hy.2)
  have e : deriv f =ᶠ[𝓝 a] fun t => deriv y (Complex.exp t) * Complex.exp t := by
    filter_upwards [H] with t h
    exact (h.1.differentiableAt.hasDerivAt.comp t (Complex.hasDerivAt_exp t)).deriv
  filter_upwards [H, e.eventuallyEq_nhds] with t h he
  have ho := h.2.1.2
  simp [exceptional] at ho
  refine ⟨ho.1, sub_ne_zero.mpr ho.2,
    (h.1.differentiableAt.comp t (Complex.hasDerivAt_exp t).differentiableAt).hasDerivAt, ?_⟩
  have d := (h.1.deriv.differentiableAt.hasDerivAt.comp t
    (Complex.hasDerivAt_exp t)).mul (Complex.hasDerivAt_exp t)
  apply HasDerivAt.congr_of_eventuallyEq _ he
  rw [he.eq_of_nhds]
  convert d using 1 <;> try rfl
  simp only [f, Function.comp_apply, h.2.2, rhs, A, B, C, hg, hd, acc,
    zero_mul, zero_div, add_zero]
  have hx := Complex.exp_ne_zero t
  have h0 := ho.1
  have h1 := sub_ne_zero.mpr ho.2
  field_simp
  ring

private theorem energyDeriv (p : Parameters) (f : ℂ → ℂ) (t : ℂ)
    (h0 : f t ≠ 0) (h1 : f t - 1 ≠ 0) (hf : HasDerivAt f (deriv f t) t)
    (hd : HasDerivAt (deriv f) (acc p (f t) (deriv f t)) t) :
    HasDerivAt (fun s => energy p (f s) (deriv f s)) 0 t := by
  have d := (((hd.pow 2).div (hf.mul ((hf.sub_const 1).pow 2))
    (mul_ne_zero h0 (pow_ne_zero 2 h1))).sub (hf.const_mul (2*p.α))).add
      ((hasDerivAt_const t (2*p.β)).div hf h0)
  convert d using 1 <;> try rfl
  simp only [acc, Pi.pow_apply, Pi.mul_apply, Nat.cast_ofNat]
  field_simp
  ring

private theorem affineDeriv (p : Parameters) (f : ℂ → ℂ) (t : ℂ)
    (h0 : f t ≠ 0) (h1 : f t - 1 ≠ 0) (hf : HasDerivAt f (deriv f t) t)
    (hd : HasDerivAt (deriv f) (acc p (f t) (deriv f t)) t) :
    let J := energy p (f t) (deriv f t)
    HasDerivAt (fun s => -deriv f s / (f s - 1)^2)
      ((J+2*p.α-2*p.β)*(f t-1)⁻¹ + (J/2+2*p.α)) t := by
  intro J
  have d := hd.neg.div ((hf.sub_const 1).pow 2) (pow_ne_zero 2 h1)
  convert d using 1
  simp only [J, energy, acc, Pi.pow_apply, Pi.neg_apply, Nat.cast_ofNat]
  field_simp
  ring

private theorem firstIntegral (p : Parameters) (x z : ℂ) (h0 : x ≠ 0) (h1 : x-1 ≠ 0) :
    let J := energy p x z
    let u := (x-1)⁻¹
    (-z/(x-1)^2)^2 = J*u*(u+1) + 2*p.α*(u+1)^2 - 2*p.β*u^2 := by
  simp only [energy]
  field_simp
  ring

theorem degenerateV : Spec.degenerateV := by
  intro p a y hg hd hy f
  have H := liftV p a y hg hd hy
  let E := fun t => energy p (f t) (deriv f t)
  have hE : ∀ᶠ t in 𝓝 a, HasDerivAt E 0 t := by
    filter_upwards [H] with t h
    exact energyDeriv p f t h.1 h.2.1 h.2.2.1 h.2.2.2
  obtain ⟨r,hr,hs⟩ := Metric.eventually_nhds_iff.mp hE
  let J := E a
  have hj : ∀ᶠ t in 𝓝 a, J = E t := by
    filter_upwards [ball_mem_nhds a hr] with t ht
    exact isOpen_ball.is_const_of_deriv_eq_zero (convex_ball a r).isPreconnected
      (fun z hz => (hs hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (hs hz).deriv) (mem_ball_self hr) ht
  let v := fun t => (f t - 1)⁻¹
  have dv : ∀ᶠ t in 𝓝 a, HasDerivAt v (-deriv f t / (f t - 1)^2) t := by
    filter_upwards [H] with t h
    exact (h.2.2.1.sub_const 1).inv h.2.1
  have ev : deriv v =ᶠ[𝓝 a] fun t => -deriv f t / (f t - 1)^2 :=
    dv.mono fun _ h => h.deriv
  obtain ⟨u,hu,au,du⟩ := extendAffine a (J+2*p.α-2*p.β) (J/2+2*p.α) v (by
    filter_upwards [H, hj, dv, ev.eventuallyEq_nhds] with t h j d e
    refine ⟨d.differentiableAt.hasDerivAt, ?_⟩
    rw [j]
    exact (affineDeriv p f t h.1 h.2.1 h.2.2.1 h.2.2.2).congr_of_eventuallyEq e)
  refine ⟨J, u, hj.and hu, au, ?_, du, ?_, ?_⟩
  · let lhs := fun t => deriv u t ^ 2
    let rhs' := fun t => J*u t*(u t+1) + 2*p.α*(u t+1)^2 - 2*p.β*u t^2
    have hl : AnalyticOnNhd ℂ lhs univ := fun t _ => (au t).deriv.pow 2
    have hr' : AnalyticOnNhd ℂ rhs' univ := by
      intro t _
      have h := (au t).add (analyticAt_const (v := (1 : ℂ)))
      exact (((analyticAt_const.mul (au t)).mul h).add
        (analyticAt_const.mul (h.pow 2))).sub (analyticAt_const.mul ((au t).pow 2))
    have eq : lhs =ᶠ[𝓝 a] rhs' := by
      filter_upwards [H, hu, hu.deriv.trans ev, hj] with t h e d j
      simp only [lhs, rhs', d, e, j]
      exact firstIntegral p (f t) (deriv f t) h.1 h.2.1
    exact congrFun (hl.eq_of_eventuallyEq hr' eq)
  · intro t
    exact (MeromorphicAt.const (1 : ℂ) t).add (au t).meromorphicAt.inv
  · filter_upwards [hu] with t h
    simp only [h, v, inv_inv]
    ring

end JointExpansions.AN14.Painleve
