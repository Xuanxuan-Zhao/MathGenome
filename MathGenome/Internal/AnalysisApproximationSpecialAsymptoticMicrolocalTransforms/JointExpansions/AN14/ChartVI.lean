import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.ChartVI
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

noncomputable section
open Filter Topology
namespace JointExpansions.AN14.Painleve.ChartRow
namespace VIChart

set_option maxHeartbeats 2000000

attribute [local fun_prop] analyticAt_fst analyticAt_snd
variable {a x u y : ℂ}

private lemma dx (h : x-1 ≠ 0) (t : ℂ) :
    deriv (fun z : ℂ => t/(z-1)) x = -t/(x-1)^2 := by
  rw [deriv_const_div (d := fun z : ℂ => z-1) t (by fun_prop) h, ((hasDerivAt_id' x).sub_const 1).deriv, mul_one]

private lemma dxx (h : x-1 ≠ 0) (t : ℂ) :
    deriv (deriv (fun z : ℂ => t/(z-1))) x = 2*t/(x-1)^3 := by
  have e : deriv (fun z : ℂ => t/(z-1)) =ᶠ[𝓝 x] fun z => -t/(z-1)^2 :=
    ((continuousAt_id.sub continuousAt_const).eventually_ne h).mono fun _ hz => dx hz t
  rw [e.deriv_eq, deriv_const_div (d := fun z : ℂ => (z-1)^2) (-t) (by fun_prop) (pow_ne_zero 2 h),
    deriv_fun_pow (f := fun z : ℂ => z-1) (by fun_prop) 2, ((hasDerivAt_id' x).sub_const 1).deriv]
  field_simp
  ring

private def D (x y : ℂ) := (1/(y-1)+1/(y-x))/(2*(x-1))
private def J (x y : ℂ) := -1/((x-1)*x*(y-x))-2*D x y/(x-1)
private def Q (x y : ℂ) := (1/(y-1)+1/(x*(y-x))-1/x)/(2*(x-1)^2)
private def P (x y : ℂ) := (y-1)*(y-x)
private def K (p : Parameters) (x y : ℂ) :=
  (1/2+(x-1)*y*D x y-2)/(x-1)^2 - B .VI x y/(x-1) +
    P x y/(x^2*(x-1)^2)*(p.α+p.γ*(x-1)/(y-1)^2+p.δ*x*(x-1)/(y-x)^2)
private def M (x y : ℂ) := x^2*(x-1)/(2*P x y)
private def W (p : Parameters) (x y : ℂ) :=
  -p.α*y+p.γ*(x-1)/(y-1)+p.δ*x*(x-1)/(y-x)-x^2*y/(2*P x y)

private def Good (x y : ℂ) := x ≠ 0 ∧ x-1 ≠ 0 ∧ y ≠ 0 ∧ y-1 ≠ 0 ∧ y-x ≠ 0

private lemma transform (p : Parameters) (t d : ℂ) (h : Good x y) (ht : t = (x-1)*y) :
    t*(x-1)*(rhs .VI p x y (-t/(x-1)^2 + d/(x-1)) -
      2*t/(x-1)^3 - 2*(-d/(x-1)^2)) =
    (1/2+t*D x y)*d^2 + t^2*J x y*d + p.β*P x y/x + t^2*K p x y := by
  obtain ⟨hx,hl,hy,h1,h2⟩ := h
  have ha : t*A .VI x y/(x-1) = 1/2+t*D x y := by
    rw [ht]; simp only [A,D]; field_simp; ring
  have hb : B .VI x y + 1/(x-1) - 2*t*D x y/(x-1) = t*J x y := by
    rw [ht]; simp only [B,J]; field_simp; ring
  have hc : t*(x-1)*C .VI p x y = p.β*P x y/x +
      t^2*(P x y/(x^2*(x-1)^2)*(p.α+p.γ*(x-1)/(y-1)^2+p.δ*x*(x-1)/(y-x)^2)) := by
    rw [ht]; simp only [C,P]; field_simp; ring
  unfold rhs K
  rw [← ht]
  linear_combination (norm := (field_simp; ring)) (d-t/(x-1))^2 * ha + t*d * hb + hc

private lemma cancel (t : ℂ) (h : Good x y) (ht : t = (x-1)*y) :
    1/2+t*D x y - P x y/(2*x) = t^2*Q x y := by
  obtain ⟨hx,hl,hy,h1,h2⟩ := h
  rw [ht]; unfold D P Q; field_simp; ring

private lemma energyId (p : Parameters) (t d : ℂ) (h : Good x y) (ht : t = (x-1)*y) :
    t*EnergyRow.VI₀.E p x y (-t/(x-1)^2 + d/(x-1)) =
    M x y*d^2 + p.β*x*(x-1) + t*W p x y := by
  obtain ⟨hx,hl,hy,h1,h2⟩ := h
  rw [ht]
  simp only [EnergyRow.E, EnergyRow.m, EnergyRow.n, EnergyRow.c, EnergyRow.equation,M,W,P]
  field_simp
  ring

private lemma dy (x u : ℂ) : deriv (VI₀.Y x) u = 1/(x-1) := by
  change deriv (fun t : ℂ => t/(x-1)) u = _
  simp [deriv_div_const]

private lemma dys (x u : ℂ) : deriv (VI₀Sq.Y x) u = 2*u/(x-1) := by
  change deriv (fun t : ℂ => t^2/(x-1)) u = _
  simp [deriv_div_const]

private lemma rlin (p : Parameters) (d : ℂ) (h : Good x (u/(x-1))) :
    u*VI₀.R p x u d = (1/2+u*D x (u/(x-1)))*d^2 +
      u^2*J x (u/(x-1))*d + p.β*P x (u/(x-1))/x + u^2*K p x (u/(x-1)) := by
  have hl := h.2.1
  rw [← transform p u d h (by field_simp)]
  unfold R Z
  rw [funext (dy x)]
  simp only [show VI₀.energy.equation = .VI from rfl,
    show VI₀.Y = fun x u => u/(x-1) from rfl, dx hl, dxx hl]
  simp [deriv_div_const]
  ring

private lemma rsq (p : Parameters) (hp : p.β = 0) (d : ℂ) (hu : u ≠ 0)
    (h : Good x (u^2/(x-1))) :
    u*VI₀Sq.R p x u d = (2*u^2*D x (u^2/(x-1)))*d^2 +
      u^3*J x (u^2/(x-1))*d + u^2*K p x (u^2/(x-1))/2 := by
  have hl := h.2.1
  have e := transform p (u^2) (2*u*d) h (by field_simp)
  rw [hp] at e
  unfold R Z
  rw [funext (dys x)]
  simp only [show VI₀Sq.energy.equation = .VI from rfl,
    show VI₀Sq.Y = fun x u => u^2/(x-1) from rfl, dx hl, dxx hl]
  simp [deriv_div_const]
  linear_combination (norm := (field_simp; ring)) 1/(2*u^2) * e

private lemma near (ha : a ≠ 0) (hb : a-1 ≠ 0) :
    ∀ᶠ w : ℂ × ℂ in 𝓝 (a,0), w.2 ≠ 0 → Good w.1 w.2 := by
  filter_upwards [continuousAt_fst.eventually_ne ha,
    (continuousAt_fst.sub continuousAt_const).eventually_ne hb,
    (continuousAt_snd.sub continuousAt_const).eventually_ne (show (0:ℂ)-1 ≠ 0 by simp),
    (continuousAt_snd.sub continuousAt_fst).eventually_ne (show (0:ℂ)-a ≠ 0 by simp [ha])]
    with w h i j l using fun hu => ⟨h,i,hu,j,l⟩

private lemma nearY (ha : a ≠ 0) (hb : a-1 ≠ 0) (n : ℕ) (hn : n ≠ 0) :
    ∀ᶠ w : ℂ × ℂ in 𝓝 (a,0), w.2 ≠ 0 → Good w.1 (w.2^n/(w.1-1)) := by
  have e : ContinuousAt (fun w : ℂ × ℂ => (w.1,w.2^n/(w.1-1))) (a,0) := by
    fun_prop (disch := exact hb)
  have t := e.tendsto
  simp only [zero_pow hn, zero_div] at t
  filter_upwards [t.eventually (near ha hb),
    (continuousAt_fst.sub continuousAt_const).eventually_ne hb] with w h i
  exact fun hu => h (div_ne_zero (pow_ne_zero n hu) i)

private lemma ord (h : Good x y) : EnergyRow.VI₀.regular x y := by
  obtain ⟨hx,hl,hy,h1,h2⟩ := h
  simp [EnergyRow.regular,EnergyRow.admissibleBase,EnergyRow.equation, EnergyRow.reference,
    ordinary,base,exceptional,hx,sub_ne_zero.mp hl,hy,sub_ne_zero.mp h1,sub_ne_zero.mp h2]

private lemma reg (hu : u ≠ 0) (h : Good x (u/(x-1))) : VI₀.regular x u :=
  ⟨hu,ord h,by rw [dy]; exact div_ne_zero one_ne_zero h.2.1⟩

private lemma regs (hu : u ≠ 0) (h : Good x (u^2/(x-1))) : VI₀Sq.regular x u :=
  ⟨hu,ord h,by rw [dys]; exact div_ne_zero (mul_ne_zero two_ne_zero hu) h.2.1⟩

variable (p : Parameters) (ha : a ≠ 0) (hb : a-1 ≠ 0)
include ha hb

private lemma linNear :
    ∀ᶠ w : ℂ × ℂ in 𝓝 (a,0), w.2 ≠ 0 → Good w.1 (w.2/(w.1-1)) := by
  simpa only [pow_one] using nearY ha hb 1 one_ne_zero

private lemma red (s : ℂ) (hs : s^2 = -2*p.β) : VI₀.reductionAt p s a := by
  refine ⟨fun (x,u) => 1/2+u*D x (u/(x-1)),
    fun (x,u) => u^2*J x (u/(x-1)),
    fun (x,u) => p.β*P x (u/(x-1))/x + u^2*K p x (u/(x-1)),
    fun (x,u) => s^2*Q x (u/(x-1))+J x (u/(x-1))*s+K p x (u/(x-1)),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold D
    fun_prop (disch := simp [ha,hb])
  · unfold J D
    fun_prop (disch := simp [ha,hb])
  · simp only [K,B,P,D]
    fun_prop (disch := simp [ha,hb])
  · simp only [Q,J,K,B,P,D]
    fun_prop (disch := simp [ha,hb])
  · simp [k]
  filter_upwards [linNear ha hb] with ⟨x,u⟩ h
  dsimp only
  intro hu
  have g := h hu
  change Good x (u/(x-1)) at g
  refine ⟨reg hu g, fun d => ?_, ?_⟩
  · rw [rlin p d g]; ring
  · have hl := g.2.1
    have hx := g.1
    have e := cancel u g (by field_simp)
    simp only [show VI₀.F p s = fun _ _ => s from rfl,k,deriv_const,rlin p s g]
    rw [hs]
    linear_combination (norm := (field_simp; ring)) (-2*p.β)*e

private lemma redSq (hp : p.β = 0) (s : ℂ) : VI₀Sq.reductionAt p s a := by
  refine ⟨fun (x,u) => 2*u^2*D x (u^2/(x-1)),
    fun (x,u) => u^3*J x (u^2/(x-1)),
    fun (x,u) => u^2*K p x (u^2/(x-1))/2,
    fun (x,u) => u*K p x (u^2/(x-1))/2,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold D
    fun_prop (disch := simp [ha,hb])
  · unfold J D
    fun_prop (disch := simp [ha,hb])
  · simp only [K,B,P,D]
    fun_prop (disch := simp [ha,hb])
  · simp only [K,B,P,D]
    fun_prop (disch := simp [ha,hb])
  · simp [k]
  filter_upwards [nearY ha hb 2 two_ne_zero] with ⟨x,u⟩ h
  dsimp only
  intro hu
  have g := h hu
  change Good x (u^2/(x-1)) at g
  refine ⟨regs hu g, fun d => rsq p hp d hu g, ?_⟩
  simp only [show VI₀Sq.F p s = fun _ _ => 0 from rfl,k,deriv_const,rsq p hp 0 hu g]
  ring

omit ha hb in
private lemma root (z : ℂ) : (z ^ ((2:ℂ)⁻¹))^2 = z := by
  rw [← Complex.cpow_mul_nat]
  simp

omit ha hb in
private lemma elin (d : ℂ) (h : Good x (u/(x-1))) :
    VI₀.scaledEnergy p x u d =
      M x (u/(x-1))*d^2 + p.β*x*(x-1) + u*W p x (u/(x-1)) := by
  have hl := h.2.1
  rw [← energyId p u d h (by field_simp)]
  unfold scaledEnergy Z
  rw [dy]
  simp only [energy,k,pow_one,show VI₀.Y = fun x u => u/(x-1) from rfl,dx hl]
  congr 2
  ring

private lemma en (hp : p.β ≠ 0) : VI₀.energyAt p a := by
  refine ⟨fun (x,u) => M x (u/(x-1)),fun _ => 0,
    fun (x,u) => p.β*x*(x-1)+u*W p x (u/(x-1)), ?_,analyticAt_const,?_,?_,?_,?_⟩
  · unfold M P
    fun_prop (disch := simp [ha])
  · unfold W P
    fun_prop (disch := simp [ha])
  · simp [M,P,ha,hb]
  · filter_upwards [linNear ha hb] with ⟨x,u⟩ h
    intro hu d
    rw [elin p d (h hu)]
    ring
  intro _
  constructor
  · let s := (-2*p.β) ^ ((2:ℂ)⁻¹)
    have hs : s^2 = -2*p.β := root _
    refine ⟨s,hs,show (-s)^2 = -2*p.β by rw [neg_sq,hs],?_⟩
    change s ≠ -s
    intro e
    have ez : s = 0 := by linear_combination e / 2
    exact (mul_ne_zero (neg_ne_zero.mpr two_ne_zero) hp) (by rw [← hs,ez]; simp)
  intro s hs
  change s^2 = -2*p.β at hs
  refine ⟨fun (x,u) => W p x (u/(x-1))+p.β*x*(u/(x-1)-1-x)/P x (u/(x-1)),?_,?_⟩
  · unfold W P
    fun_prop (disch := simp [ha])
  filter_upwards [linNear ha hb] with ⟨x,u⟩ h
  intro hu
  have g : Good x (u/(x-1)) := h hu
  dsimp only [F,k]
  rw [elin p s g,hs]
  obtain ⟨hx,hl,hy,h1,h2⟩ := g
  have ht : u = u/(x-1)*(x-1) := (div_mul_cancel₀ _ hl).symm
  generalize u/(x-1) = y at ht h1 h2 ⊢
  rw [ht]
  unfold M P
  field_simp
  ring

private lemma enSq (hp : p.β = 0) : VI₀Sq.energyAt p a := by
  refine ⟨fun (x,u) => 4*M x (u^2/(x-1)),fun _ => 0,
    fun (x,u) => W p x (u^2/(x-1)), ?_,analyticAt_const,?_,?_,?_,by simp [k]⟩
  · unfold M P
    fun_prop (disch := simp [ha])
  · unfold W P
    fun_prop (disch := simp [ha])
  · simp [M,P,ha,hb]
  filter_upwards [nearY ha hb 2 two_ne_zero] with ⟨x,u⟩ h
  intro hu d
  have g : Good x (u^2/(x-1)) := h hu
  have hl := g.2.1
  have e := energyId p (u^2) (2*u*d) g (by field_simp)
  rw [hp] at e
  dsimp only at hu ⊢
  unfold scaledEnergy Z
  rw [dys]
  simp only [energy,k,pow_zero,show VI₀Sq.Y = fun x u => u^2/(x-1) from rfl,dx hl,
    div_mul_eq_mul_div]
  linear_combination (norm := (field_simp; ring)) e / u^2

private def T (z : ℂ × ℂ) := (z.1-1)*z.2

omit ha hb in
private lemma goodNear (h : Good x y) : ∀ᶠ z : ℂ × ℂ in 𝓝 (x,y), Good z.1 z.2 := by
  obtain ⟨i,j,l,m,n⟩ := h
  filter_upwards [continuousAt_fst.eventually_ne i,
    (continuousAt_fst.sub continuousAt_const).eventually_ne j,
    continuousAt_snd.eventually_ne l,
    (continuousAt_snd.sub continuousAt_const).eventually_ne m,
    (continuousAt_snd.sub continuousAt_fst).eventually_ne n]
    with w b c d e f using ⟨b,c,d,e,f⟩

private lemma liftLin : VI₀.liftingAt a := by
  intro U hU
  have t : Tendsto T (𝓝 (a,0)) (𝓝 0) := by
    have c : ContinuousAt T (a,0) := by unfold T; fun_prop
    simpa [T] using c.tendsto
  filter_upwards [near ha hb, t.eventually hU] with ⟨x,y⟩ h m
  simp only [value,zero_add]
  intro hy _
  refine ⟨T,by unfold T; fun_prop,m,?_⟩
  filter_upwards [goodNear (h hy)] with ⟨b,c⟩ g
  have l : b-1 ≠ 0 := g.2.1
  have e : T (b,c)/(b-1) = c := mul_div_cancel_left₀ c l
  exact ⟨reg (mul_ne_zero l g.2.2.1) (by rw [e]; exact g),e⟩

private lemma liftSq : VI₀Sq.liftingAt a := by
  intro U hU
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp hU
  have t : Tendsto T (𝓝 (a,0)) (𝓝 0) := by
    have c : ContinuousAt T (a,0) := by unfold T; fun_prop
    simpa [T] using c.tendsto
  filter_upwards [near ha hb, t.eventually (Metric.ball_mem_nhds _ (pow_pos hε 2))]
    with ⟨x,y⟩ h m
  simp only [value,zero_add]
  intro hy _
  have g : Good x y := h hy
  let r := T (x,y)
  have hr : r ≠ 0 := mul_ne_zero g.2.1 g.2.2.1
  let f := fun z => r ^ ((2:ℂ)⁻¹) * (T z / r) ^ ((2:ℂ)⁻¹)
  have hf (z : ℂ × ℂ) : f z ^ 2 = T z := by
    unfold f
    rw [mul_pow,root,root,mul_div_cancel₀ _ hr]
  refine ⟨f,?_,he ?_,?_⟩
  · have an : AnalyticAt ℂ (fun z => T z/r) (x,y) := by
      unfold T
      fun_prop (disch := exact hr)
    exact analyticAt_const.mul (an.cpow analyticAt_const (by
      change r/r ∈ Complex.slitPlane
      rw [div_self hr]
      exact Complex.one_mem_slitPlane))
  · rw [dist_zero_right] at m
    rw [Metric.mem_ball,dist_zero_right]
    by_contra! hn
    apply m.not_ge
    rw [← hf, norm_pow]
    exact pow_le_pow_left₀ hε.le hn 2
  filter_upwards [goodNear g] with ⟨b,c⟩ j
  have l : b-1 ≠ 0 := j.2.1
  have e : f (b,c)^2/(b-1) = c := by rw [hf]; exact mul_div_cancel_left₀ c l
  have hn : f (b,c) ≠ 0 := by
    intro eq
    exact j.2.2.1 (by rw [← e,eq]; simp)
  exact ⟨regs hn (by rw [e]; exact j),e⟩

end VIChart

open VIChart in
theorem chartVI : VI₀.conditions ∧ VI₀Sq.conditions := by
  constructor
  · intro p hp a ha
    change a ≠ 0 ∧ a ≠ 1 at ha
    have hb := sub_ne_zero.mpr ha.2
    exact ⟨red p ha.1 hb, en p ha.1 hb hp, liftLin ha.1 hb⟩
  · intro p hp a ha
    change a ≠ 0 ∧ a ≠ 1 at ha
    have hb := sub_ne_zero.mpr ha.2
    exact ⟨fun s _ => redSq p ha.1 hb hp s, enSq p ha.1 hb hp, liftSq ha.1 hb⟩

end JointExpansions.AN14.Painleve.ChartRow
