import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.C03_07
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.LineFormula
import Mathlib.Analysis.Calculus.Deriv.Abs

noncomputable section
open Set intervalIntegral Filter
open scoped Topology
namespace FourVolumes.EQ01.C03_07
open LineFormula

variable {c T : ℝ} {φ ψ : ℝ → ℝ} {f g u v : LineFormula.Field}

theorem weaker (hT : 0 ≤ T) (h : Classical c T φ ψ f u) :
    ∃ X Y, Solution c T φ ψ f u X Y ∧ ∀ x t, t ∈ Icc 0 T →
      DifferentiableAt ℝ (fun y => X y t) x ∧ DifferentiableAt ℝ (fun y => Y y t) x := by
  obtain ⟨X,Y,A,B,D,m,n,k,_,_,_,p,i,j⟩ := h
  refine ⟨X,Y,⟨m.cont,n.cont,k.cont,m.lines,⟨A,B,D,n.lines,k.lines,
    fun x t ht => p x t (Ioo_subset_Icc_self ht)⟩,i,?_,j⟩,
    fun x t ht => ⟨(n.space x t ht).differentiableAt,(k.space x t ht).differentiableAt⟩⟩
  intro x
  simpa only [i] using (m.space x 0 ⟨le_rfl,hT⟩).deriv.symm

theorem unique (hc : 0 < c) (hT : 0 ≤ T) (hp : ContDiff ℝ 2 φ) (hq : Continuous ψ)
    (hf : StripContinuous T f) (h : Classical c T φ ψ f u) :
    ∀ x t, t ∈ Icc 0 T → u x t = formula c φ ψ f x t := by
  obtain ⟨_,_,s,_⟩ := weaker hT h
  exact representation hc hp hq hf s

theorem continuousEstimate : Spec.continuousEstimate := estimate

theorem stability : Spec.stability := by
  intro c T A B D φ ψ φ' ψ' f g u v hc hT hp hq hf hp' hq' hg hu hv a b d x t ht
  rw [unique hc hT hp hq hf hu x t ht, unique hc hT hp' hq' hg hv x t ht]
  exact estimate hc hq hq' hf hg a b d x t ht

theorem failure : Spec.failure := by
  intro c T hc hT
  have hf : StripContinuous T (corner c) := by
    apply Continuous.continuousOn
    unfold Function.uncurry corner
    fun_prop
  refine ⟨hf,fun y s => ?_,?_⟩
  · unfold corner
    rw [abs_of_nonneg (le_min zero_le_one (abs_nonneg _))]
    exact min_le_left _ _
  rintro ⟨u,hu⟩
  obtain ⟨X,Y,h,k⟩ := weaker hT.le hu
  have ht : T ∈ Icc 0 T := ⟨hT.le,le_rfl⟩
  have eq (r : ℝ) : Y (r+c*T) T + -c * X (r+c*T) T = T * min 1 |r| := by
    rw [characteristic hf h _ _ (-c) ht (by ring)]
    simp only [Pi.zero_apply, deriv_zero, mul_zero, add_zero, zero_add]
    have e (s : ℝ) : corner c (r+c*T + -c*(T-s)) s = min 1 |r| := by
      unfold corner
      rw [show r+c*T + -c*(T-s) - c*s = r by ring]
    simp only [e, integral_const, sub_zero, smul_eq_mul]
  obtain ⟨a,b⟩ := k (0+c*T) T ht
  have d := ((b.add (a.const_mul (-c))).comp (0 : ℝ)
    (((hasDerivAt_id' (0 : ℝ)).add_const (c*T)).differentiableAt)).div_const T
  apply not_differentiableAt_abs_zero
  refine d.congr_of_eventuallyEq ?_
  filter_upwards [continuous_abs.continuousAt (x := (0 : ℝ)) (gt_mem_nhds (show |(0 : ℝ)| < 1 by norm_num))] with r hr
  change |r| = (Y (r+c*T) T + -c * X (r+c*T) T) / T
  rw [eq, min_eq_right (le_of_lt hr)]
  field_simp

def Paths (u X Y : LineFormula.Field) : Prop :=
  ∀ (x t : ℝ → ℝ) (a b : ℝ), Continuous x → Continuous t →
    (∀ z, HasDerivAt x a z) → (∀ z, HasDerivAt t b z) → ∀ r,
    HasDerivAt (fun z => u (x z) (t z)) (a * X (x r) (t r) + b * Y (x r) (t r)) r

theorem firstOfPaths {X Y : LineFormula.Field} (hu : Continuous (Function.uncurry u))
    (h : Paths u X Y) (e : ∀ x t, t ∈ Icc 0 T → v x t = u x t) : First T v X Y := by
  refine ⟨hu.continuousOn.congr (fun p hp => e p.1 p.2 hp),?_,?_,?_⟩
  · intro x t ht a
    have d (z : ℝ) : HasDerivAt (fun s => x+a*(s-t)) a z := by
      simpa using (((hasDerivAt_id' z).sub_const t).const_mul a).const_add x
    have k := h _ id a 1 (by fun_prop) continuous_id d (fun z => hasDerivAt_id' z) t
    simp only [id,sub_self,mul_zero,add_zero,one_mul] at k
    rw [add_comm]
    refine k.congr_of_eventuallyEq ?_
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs using e _ _ hs
  · intro x t ht
    rw [show (fun y => v y t) = (fun y => u y t) from funext fun y => e y t ht]
    simpa using h id (fun _ => t) 1 0 continuous_id continuous_const
      (fun z => hasDerivAt_id' z) (fun z => hasDerivAt_const z t) x
  · intro x t ht
    have k := h (fun _ => x) id 0 1 continuous_const continuous_id
      (fun z => hasDerivAt_const z x) (fun z => hasDerivAt_id' z) t
    simp only [id,zero_mul,zero_add,one_mul] at k
    exact k.hasDerivWithinAt.congr (e x) (e x t ht)

def ray (c : ℝ) (f : LineFormula.Field) (x t : ℝ) :=
  ∫ s in (0 : ℝ)..t, f (x+c*(t-s)) s

def P (c : ℝ) (φ ψ : ℝ → ℝ) (f : LineFormula.Field) (x t : ℝ) :=
  ψ (x+c*t) + c*φ (x+c*t) + ray c f x t

theorem contP (c : ℝ) (hp : Continuous φ) (hq : Continuous ψ)
    (hf : Continuous (Function.uncurry f)) :
    Continuous (Function.uncurry (P c φ ψ f)) := by
  unfold Function.uncurry P ray
  apply Continuous.add (by fun_prop)
  apply primitiveContinuous (F := fun p : ℝ × ℝ => fun s => f (p.1+c*(p.2-s)) s) _ continuous_snd
  exact hf.comp (show Continuous (fun p : (ℝ × ℝ) × ℝ => (p.1.1+c*(p.1.2-p.2),p.2)) by fun_prop)

theorem rayDeriv (c : ℝ) (hf : Continuous (Function.uncurry f))
    (hg : Continuous (Function.uncurry g)) (d : ∀ x t, HasDerivAt (fun y => f y t) (g x t) x)
    {x t : ℝ → ℝ} {a b : ℝ} (hx : Continuous x) (ht : Continuous t)
    (dx : ∀ z, HasDerivAt x a z) (dt : ∀ z, HasDerivAt t b z) (r : ℝ) :
    HasDerivAt (fun z => ray c f (x z) (t z))
      (f (x r) (t r)*b + ray c g (x r) (t r)*(a+c*b)) r := by
  have m : Continuous (fun p : ℝ × ℝ => (x p.1+c*(t p.1-p.2),p.2)) := by fun_prop
  have k := movingIntegral (F := fun z s => f (x z+c*(t z-s)) s)
    (G := fun z s => g (x z+c*(t z-s)) s * (a+c*b))
    (hf.comp m) ((hg.comp m).mul continuous_const)
    (fun z s => (d _ s).comp z ((dx z).add (((dt z).sub_const s).const_mul c))) ht (dt r)
  simpa only [sub_self,mul_zero,add_zero,intervalIntegral.integral_mul_const,ray] using k

theorem pDeriv (c : ℝ) (hf : Continuous (Function.uncurry f))
    (hg : Continuous (Function.uncurry g)) (d : ∀ x t, HasDerivAt (fun y => f y t) (g x t) x)
    (hp : Differentiable ℝ φ) (hq : Differentiable ℝ ψ)
    {x t : ℝ → ℝ} {a b : ℝ} (hx : Continuous x) (ht : Continuous t)
    (dx : ∀ z, HasDerivAt x a z) (dt : ∀ z, HasDerivAt t b z) (r : ℝ) :
    HasDerivAt (fun z => P c φ ψ f (x z) (t z))
      (f (x r) (t r)*b + P c (deriv φ) (deriv ψ) g (x r) (t r)*(a+c*b)) r := by
  have m := (dx r).add ((dt r).const_mul c)
  convert (((hq _).hasDerivAt.comp r m).add
    (((hp _).hasDerivAt.comp r m).const_mul c)).add (rayDeriv c hf hg d hx ht dx dt r) using 1 <;> try rfl
  simp only [P,Pi.add_apply]
  ring

theorem formulaPaths (hc : 0 < c) (hp : Differentiable ℝ φ) (hq : Continuous ψ)
    (hf : Continuous (Function.uncurry f)) :
    Paths (formula c φ ψ f)
      (fun x t => (P c (deriv φ) ψ f x t - P (-c) (deriv φ) ψ f x t)/(2*c))
      (fun x t => (P c (deriv φ) ψ f x t + P (-c) (deriv φ) ψ f x t)/2) := by
  intro x t a b hx ht dx dt r
  have l := (dx r).sub ((dt r).const_mul c)
  have m := (dx r).add ((dt r).const_mul c)
  have k := coneDeriv (c := c) hf hx ht dx dt r
  have cp : Continuous (fun s => f (x r+c*(t r-s)) s) :=
    hf.comp (show Continuous (fun s => (x r+c*(t r-s),s)) by fun_prop)
  have cm : Continuous (fun s => f (x r-c*(t r-s)) s) :=
    hf.comp (show Continuous (fun s => (x r-c*(t r-s),s)) by fun_prop)
  rw [intervalIntegral.integral_sub
     (f := fun s => f (x r+c*(t r-s)) s * (a+c*b))
     (g := fun s => f (x r-c*(t r-s)) s * (a-c*b)) ((cp.mul continuous_const).intervalIntegrable _ _)
     ((cm.mul continuous_const).intervalIntegrable _ _),
     intervalIntegral.integral_mul_const,intervalIntegral.integral_mul_const] at k
  convert ((((hp _).hasDerivAt.comp r m).add ((hp _).hasDerivAt.comp r l)).div_const 2 |>.add
    ((segDeriv hq l m).div_const (2*c))).add k using 1 <;> try rfl
  simp only [P,ray,Pi.add_apply,Pi.sub_apply,neg_mul,← sub_eq_add_neg]
  field_simp
  ring

theorem formulaCont (c : ℝ) (hp : Continuous φ) (hq : Continuous ψ)
    (hf : Continuous (Function.uncurry f)) :
    Continuous (Function.uncurry (formula c φ ψ f)) := by
  unfold Function.uncurry formula W
  apply Continuous.add
  · apply Continuous.add (by fun_prop)
    apply Continuous.div_const
    apply segContinuous (f := fun y _ => ψ y) (hq.comp continuous_fst)
      (s := fun _ => 0) <;> fun_prop
  · apply Continuous.div_const
    apply primitiveContinuous (F := fun p : ℝ × ℝ => cone c f p.1 p.2) _ continuous_snd
    unfold Function.uncurry cone
    apply segContinuous hf <;> fun_prop

theorem wellPosed : Spec.wellPosed := by
  intro c T φ ψ f fx hc hT hp hq hf hg d
  refine ⟨?_,fun _ => unique hc hT hp hq.continuous hf⟩
  let τ (s : ℝ) := max 0 (min s T)
  have mem (s : ℝ) : τ s ∈ Icc 0 T := ⟨le_max_left _ _,max_le hT (min_le_right _ _)⟩
  have fixτ (s : ℝ) (hs : s ∈ Icc 0 T) : τ s = s := by
    simp only [τ,min_eq_left hs.2,max_eq_right hs.1]
  let F : LineFormula.Field := fun y s => f y (τ s)
  let G : LineFormula.Field := fun y s => fx y (τ s)
  have m : Continuous (fun p : ℝ × ℝ => (p.1,τ p.2)) := by unfold τ; fun_prop
  have hF : Continuous (Function.uncurry F) := hf.comp_continuous m (fun p => mem p.2)
  have hG : Continuous (Function.uncurry G) := hg.comp_continuous m (fun p => mem p.2)
  have dF (x t : ℝ) : HasDerivAt (fun y => F y t) (G x t) x := d x _ (mem t)
  have e (s : ℝ) (hs : s ∈ Icc 0 T) (y : ℝ) : f y s = F y s := by simp [F,fixτ s hs]
  have dp : ContDiff ℝ 1 (deriv φ) := hp.deriv'
  have ddp : ContDiff ℝ 0 (deriv (deriv φ)) := dp.deriv'
  have dq : ContDiff ℝ 0 (deriv ψ) := hq.deriv'
  let R (a : ℝ) := P a (deriv φ) ψ F
  let Q (a : ℝ) := P a (deriv (deriv φ)) (deriv ψ) G
  have hR (a : ℝ) : Continuous (Function.uncurry (R a)) :=
    contP a dp.continuous hq.continuous hF
  have hQ (a : ℝ) : Continuous (Function.uncurry (Q a)) :=
    contP a ddp.continuous dq.continuous hG
  let X : LineFormula.Field := fun x t => (R c x t - R (-c) x t)/(2*c)
  let Y : LineFormula.Field := fun x t => (R c x t + R (-c) x t)/2
  let A : LineFormula.Field := fun x t => (Q c x t - Q (-c) x t)/(2*c)
  let B : LineFormula.Field := fun x t => (Q c x t + Q (-c) x t)/2
  let D : LineFormula.Field := fun x t => F x t + c^2*A x t
  have hA : Continuous (Function.uncurry A) := ((hQ c).sub (hQ (-c))).div_const _
  have hB : Continuous (Function.uncurry B) := ((hQ c).add (hQ (-c))).div_const _
  have hD : Continuous (Function.uncurry D) := hF.add (continuous_const.mul hA)
  refine ⟨X,Y,A,B,D,?_,?_,?_,hA.continuousOn,hB.continuousOn,hD.continuousOn,?_,?_,?_⟩
  · refine firstOfPaths (formulaCont c hp.continuous hq.continuous hF)
      (formulaPaths hc (hp.differentiable (by decide)) hq.continuous hF) ?_
    intro x t ht
    unfold formula
    rw [Wcongr e c x t ht]
  · refine firstOfPaths (u := X) (((hR c).sub (hR (-c))).div_const _) ?_ (fun _ _ _ => rfl)
    intro x t a b hx ht dx dt r
    have k (w : ℝ) := pDeriv w hF hG dF (dp.differentiable one_ne_zero)
      (hq.differentiable one_ne_zero) hx ht dx dt r
    convert ((k c).sub (k (-c))).div_const (2*c) using 1 <;> try rfl
    dsimp only [A,B,Q]
    field_simp
    ring
  · refine firstOfPaths (u := Y) (((hR c).add (hR (-c))).div_const _) ?_ (fun _ _ _ => rfl)
    intro x t a b hx ht dx dt r
    have k (w : ℝ) := pDeriv w hF hG dF (dp.differentiable one_ne_zero)
      (hq.differentiable one_ne_zero) hx ht dx dt r
    convert ((k c).add (k (-c))).div_const 2 using 1 <;> try rfl
    dsimp only [D,A,B,Q]
    field_simp
    ring
  · intro x t ht
    exact (add_sub_cancel_right _ _).trans (e t ht x).symm
  · intro x
    simp [formula,W]
    <;> ring
  · intro x
    simp [Y,R,P,ray]
    <;> ring

end FourVolumes.EQ01.C03_07
