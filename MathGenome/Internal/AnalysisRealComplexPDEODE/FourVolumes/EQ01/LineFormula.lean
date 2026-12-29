import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.LinearCombination
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.LineFormula
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
noncomputable section
open Set intervalIntegral MeasureTheory Filter
open scoped Topology
namespace FourVolumes.EQ01.LineFormula

theorem primitiveContinuous {X : Type} [TopologicalSpace X] {F : X → ℝ → ℝ}
    (h : Continuous (Function.uncurry F)) {b : X → ℝ} (hb : Continuous b) :
    Continuous fun x => ∫ s in (0 : ℝ)..b x, F x s :=
  (continuous_parametric_primitive_of_continuous (μ := volume) (a₀ := 0) h).comp
    (continuous_id.prodMk hb)

theorem slice {F : Field} (h : Continuous (Function.uncurry F)) (x : ℝ) :
    Continuous (F x) := h.comp (continuous_const.prodMk continuous_id)

theorem movingIntegral {F G : Field} (h : Continuous (Function.uncurry F))
    (k : Continuous (Function.uncurry G)) (d : ∀ r s, HasDerivAt (fun z => F z s) (G r s) r)
    {b : ℝ → ℝ} (hb : Continuous b) {r v : ℝ} (db : HasDerivAt b v r) :
    HasDerivAt (fun z => ∫ s in (0 : ℝ)..b z, F z s)
      (F r (b r)*v + ∫ s in (0 : ℝ)..b r, G r s) r := by
  let H : Field := fun z s => ∫ w in (0 : ℝ)..1, G ((z-r)*w+r) s
  have hH : Continuous (Function.uncurry H) := by
    apply primitiveContinuous (F := fun p : ℝ × ℝ => fun w => G ((p.1-r)*w+r) p.2)
      _ (continuous_const (y := (1 : ℝ)))
    exact k.comp (show Continuous (fun p : (ℝ × ℝ) × ℝ => ((p.1.1-r)*p.2+r,p.1.2)) by fun_prop)
  have e (z s : ℝ) : F z s - F r s = (z-r) * H z s := by
    have hg : Continuous (fun y => G y s) := k.comp (continuous_id.prodMk continuous_const)
    rw [← integral_eq_sub_of_hasDerivAt (f := fun y => F y s) (fun y _ => d y s)
      (hg.intervalIntegrable r z)]
    simpa [H, smul_eq_mul] using
      (smul_integral_comp_mul_add (a := 0) (b := 1) (fun y => G y s) (z-r) r).symm
  have hL := primitiveContinuous hH hb
  have he (z : ℝ) : (∫ s in (0 : ℝ)..b z, F z s) - (∫ s in (0 : ℝ)..b z, F r s) =
      (z-r) * ∫ s in (0 : ℝ)..b z, H z s := by
    rw [← integral_sub ((slice h z).intervalIntegrable _ _) ((slice h r).intervalIntegrable _ _),
      ← intervalIntegral.integral_const_mul]
    exact integral_congr fun s _ => e z s
  have hd := (((slice h r).integral_hasStrictDerivAt 0 (b r)).hasDerivAt.comp r db)
  rw [hasDerivAt_iff_tendsto_slope] at hd ⊢
  have h0 : H r = G r := by ext s; simp [H]
  have hl := hL.continuousAt (x := r) |>.tendsto.mono_left (nhdsWithin_le_nhds (s := {r}ᶜ))
  simp only [h0] at hl
  refine (hd.add hl).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hn : z-r ≠ 0 := sub_ne_zero.mpr hz
  simp only [slope_def_field, Function.comp_apply]
  field_simp
  linarith [he z]

def cone (c : ℝ) (f : Field) (x t s : ℝ) :=
  ∫ y in x-c*(t-s)..x+c*(t-s), f y s

theorem segContinuous {X : Type} [TopologicalSpace X] {f : Field}
    (hf : Continuous (Function.uncurry f)) {a b s : X → ℝ}
    (ha : Continuous a) (hb : Continuous b) (hs : Continuous s) :
    Continuous fun p => ∫ y in a p..b p, f y (s p) := by
  have h : Continuous (Function.uncurry (fun p y => f y (s p))) :=
    hf.comp (continuous_snd.prodMk (hs.comp continuous_fst))
  convert (primitiveContinuous h hb).sub (primitiveContinuous h ha) using 1
  ext p
  have k : Continuous (fun y => f y (s p)) := hf.comp (continuous_id.prodMk continuous_const)
  exact (eq_sub_of_add_eq' (integral_add_adjacent_intervals
    (k.intervalIntegrable 0 (a p)) (k.intervalIntegrable _ (b p))))

theorem segDeriv {f a b : ℝ → ℝ} {r v w : ℝ} (hf : Continuous f)
    (ha : HasDerivAt a v r) (hb : HasDerivAt b w r) :
    HasDerivAt (fun z => ∫ y in a z..b z, f y) (f (b r)*w-f (a r)*v) r := by
  refine (((hf.integral_hasStrictDerivAt 0 _).hasDerivAt.comp r hb).sub
    ((hf.integral_hasStrictDerivAt 0 _).hasDerivAt.comp r ha)).congr_of_eventuallyEq ?_
  exact Eventually.of_forall fun z => eq_sub_of_add_eq'
    (integral_add_adjacent_intervals (hf.intervalIntegrable 0 (a z)) (hf.intervalIntegrable _ (b z)))

theorem coneDeriv {c : ℝ} {f : Field} (hf : Continuous (Function.uncurry f))
    {x t : ℝ → ℝ} (hx : Continuous x) (ht : Continuous t) {u v : ℝ}
    (dx : ∀ z, HasDerivAt x u z) (dt : ∀ z, HasDerivAt t v z) (r : ℝ) :
    HasDerivAt (fun z => W c f (x z) (t z))
      ((∫ s in (0 : ℝ)..t r, f (x r+c*(t r-s)) s * (u+c*v) -
        f (x r-c*(t r-s)) s * (u-c*v))/(2*c)) r := by
  let F : Field := fun z s => cone c f (x z) (t z) s
  let G : Field := fun z s => f (x z+c*(t z-s)) s * (u+c*v) -
        f (x z-c*(t z-s)) s * (u-c*v)
  have h : Continuous (Function.uncurry F) := by
    unfold Function.uncurry F cone
    apply segContinuous hf <;> fun_prop
  have k : Continuous (Function.uncurry G) := by
    unfold Function.uncurry G
    apply Continuous.sub <;> apply Continuous.mul _ continuous_const
    · exact hf.comp (show Continuous (fun p : ℝ × ℝ => (x p.1+c*(t p.1-p.2),p.2)) by fun_prop)
    · exact hf.comp (show Continuous (fun p : ℝ × ℝ => (x p.1-c*(t p.1-p.2),p.2)) by fun_prop)
  have d (z s : ℝ) : HasDerivAt (fun y => F y s) (G z s) z := by
    have e := ((dt z).sub_const s).const_mul c
    exact segDeriv (f := fun y => f y s) (hf.comp (continuous_id.prodMk continuous_const))
      ((dx z).sub e) ((dx z).add e)
  have a := (movingIntegral h k d ht (dt r)).div_const (2*c)
  rw [show F r (t r) = 0 by simp [F, cone], zero_mul, zero_add] at a
  exact a

theorem extendSource {T : ℝ} {f : Field} (hf : StripContinuous T f) (hT : 0 ≤ T) :
    ∃ g : Field, Continuous (Function.uncurry g) ∧ ∀ s ∈ Icc 0 T, ∀ y, f y s = g y s := by
  refine ⟨fun y s => f y (max 0 (min s T)), ?_, ?_⟩
  · exact ContinuousOn.comp_continuous hf
      (show Continuous (fun p : ℝ × ℝ => (p.1,max 0 (min p.2 T))) by fun_prop)
      (fun p => ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩)
  · intro s hs y
    simp only [min_eq_left hs.2, max_eq_right hs.1]

theorem stripSub {t T : ℝ} (ht : t ∈ Icc 0 T) : uIcc 0 t ⊆ Icc 0 T := by
  rw [uIcc_of_le ht.1]
  exact Icc_subset_Icc_right ht.2

theorem Wcongr {T : ℝ} {f g : Field} (e : ∀ s ∈ Icc 0 T, ∀ y, f y s = g y s)
    (c x t : ℝ) (ht : t ∈ Icc 0 T) : W c f x t = W c g x t := by
  unfold W
  congr 1
  exact intervalIntegral.integral_congr fun s hs =>
    intervalIntegral.integral_congr fun y _ => e s (stripSub ht hs) y

theorem derivatives : Spec.derivatives := by
  intro c T f hc hf x t ht
  obtain ⟨g,hg,e⟩ := extendSource hf (ht.1.trans ht.2)
  constructor
  · have h := coneDeriv (c := c) hg continuous_id (continuous_const (y := t))
      (fun z => hasDerivAt_id' z) (fun z => hasDerivAt_const z t) x
    simp only [id, mul_zero, add_zero, sub_zero, mul_one] at h
    rw [show (fun z => W c f z t) = (fun z => W c g z t) from funext fun z => Wcongr e c z t ht]
    convert h using 2
    apply intervalIntegral.integral_congr
    intro s hs
    simp only [e s (stripSub ht hs)]
  · have h := coneDeriv (c := c) hg (continuous_const (y := x)) continuous_id
      (fun z => hasDerivAt_const z x) (fun z => hasDerivAt_id' z) t
    simp only [id, mul_one, zero_add, zero_sub] at h
    refine HasDerivWithinAt.congr ?_ (Wcongr e c x) (Wcongr e c x t ht)
    convert h.hasDerivWithinAt using 1
    have he : (∫ s in (0 : ℝ)..t, g (x+c*(t-s)) s*c - g (x-c*(t-s)) s*(-c)) =
        c * ∫ s in (0 : ℝ)..t, f (x+c*(t-s)) s + f (x-c*(t-s)) s := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro s hs
      simp only [e s (stripSub ht hs)]
      ring
    rw [he]
    field_simp

private theorem segBound {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    {D : ℝ} (h : ∀ y, |f y - g y| ≤ D) {a b : ℝ} (hab : a ≤ b) :
    |(∫ y in a..b, f y) - ∫ y in a..b, g y| ≤ D * (b-a) := by
  rw [← intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _),
    ← Real.norm_eq_abs]
  simpa only [abs_of_nonneg (sub_nonneg.mpr hab)] using
    (intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := D)
      (f := fun y => f y - g y) (fun y _ => by rw [Real.norm_eq_abs]; exact h y))

theorem estimate : Spec.estimate := by
  intro c T A B D φ ψ φ' ψ' f g hc hψ hψ' hf hg hA hB hD x t ht
  have ht0 := ht.1
  have hT := ht0.trans ht.2
  have hB0 := (abs_nonneg _).trans (hB 0)
  have hD0 := (abs_nonneg _).trans (hD 0 0 ⟨le_rfl,hT⟩)
  have h2 : 0 < 2*c := by positivity
  have p : |(φ (x+c*t) + φ (x-c*t))/2 - (φ' (x+c*t) + φ' (x-c*t))/2| ≤ A := by
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp (hA (x+c*t))).1, (abs_le.mp (hA (x+c*t))).2,
      (abs_le.mp (hA (x-c*t))).1, (abs_le.mp (hA (x-c*t))).2]
  have q : |(∫ y in x-c*t..x+c*t, ψ y)/(2*c) - (∫ y in x-c*t..x+c*t, ψ' y)/(2*c)| ≤ T*B := by
    rw [← sub_div, abs_div, abs_of_pos h2, div_le_iff₀ h2]
    refine (segBound hψ hψ' hB (by linarith [mul_nonneg hc.le ht0])).trans ?_
    calc
      _ = t*B*(2*c) := by ring
      _ ≤ _ := by gcongr; exact ht.2
  have w : |W c f x t - W c g x t| ≤ T^2/2*D := by
    obtain ⟨F,hF,e⟩ := extendSource hf hT
    obtain ⟨G,hG,i⟩ := extendSource hg hT
    rw [Wcongr e c x t ht, Wcongr i c x t ht]
    have k {H : Field} (h : Continuous (Function.uncurry H)) : Continuous (cone c H x t) := by
      unfold cone
      apply segContinuous h <;> fun_prop
    change |(∫ s in (0 : ℝ)..t, cone c F x t s)/(2*c) -
      (∫ s in (0 : ℝ)..t, cone c G x t s)/(2*c)| ≤ _
    rw [← sub_div, abs_div, abs_of_pos h2, div_le_iff₀ h2,
      ← intervalIntegral.integral_sub ((k hF).intervalIntegrable _ _) ((k hG).intervalIntegrable _ _),
      ← Real.norm_eq_abs]
    have hlin : Continuous (fun s : ℝ => (D*(2*c))*(t-s)) := by fun_prop
    refine (intervalIntegral.norm_integral_le_of_norm_le ht0 ?_ (hlin.intervalIntegrable 0 t)).trans ?_
    · filter_upwards with s hs
      have hs' : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
      rw [Real.norm_eq_abs]
      have d (y : ℝ) : |F y s - G y s| ≤ D := by rw [← e s hs', ← i s hs']; exact hD y s hs'
      unfold cone
      refine (segBound (f := fun y => F y s) (g := fun y => G y s)
        (hF.comp (continuous_id.prodMk continuous_const)) (hG.comp (continuous_id.prodMk continuous_const))
        d (by linarith [mul_nonneg hc.le (sub_nonneg.mpr hs.2)])).trans (le_of_eq ?_)
      ring
    · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
        (intervalIntegrable_const) (continuous_id'.intervalIntegrable _ _),
        intervalIntegral.integral_const, integral_id, smul_eq_mul]
      calc
        _ = t^2/2*D*(2*c) := by ring
        _ ≤ _ := by gcongr; exact ht.2
  unfold formula
  rw [add_sub_add_comm, add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add p q)) w)

theorem alongLine {T : ℝ} {U X Y : Field} (h : Jet T U X Y)
    (x t a s : ℝ) (hs : s ∈ Ioo 0 T) :
    HasDerivAt (fun z => U (x+a*(t-z)) z)
      (Y (x+a*(t-s)) s + (-a)*X (x+a*(t-s)) s) s := by
  refine (h (x+a*(t-s)) s hs (-a)).congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
  dsimp
  congr 1
  ring

theorem pathCont {T : ℝ} {f : Field} (hf : StripContinuous T f)
    {t : ℝ} (ht : t ∈ Icc 0 T) {a : ℝ → ℝ} (ha : Continuous a) :
    ContinuousOn (fun s => f (a s) s) (Icc 0 t) :=
  ContinuousOn.comp hf (ha.prodMk continuous_id).continuousOn
    (fun _ hs => ⟨hs.1,hs.2.trans ht.2⟩)

theorem characteristic {c T : ℝ} {φ ψ : ℝ → ℝ} {f u ux ut : Field}
    (hf : StripContinuous T f) (h : Solution c T φ ψ f u ux ut)
    (x t a : ℝ) (ht : t ∈ Icc 0 T) (ha : a^2 = c^2) :
    ut x t + a*ux x t = ψ (x+a*t) + a*deriv φ (x+a*t) +
      ∫ s in (0 : ℝ)..t, f (x+a*(t-s)) s := by
  obtain ⟨xx,xt,tt,hx,hy,pde⟩ := h.second
  have k : Continuous (fun s => x+a*(t-s)) := by fun_prop
  have d (s : ℝ) (hs : s ∈ Ioo 0 t) :
      HasDerivAt (fun z => ut (x+a*(t-z)) z + a*ux (x+a*(t-z)) z)
        (f (x+a*(t-s)) s) s := by
    have hs' : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans_le ht.2⟩
    convert (alongLine hy x t a s hs').add ((alongLine hx x t a s hs').const_mul a) using 1
    rw [← pde _ _ hs', ← ha]
    ring
  have hi := pathCont hf ht k
  have eq := integral_eq_sub_of_hasDerivAt_of_le ht.1
    ((pathCont h.contT ht k).add (continuousOn_const.mul (pathCont h.contX ht k))) d
    (hi.intervalIntegrable_of_Icc ht.1)
  simp only [Pi.add_apply, Pi.mul_apply, sub_self, mul_zero, add_zero, sub_zero, h.initT, h.initX] at eq
  linarith

theorem formulaVelocity {c T : ℝ} {φ ψ : ℝ → ℝ} {f u ux ut : Field}
    (hc : 0 < c) (hφ : ContDiff ℝ 2 φ) (hψ : Continuous ψ)
    (hf : StripContinuous T f) (h : Solution c T φ ψ f u ux ut)
    (x t : ℝ) (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (formula c φ ψ f x) (ut x t) (Icc 0 T) t := by
  have p : HasDerivAt (fun z => x+c*z) c t := by
    simpa using ((hasDerivAt_id' t).const_mul c).const_add x
  have m : HasDerivAt (fun z => x-c*z) (-c) t := by
    simpa using ((hasDerivAt_id' t).const_mul c).const_sub x
  have dp := hφ.differentiable (by decide)
  have e := (((((dp _).hasDerivAt.comp t p).add ((dp _).hasDerivAt.comp t m)).div_const 2).add
    ((segDeriv hψ m p).div_const (2*c))).hasDerivWithinAt (s := Icc 0 T)
  have w := (derivatives hc hf x t ht).2
  convert e.add w using 1
  · rfl
  have hp := characteristic hf h x t c ht rfl
  have hm := characteristic hf h x t (-c) ht (neg_sq c)
  simp only [neg_mul, ← sub_eq_add_neg] at hm
  rw [intervalIntegral.integral_add
    ((pathCont hf ht (a := fun s => x+c*(t-s)) (by fun_prop)).intervalIntegrable_of_Icc ht.1)
    ((pathCont hf ht (a := fun s => x-c*(t-s)) (by fun_prop)).intervalIntegrable_of_Icc ht.1)]
  field_simp
  linear_combination hp + hm

theorem representation : Spec.representation := by
  intro c T φ ψ f u ux ut hc hφ hψ hf h x t ht
  have k := formulaVelocity hc hφ hψ hf h x
  have cf : ContinuousOn (formula c φ ψ f x) (Icc 0 t) :=
    (show ContinuousOn (formula c φ ψ f x) (Icc 0 T) from
      fun s hs => (k s hs).continuousWithinAt).mono (Icc_subset_Icc_right ht.2)
  have cu : ContinuousOn (u x) (Icc 0 t) := pathCont h.cont ht (continuous_const (y := x))
  have d (s : ℝ) (hs : s ∈ Ioo 0 t) :
      HasDerivAt (fun z => u x z - formula c φ ψ f x z) 0 s := by
    have hs' : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans_le ht.2⟩
    have du : HasDerivAt (u x) (ut x s) s := by simpa using h.first x s hs' 0
    simpa using! du.sub ((k s (Ioo_subset_Icc_self hs')).hasDerivAt (Icc_mem_nhds hs'.1 hs'.2))
  have eq := integral_eq_sub_of_hasDerivAt_of_le ht.1 (cu.sub cf) d intervalIntegrable_const
  have init : formula c φ ψ f x 0 = φ x := by simp [formula, W]
  simp only [intervalIntegral.integral_zero, Pi.sub_apply, init, h.init] at eq
  linarith

private theorem lineRule {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : ℝ × ℝ → E} {L : ℝ × ℝ →L[ℝ] E} {x t : ℝ}
    (h : HasFDerivAt U L (x,t)) (v : ℝ) :
    HasDerivAt (fun s => U (x+v*(s-t),s)) (L (0,1) + v • L (1,0)) t := by
  have d : HasDerivAt (fun s => (x+v*(s-t),s)) (v,1) t := by
    simpa using ((((hasDerivAt_id' t).sub_const t).const_mul v).const_add x).prodMk (hasDerivAt_id' t)
  rw [← map_smul, ← map_add, show (0,1) + v • ((1,0) : ℝ × ℝ) = (v,1) by ext <;> simp]
  exact HasFDerivAt.comp_hasDerivAt t (by simpa using h) d

/-- Classical derivatives on the strip suffice for the characteristic formulation.
No extension of the solution across a time boundary is used. -/
theorem solutionOfDerivatives {c T : ℝ} {φ ψ : ℝ → ℝ} {f u : Field}
    (D : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ)
    (H : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ)
    (hT : 0 ≤ T)
    (d : ∀ p : ℝ × ℝ, p.2 ∈ Icc 0 T →
      HasFDerivWithinAt (Function.uncurry u) (D p) {q | q.2 ∈ Icc 0 T} p)
    (k : ContinuousOn D {q | q.2 ∈ Icc 0 T})
    (dd : ∀ p : ℝ × ℝ, p.2 ∈ Ioo 0 T → HasFDerivAt D (H p) p)
    (pde : ∀ x t, t ∈ Ioo 0 T →
      H (x,t) (0,1) (0,1) - c^2 * H (x,t) (1,0) (1,0) = f x t)
    (init : ∀ x, u x 0 = φ x) (vel : ∀ x, D (x,0) (0,1) = ψ x) :
    Solution c T φ ψ f u (fun x t => D (x,t) (1,0)) (fun x t => D (x,t) (0,1)) := by
  have interior (p : ℝ × ℝ) (hp : p.2 ∈ Ioo 0 T) :
      HasFDerivAt (Function.uncurry u) (D p) p :=
    (d p (Ioo_subset_Icc_self hp)).hasFDerivAt
      (continuousAt_snd (Icc_mem_nhds hp.1 hp.2))
  refine ⟨fun p hp => (d p hp).continuousWithinAt, k.clm_apply continuousOn_const,
    k.clm_apply continuousOn_const, fun x t ht v => lineRule (interior (x,t) ht) v,
    ⟨fun x t => H (x,t) (1,0) (1,0), fun x t => H (x,t) (0,1) (1,0),
     fun x t => H (x,t) (0,1) (0,1), ?_, ?_, pde⟩, init, ?_, vel⟩
  · intro x t ht v
    simpa using! (lineRule (dd (x,t) ht) v).clm_apply (hasDerivAt_const t ((1,0) : ℝ × ℝ))
  · intro x t ht v
    have ev : ∀ᶠ p in 𝓝 (x,t), HasFDerivAt (Function.uncurry u) (D p) p :=
      (continuousAt_snd.eventually (Ioo_mem_nhds ht.1 ht.2)).mono interior
    have sym := second_derivative_symmetric_of_eventually_of_real ev (dd (x,t) ht) (1,0) (0,1)
    simpa [sym] using! (lineRule (dd (x,t) ht) v).clm_apply (hasDerivAt_const t ((0,1) : ℝ × ℝ))
  · intro x
    have a := (d (x,0) ⟨le_rfl,hT⟩).comp_hasDerivAt x
      ((hasDerivAt_id' x).prodMk (hasDerivAt_const x (0 : ℝ)))
      (Eventually.of_forall fun _ => (show (0 : ℝ) ∈ Icc 0 T from ⟨le_rfl,hT⟩))
    simpa [Function.comp_def, Function.uncurry, init] using a.deriv.symm

end FourVolumes.EQ01.LineFormula
