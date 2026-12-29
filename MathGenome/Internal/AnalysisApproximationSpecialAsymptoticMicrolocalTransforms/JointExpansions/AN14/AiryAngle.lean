import Mathlib.Analysis.Real.Pi.Bounds
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.AiryAngle
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.AiryLocation
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.C05_AIRY_ASYMPTOTICS
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

noncomputable section
open Filter Set Real
open scoped Topology
namespace JointExpansions.AN14
open JointExpansions.AN15.Airy
namespace Angle

/-- With x = s^(1/4), t = 2x^6/3. The pair (P,Q) = 4x^5 (W′,W) extends across zero. -/
def X (t : ℝ) := (3*t/2) ^ (1/6 : ℝ)
def A (t : ℝ) := AiReal (-(X t)^4)
def B (t : ℝ) := deriv AiReal (-(X t)^4)
def P (t : ℝ) := A t - 4 * X t ^ 4 * B t
def Q (t : ℝ) := 4 * X t ^ 6 * A t
def W (t : ℝ) := X t * A t

lemma init : 0 < AiReal 0 ∧ deriv AiReal 0 < 0 :=
  ⟨airyLocation.2.2.2.2.1, airyLocation.2.2.2.2.2.1⟩

lemma dAi (s : ℝ) : HasDerivAt AiReal (deriv AiReal s) s := by
  simpa using (Ai_real_derivs 0 s).2

lemma dB (s : ℝ) : HasDerivAt (deriv AiReal) (s * AiReal s) s := by
  have h : iteratedDeriv 2 AiReal s = s * AiReal s := by
    apply Complex.ofReal_injective
    rw [(Ai_real_derivs 2 s).1, Complex.ofReal_mul]
    have e : (AiReal s : ℂ) = Ai s := by simpa using (Ai_real_derivs 0 s).1
    rw [e, iteratedDeriv_succ, iteratedDeriv_one, canonicalAi.2]
  simpa [h] using (Ai_real_derivs 1 s).2

@[fun_prop] lemma cx : Continuous X := by
  unfold X
  exact Continuous.rpow_const (by fun_prop) (fun _ => Or.inr (by norm_num))
@[fun_prop] lemma ca : Continuous A :=
  (continuous_iff_continuousAt.mpr (fun s => (dAi s).continuousAt)).comp (cx.pow 4).neg
@[fun_prop] lemma cb : Continuous B :=
  (continuous_iff_continuousAt.mpr (fun s => (dB s).continuousAt)).comp (cx.pow 4).neg

lemma xp {t : ℝ} (ht : 0 < t) : 0 < X t := by unfold X; positivity
lemma six {t : ℝ} (ht : 0 < t) : X t ^ 6 = 3*t/2 := by
  unfold X
  rw [← Real.rpow_mul_natCast (by positivity)]
  norm_num

lemma pair (t : ℝ) : P t ≠ 0 ∨ Q t ≠ 0 := by
  by_cases hx : X t = 0
  · left
    simpa [P,A,hx] using init.1.ne'
  by_cases ha : A t = 0
  · have hb : B t ≠ 0 := by
      intro h
      let s := -(X t)^4
      have e : (AiReal s : ℂ) = Ai s := by simpa using (Ai_real_derivs 0 s).1
      have e' : (↑(deriv AiReal s) : ℂ) = deriv Ai s := by simpa using (Ai_real_derivs 1 s).1
      exact (airyLocation.1 s (by rw [← e, show AiReal s = 0 from ha]; simp)).2.2
        (by rw [← e', show deriv AiReal s = 0 from h]; simp)
    left
    simp [P,ha,hx,hb]
  right
  unfold Q
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hx)) ha

lemma ds {t : ℝ} (ht : 0 < t) :
    HasDerivAt W (P t / (4 * X t ^ 5)) t ∧
    HasDerivAt P (5/(6*t)*P t - (1 + 5/(36*t^2))*Q t) t ∧
    HasDerivAt Q (P t + 5/(6*t)*Q t) t := by
  have hx := xp ht
  have he : t = 2 * X t ^ 6 / 3 := by linarith [six ht]
  have dx : HasDerivAt X (1/(4*X t^5)) t := by
    have d := ((((hasDerivAt_id' t).const_mul (3:ℝ)).div_const 2).rpow_const
      (p := (1/6:ℝ)) (.inl (by dsimp; positivity)))
    convert d using 1 <;> try rfl
    rw [Real.rpow_sub_one (by positivity)]
    change 1/(4*X t^5) = 3*1/2 * (1/6) * (X t / (3*t/2))
    rw [← six ht]
    field_simp
    ring
  have da : HasDerivAt A (-B t / X t^2) t := by
    convert (dAi _).comp t (dx.pow 4).neg using 1 <;> try rfl
    unfold B
    try simp only [Pi.neg_apply,Pi.pow_apply]
    norm_num
    field_simp
  have db : HasDerivAt B (X t^2 * A t) t := by
    convert (dB _).comp t (dx.pow 4).neg using 1 <;> try rfl
    unfold A
    try simp only [Pi.neg_apply,Pi.pow_apply]
    norm_num
    field_simp
  refine ⟨?_, ?_, ?_⟩
  · convert dx.mul da using 1 <;> try rfl
    unfold P
    field_simp
    ring
  · convert da.sub (((dx.pow 4).const_mul 4).mul db) using 1 <;> try rfl
    unfold P Q
    norm_num
    generalize X t = x, A t = a, B t = b at *
    rw [he]
    field_simp
    ring
  · convert (((dx.pow 6).const_mul 4).mul da) using 1 <;> try rfl
    unfold P Q
    norm_num
    generalize X t = x, A t = a, B t = b at *
    rw [he]
    field_simp
    ring

def Z (t : ℝ) : ℂ := P t + Q t * Complex.I

/-- Take a continuous logarithm on the whole real line and normalize it at zero. -/
lemma liftZ : ∃ f : ℝ → ℂ, Continuous f ∧ (f 0).im = 0 ∧ ∀ t, Complex.exp (f t) = Z t := by
  have := (convex_univ (𝕜 := ℝ) (E := ℝ)).contractibleSpace univ_nonempty
  have hc : Continuous Z := by unfold Z P Q; fun_prop
  have hn : 0 ∉ Z '' univ := by
    rintro ⟨t, -, h⟩
    have a := congrArg Complex.re h
    have b := congrArg Complex.im h
    simp [Z] at a b
    exact (pair t).elim (· a) (· b)
  obtain ⟨g,c,e⟩ := Complex.exists_continuousOn_eqOn_exp_comp
    (U := univ) (by unfold IsSimplyConnected; infer_instance) isOpen_univ hc.continuousOn hn
  have eg (t : ℝ) : Complex.exp (g t) = Z t := e (mem_univ t)
  have z : Z 0 = ↑(AiReal 0) := by simp [Z,P,Q,A,X,Real.zero_rpow]
  refine ⟨fun t => g t - g 0 + ↑(log (AiReal 0)), ?_, by simp, fun t => ?_⟩
  · have := continuousOn_univ.mp c
    fun_prop
  rw [Complex.exp_add, Complex.exp_sub, ← Complex.ofReal_exp, exp_log init.1]
  rw [← z, ← eg 0, div_mul_cancel₀ _ (Complex.exp_ne_zero _), eg]

/-- Locally the difference of two values of the lift is the principal log of the quotient. -/
lemma logDer {f : ℝ → ℂ} (c : Continuous f) (e : ∀ t, Complex.exp (f t) = Z t)
    {t : ℝ} {d : ℂ} (h : HasDerivAt Z d t) :
    HasDerivAt (fun y => (f y).im) (d / Z t).im t := by
  have hn : Z t ≠ 0 := e t ▸ Complex.exp_ne_zero _
  have hd := ((h.div_const (Z t)).clog_real (by
    rw [div_self hn]; exact Complex.one_mem_slitPlane)).add_const (f t)
  rw [div_self hn, div_one] at hd
  apply Complex.imCLM.hasFDerivAt.comp_hasDerivAt t
    (show HasDerivAt f (d / Z t) t from ?_)
  refine hd.congr_of_eventuallyEq ?_
  have hc : Continuous (fun y => (f y - f t).im) := by fun_prop
  filter_upwards [hc.continuousAt (x := t) (Ioo_mem_nhds
    (show -π < (f t - f t).im by simpa using pi_pos)
    (show (f t - f t).im < π by simpa using pi_pos))] with y hy
  rw [← e y, ← e t, ← Complex.exp_sub, Complex.log_exp hy.1 hy.2.le, sub_add_cancel]

def Rate (θ : ℝ → ℝ) (t : ℝ) := 1 + 5 * sin (θ t)^2 / (36*t^2)

lemma phase : ∃ θ R : ℝ → ℝ, Continuous θ ∧ θ 0 = 0 ∧
    (∀ t, 0 < R t ∧ P t = R t * cos (θ t) ∧ Q t = R t * sin (θ t)) ∧
    ∀ t, 0 < t → HasDerivAt θ (Rate θ t) t := by
  obtain ⟨f,c,z,e⟩ := liftZ
  let θ := fun t => (f t).im
  let R := fun t => exp (f t).re
  have eq (t : ℝ) : 0 < R t ∧ P t = R t * cos (θ t) ∧ Q t = R t * sin (θ t) := by
    refine ⟨exp_pos _, ?_, ?_⟩
    · simpa [Z,Complex.exp_re] using congrArg Complex.re (e t).symm
    · simpa [Z,Complex.exp_im] using congrArg Complex.im (e t).symm
  refine ⟨θ,R,by unfold θ; fun_prop,z,eq,fun t ht => ?_⟩
  obtain ⟨-,dp,dq⟩ := ds ht
  have h := logDer c e (dp.ofReal_comp.add (dq.ofReal_comp.mul_const Complex.I))
  convert h using 1
  simp only [Z, Complex.div_im,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.mul_re,Complex.mul_im,Complex.I_re,
    Complex.I_im,mul_zero,mul_one,zero_add,sub_zero,add_zero]
  obtain ⟨hr,hp,hq⟩ := eq t
  unfold Rate
  rw [hp,hq,show R t * cos (θ t) * (R t * cos (θ t)) +
    R t * sin (θ t) * (R t * sin (θ t)) = R t ^ 2 by
      linear_combination (R t)^2 * sin_sq_add_cos_sq (θ t)]
  field_simp
  nlinarith [sin_sq_add_cos_sq (θ t)]

lemma barrier {θ : ℝ → ℝ} (c : Continuous θ)
    (d : ∀ t, 0 < t → HasDerivAt θ (Rate θ t) t)
    (small : ∀ᶠ t in 𝓝[>] (0:ℝ), θ t < 6*t) :
    ∀ t, 0 < t → θ t < 6*t := by
  intro t ht
  by_contra! h
  obtain ⟨a,ha,ha0,hat⟩ := (small.and (eventually_mem_nhdsWithin.and
    (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds ht)))).exists
  change 0 < a at ha0
  change a < t at hat
  obtain ⟨u,⟨⟨hau,hut⟩,hu⟩,least⟩ :=
    ((isCompact_Icc (a := a) (b := t)).inter_right (isClosed_le (continuous_const.mul continuous_id) c)
      ).exists_isLeast ⟨t,⟨hat.le,le_rfl⟩,h⟩
  change 6*u ≤ θ u at hu
  have au : a < u := lt_of_le_of_ne hau (by rintro rfl; linarith)
  have up := ha0.trans au
  have pre : ∀ᶠ y in 𝓝[<] u, θ y < 6*y := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds au)]
      with y (hy : y < u) (ay : a < y)
    exact lt_of_not_ge (fun g => hy.not_ge (least ⟨⟨ay.le,hy.le.trans hut⟩,g⟩))
  have eq : θ u = 6*u := hu.antisymm'
    (le_of_tendsto_of_tendsto c.continuousAt.continuousWithinAt
      (continuous_const.mul continuous_id).continuousAt.continuousWithinAt
      (pre.mono fun _ l => l.le))
  have r : Rate θ u < 6 := by
    unfold Rate
    rw [eq, add_comm, ← lt_sub_iff_add_lt, div_lt_iff₀ (by positivity)]
    have m := abs_sin_lt_abs (show 6*u ≠ 0 by positivity)
    rw [abs_of_pos (show 0 < 6*u by positivity)] at m
    nlinarith [pow_lt_pow_left₀ m (abs_nonneg _) (show (2:ℕ) ≠ 0 by decide), sq_abs (sin (6*u))]
  have hd := (hasDerivAt_iff_tendsto_slope_left_right.mp
    ((d u up).sub ((hasDerivAt_id' u).const_mul 6))).1
  obtain ⟨y,hy,hyu,hs⟩ := (pre.and (eventually_mem_nhdsWithin.and
    (hd.eventually (gt_mem_nhds (show Rate θ u - 6 * 1 < 0 by linarith))))).exists
  change y < u at hyu
  rw [slope_def_field] at hs
  simp only [Pi.sub_apply,eq,sub_self,sub_zero] at hs
  exact (div_pos_of_neg_of_neg (sub_neg.mpr hy) (sub_neg.mpr hyu)).not_ge hs.le

/-- Near zero B < 0 implies P > A, so tan θ = Q/P < 6t. -/
lemma small {θ R : ℝ → ℝ} (c : Continuous θ) (z : θ 0 = 0)
    (eq : ∀ t, 0 < R t ∧ P t = R t * cos (θ t) ∧ Q t = R t * sin (θ t))
    (pos : ∀ t, 0 < t → 0 < θ t) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), θ t < 6*t := by
  have h0 : B 0 < 0 := by simpa [B,X,Real.zero_rpow] using init.2
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (cb.continuousAt (gt_mem_nhds h0)), mem_nhdsWithin_of_mem_nhds
    (c.continuousAt (gt_mem_nhds (show θ 0 < π/2 by rw [z]; positivity)))]
    with t (ht : 0 < t) (hb : B t < 0) (hθ : θ t < π/2)
  obtain ⟨hr,hp,hq⟩ := eq t
  have hc := Real.cos_pos_of_mem_Ioo (show θ t ∈ Ioo (-(π/2)) (π/2) from
    ⟨by linarith [pos t ht],hθ⟩)
  apply (Real.lt_tan (pos t ht) hθ).trans
  rw [tan_eq_sin_div_cos,div_lt_iff₀ hc,← mul_lt_mul_iff_right₀ hr, ← hq,
    mul_left_comm (R t), ← hp]
  unfold Q P
  rw [six ht]
  have hx := xp ht
  nlinarith [mul_neg_of_pos_of_neg (show 0 < t * X t ^ 4 by positivity) hb]


def D (θ : ℝ → ℝ) (t : ℝ) := θ t - t
def E (θ : ℝ → ℝ) (t : ℝ) := D θ t + 5/(36*t)

lemma inc {θ : ℝ → ℝ} (c : Continuous θ)
    (d : ∀ t, 0 < t → HasDerivAt θ (Rate θ t) t) :
    MonotoneOn (D θ) (Ici 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici _) (by unfold D; fun_prop)
  · rw [interior_Ici]
    intro t ht
    exact ((d t ht).sub (hasDerivAt_id' t)).differentiableAt.differentiableWithinAt
  rw [interior_Ici]
  intro t ht
  rw [show deriv (D θ) t = _ from ((d t ht).sub (hasDerivAt_id' t)).deriv]
  unfold Rate
  linarith [show 0 ≤ 5 * sin (θ t)^2 / (36*t^2) by positivity]

lemma dec {θ : ℝ → ℝ} (d : ∀ t, 0 < t → HasDerivAt θ (Rate θ t) t) :
    AntitoneOn (E θ) (Ioi 0) := by
  have de (t : ℝ) (ht : 0 < t) : HasDerivAt (E θ)
      (Rate θ t - 1 + (0 * (36*t) - 5 * (36*1))/(36*t)^2) t :=
    ((d t ht).sub (hasDerivAt_id' t)).add ((hasDerivAt_const t (5:ℝ)).div
      ((hasDerivAt_id' t).const_mul 36) (by dsimp; positivity))
  have df : DifferentiableOn ℝ (E θ) (Ioi 0) :=
    fun t ht => (de t ht).differentiableAt.differentiableWithinAt
  apply antitoneOn_of_deriv_nonpos (convex_Ioi _) df.continuousOn (df.mono interior_subset)
  rw [isOpen_Ioi.interior_eq]
  intro t ht
  change 0 < t at ht
  rw [(de t ht).deriv]
  unfold Rate
  field_simp
  nlinarith [sin_sq_add_cos_sq (θ t),sq_nonneg (cos (θ t))]

/-- D increases and E = D + 5/(36t) decreases. Evaluating E at 1/6 bounds the limit. -/
lemma limitD {θ : ℝ → ℝ} (m : MonotoneOn (D θ) (Ici 0))
    (n : AntitoneOn (E θ) (Ioi 0)) (z : θ 0 = 0)
    (b : ∀ t, 0 < t → θ t < 6*t) :
    ∃ L : ℝ, 0 ≤ L ∧ L ≤ 5/3 ∧ Tendsto (D θ) atTop (𝓝 L) ∧
      ∀ t, 0 < t → |D θ t - L| ≤ 5/(36*t) := by
  have be : E θ (1/6) ≤ 5/3 := by
    unfold E D
    linarith [b (1/6) (by norm_num)]
  let g := fun t : ℝ => D θ (max (1/6) t)
  have mg : Monotone g := fun a b h => m (by simp) (by simp)
    (max_le_max le_rfl h)
  have top (t : ℝ) (ht : 1/6 ≤ t) : D θ t ≤ 5/3 := by
    apply le_trans _ ((n (by norm_num : (1/6:ℝ) ∈ Ioi 0)
      (show t ∈ Ioi 0 by change 0 < t; linarith) ht).trans be)
    have : 0 < t := by linarith
    exact le_add_of_nonneg_right (by positivity)
  have bg : BddAbove (range g) := ⟨5/3, by rintro _ ⟨t,rfl⟩; exact top _ (le_max_left _ _)⟩
  let L := ⨆ t, g t
  have l : Tendsto (D θ) atTop (𝓝 L) := (tendsto_atTop_ciSup mg bg).congr' (by
    filter_upwards [eventually_ge_atTop (1/6:ℝ)] with t ht
    simp only [g,max_eq_right ht])
  have lo (t : ℝ) (ht : 0 ≤ t) : D θ t ≤ L := by
    apply ge_of_tendsto l
    filter_upwards [eventually_ge_atTop t] with u hu
    exact m ht (ht.trans hu) hu
  refine ⟨L, by simpa [D,z] using lo 0 le_rfl,
    le_of_tendsto l ((eventually_ge_atTop _).mono top), l, fun t ht => ?_⟩
  have hi : L ≤ E θ t := by
    apply le_of_tendsto l
    filter_upwards [eventually_ge_atTop t] with u hu
    have hu' := ht.trans_le hu
    exact le_trans (le_add_of_nonneg_right (by positivity : 0 ≤ 5/(36*u))) (n ht hu' hu)
  rw [abs_of_nonpos (sub_nonpos.mpr (lo t ht.le))]
  unfold E at hi
  linarith

def T (s : ℝ) := 2*s^(3/2:ℝ)/3
def U (s : ℝ) := Real.sqrt π * s^(1/4:ℝ) * AiReal (-s)
def V (s : ℝ) := Real.sqrt π * s^(-(1/4):ℝ) * deriv AiReal (-s)

lemma realAxes :
    ∃ C : ℝ, ∀ᶠ s : ℝ in atTop,
      |U s - sin (T s + π/4)| ≤ C * s^(-(3/2):ℝ) ∧
      |V s + cos (T s + π/4)| ≤ C * s^(-(3/2):ℝ) := by
  obtain ⟨C,R,_,hr,h⟩ := asymptotics.2.1
  refine ⟨C, eventually_atTop.2 ⟨R,fun s hs => ?_⟩⟩
  have hp := hr.trans_le hs
  have a : (AiReal (-s) : ℂ) = Ai (-↑s) := by simpa using (Ai_real_derivs 0 (-s)).1
  have b : (↑(deriv AiReal (-s)) : ℂ) = deriv Ai (-↑s) := by
    simpa using (Ai_real_derivs 1 (-s)).1
  have cast (x : ℝ) : ‖(↑x : ℂ)‖ = |x| := by simp
  constructor
  · rw [← cast]
    unfold U T
    push_cast [Complex.ofReal_cpow hp.le,a]
    exact (h s hs).1
  · rw [← cast]
    unfold V T
    push_cast [Complex.ofReal_cpow hp.le,b]
    exact (h s hs).2.1

lemma coord {s : ℝ} (hs : 0 < s) :
    X (T s) = s^(1/4:ℝ) ∧ X (T s)^4 = s := by
  have x : X (T s) = s^(1/4:ℝ) := by
    unfold X T
    rw [show 3 * (2 * s ^ (3/2:ℝ) / 3) / 2 = s^(3/2:ℝ) by ring,
      ← Real.rpow_mul hs.le]
    norm_num
  refine ⟨x,?_⟩
  rw [x, ← Real.rpow_mul_natCast hs.le]
  norm_num

lemma det {θ R : ℝ → ℝ}
    (eq : ∀ t, 0 < R t ∧ P t = R t * cos (θ t) ∧ Q t = R t * sin (θ t))
    {s : ℝ} (hs : 0 < s) :
    U s * cos (θ (T s)) + V s * sin (θ (T s)) =
      U s * sin (θ (T s)) / (6*T s) := by
  have ht : 0 < T s := by unfold T; positivity
  have hx := xp ht
  obtain ⟨x,y⟩ := coord hs
  have u : U s = Real.sqrt π * X (T s) * A (T s) := by unfold U A; rw [y,x]
  have v : V s = Real.sqrt π * (X (T s))⁻¹ * B (T s) := by
    unfold V B
    rw [y,x,Real.rpow_neg hs.le]
  rw [u,v]
  have h : P (T s) * sin (θ (T s)) = Q (T s) * cos (θ (T s)) := by
    rw [(eq _).2.1,(eq _).2.2]; ring
  unfold P Q at h
  have h6 : 6*T s = 4 * X (T s)^6 := by linarith [six ht]
  rw [h6]
  field_simp
  linear_combination -h

/-- The two axis estimates and the determinant identity force sin (L - π/4) = 0. -/
lemma identify {θ R : ℝ → ℝ}
    (eq : ∀ t, 0 < R t ∧ P t = R t * cos (θ t) ∧ Q t = R t * sin (θ t))
    {L : ℝ} (lo : 0 ≤ L) (hi : L ≤ 5/3) (l : Tendsto (D θ) atTop (𝓝 L)) :
    L = π/4 := by
  have tt : Tendsto T atTop atTop :=
    ((tendsto_rpow_atTop (show (0:ℝ) < 3/2 by norm_num)).const_mul_atTop
      (show (0:ℝ) < 2 by norm_num)).atTop_div_const (by norm_num)
  obtain ⟨C,h⟩ := realAxes
  let b := fun s : ℝ => C * s^(-(3/2):ℝ)
  have bz : Tendsto b atTop (𝓝 0) := by
    simpa [b] using (tendsto_rpow_neg_atTop (show (0:ℝ) < 3/2 by norm_num)).const_mul C
  have lim : Tendsto (fun s => sin (D θ (T s) - π/4)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (g := fun s => b s + b s + (b s + 1) / (6*T s)) ?_ ?_
    · filter_upwards [h,eventually_gt_atTop (0:ℝ)] with s ⟨hu,hv⟩ hs
      have ht : 0 < T s := by unfold T; positivity
      have ub : |U s| ≤ b s + 1 := by
        simpa using (abs_add_le (U s - sin (T s + π/4)) (sin (T s + π/4))).trans
          (add_le_add hu (abs_sin_le_one _))
      rw [Real.norm_eq_abs, show sin (D θ (T s) - π/4) =
          (U s - sin (T s + π/4)) * cos (θ (T s)) +
          (V s + cos (T s + π/4)) * sin (θ (T s)) -
          U s * sin (θ (T s)) / (6*T s) by
            unfold D
            rw [sub_sub, sin_sub, ← det eq hs]; ring]
      refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans
        (add_le_add ?_ ?_)) ?_)
      · rw [abs_mul]
        simpa using mul_le_mul hu (abs_cos_le_one (θ (T s))) (abs_nonneg _) ((abs_nonneg _).trans hu)
      · rw [abs_mul]
        simpa using mul_le_mul hv (abs_sin_le_one (θ (T s))) (abs_nonneg _) ((abs_nonneg _).trans hv)
      · rw [abs_div,abs_mul,abs_of_pos (show 0 < 6*T s by positivity)]
        apply div_le_div_of_nonneg_right _ (by positivity)
        simpa using mul_le_mul ub (abs_sin_le_one (θ (T s))) (abs_nonneg _) ((abs_nonneg _).trans ub)
    · simpa using (bz.add bz).add ((bz.add_const 1).div_atTop
        (tt.const_mul_atTop (show (0:ℝ) < 6 by norm_num)))
  have ez : sin (L - π/4) = 0 :=
    tendsto_nhds_unique (Real.continuous_sin.continuousAt.tendsto.comp ((l.comp tt).sub_const (π/4))) lim
  have e : L - π/4 = 0 := strictMonoOn_sin.injOn
    (by constructor <;> linarith [pi_gt_three]) (by constructor <;> linarith [pi_gt_three])
    (ez.trans sin_zero.symm)
  exact sub_eq_zero.mp e

end Angle
open Angle

theorem airyAngle : Expected.airyAngle := by
  obtain ⟨θ,R,c,z,eq,d⟩ := phase
  have m := inc c d
  have pos (t : ℝ) (ht : 0 < t) : 0 < θ t := by
    have h := m (show (0:ℝ) ∈ Ici 0 from mem_Ici.mpr le_rfl) ht.le ht.le
    unfold D at h
    linarith
  have b := barrier c d (small c z eq pos)
  obtain ⟨L,lo,hi,l,err⟩ := limitD m (dec d) z b
  obtain rfl := identify eq lo hi l
  refine ⟨W,θ,?_,c.continuousOn,?_,?_,lo,hi,l,err⟩
  · intro s hs
    change W (T s) = _
    unfold W A
    rw [(coord hs).2, (coord hs).1]
  · simpa [z] using (c.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  intro t ht
  have hx := xp ht
  obtain ⟨hr,hp,hq⟩ := eq t
  refine ⟨(ds ht).1.differentiableAt,⟨R t / (4 * X t^5),by positivity,?_,?_⟩,
    d t ht,pos t ht,b t ht⟩
  · rw [div_mul_eq_mul_div, ← hq]
    unfold Q W
    field_simp
  · rw [(ds ht).1.deriv,hp]
    ring

end JointExpansions.AN14
