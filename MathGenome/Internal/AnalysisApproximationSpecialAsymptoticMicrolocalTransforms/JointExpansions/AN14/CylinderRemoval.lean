import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.CylinderRemoval
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.C03_BESSEL_FIRST
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.LocallyUniformLimit

open Complex Filter Set Metric Asymptotics
open scoped Topology Real ComplexConjugate
noncomputable section
namespace JointExpansions.AN14

private def Joint (F : ℂ → ℂ → ℂ) :=
  ∀ p : ℂ × ℂ, p.2 ∈ slitPlane → DifferentiableAt ℂ (Function.uncurry F) p

private lemma Joint.arg {F} (h : Joint F) (a : ℂ) :
    DifferentiableOn ℂ (F a) slitPlane := fun z hz =>
  ((h (a,z) hz).comp z (f := fun w => (a,w)) (by fun_prop)).differentiableWithinAt

private lemma Joint.ord {F} (h : Joint F) {z} (hz : z ∈ slitPlane) :
    Differentiable ℂ (fun w => F w z) := fun a =>
  (h (a,z) hz).comp a (f := fun w => (w,z)) (by fun_prop)

private lemma localConv {F : ℂ → ℂ → ℂ} {s : Set ℂ} (hs : IsOpen s) (a : ℂ) {l : Filter ℂ} (hl : l ≤ 𝓝 a)
    (h : ∀ z ∈ s, ContinuousAt (Function.uncurry F) (a,z)) :
    TendstoLocallyUniformlyOn F (F a) l s := by
  apply hs.tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr
  intro z hz
  apply Tendsto.mono_left _ (Filter.prod_mono hl le_rfl)
  rw [← nhds_prod_eq]
  have hc := (h z hz).tendsto
  exact ((hc.comp (show ContinuousAt (fun p : ℂ × ℂ => (a,p.2)) (a,z) by fun_prop)).prodMk_nhds
    hc).mono_right (nhds_le_uniformity _)

private def D (F : ℂ → ℂ → ℂ) (a w z : ℂ) := dslope (fun t => F t z) a w

private lemma contD {F : ℂ → ℂ → ℂ}
    (hc : ∀ p : ℂ × ℂ, p.2 ∈ slitPlane → ContinuousAt (Function.uncurry F) p)
    (hd : ∀ z ∈ slitPlane, Differentiable ℂ (fun t => F t z))
    (a z : ℂ) (hz : z ∈ slitPlane) :
    ContinuousAt (Function.uncurry (D F a)) (a,z) := by
  have hu := localConv (F := fun y t => F t y) isOpen_univ z le_rfl fun t _ =>
    (hc (t,z) hz).comp (x := (z,t)) (f := fun p : ℂ × ℂ => (p.2,p.1)) (by fun_prop)
  have hb := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ).mp hu
    _ (subset_univ _) (isCompact_closedBall a 1)
  have ha : ContinuousAt (D F a · z) a := continuousAt_dslope_same.mpr (hd z hz a)
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have he4 : 0 < ε / 4 := by positivity
  have he2 : 0 < ε / 2 := by positivity
  have hm := Metric.tendstoUniformlyOn_iff.mp hb _ he4
  filter_upwards [continuousAt_fst.preimage_mem_nhds (ball_mem_nhds a zero_lt_one),
    continuousAt_snd.preimage_mem_nhds (isOpen_slitPlane.mem_nhds hz),
    continuousAt_snd.preimage_mem_nhds hm,
    (ha.comp continuousAt_fst).preimage_mem_nhds (ball_mem_nhds _ he2)] with p hp hy hq ht
  change p.2 ∈ slitPlane at hy
  change p.1 ∈ ball a 1 at hp
  change ∀ t ∈ closedBall a 1, dist (F t z) (F t p.2) < ε/4 at hq
  change dist (D F a p.1 z) (D F a a z) < ε/2 at ht
  let g := fun t => F t p.2 - F t z
  have hg : MapsTo g (ball a 1) (closedBall (g a) (ε/2)) := by
    intro t ht'
    rw [mem_closedBall, dist_eq_norm_sub]
    apply (norm_sub_le _ _).trans
    have h1 := hq t (ball_subset_closedBall ht')
    have h2 := hq a (mem_closedBall_self zero_le_one)
    rw [dist_comm, dist_eq_norm_sub] at h1 h2
    unfold g
    linarith
  have h := norm_dslope_le_div_of_mapsTo_ball
    ((hd _ hy).sub (hd _ hz)).differentiableOn hg hp
  have eq : dslope g a p.1 = D F a p.1 p.2 - D F a p.1 z := by
    unfold D g
    by_cases e : p.1 = a
    · rw [e, dslope_same, dslope_same, dslope_same, deriv_fun_sub (hd _ hy a) (hd _ hz a)]
    · simp only [dslope_of_ne _ e, slope_def_field]; ring
  change ‖dslope g a p.1‖ ≤ ε/2/1 at h
  rw [eq, div_one, ← dist_eq_norm_sub] at h
  exact (dist_triangle _ _ _).trans_lt (by exact (add_lt_add_of_le_of_lt h ht).trans_le (by linarith))

private lemma diffFromD {F : ℂ → ℂ → ℂ} {a z : ℂ}
    (hc : ContinuousAt (Function.uncurry (D F a)) (a,z))
    (hd : DifferentiableAt ℂ (F a) z) :
    DifferentiableAt ℂ (Function.uncurry F) (a,z) := by
  let g := fun p : ℂ × ℂ => (p.1-a) * (D F a p.1 p.2 - D F a a z)
  have h0 : HasFDerivAt g (0 : (ℂ × ℂ) →L[ℂ] ℂ) (a,z) := by
    have ho : (fun p : ℂ × ℂ => D F a p.1 p.2 - D F a a z) =o[𝓝 (a,z)] (fun _ => (1 : ℝ)) :=
      (isLittleO_one_iff ℝ).mpr (by simpa [Function.uncurry] using hc.tendsto.sub_const (D F a a z))
    have hb : (fun p : ℂ × ℂ => p.1 - a) =O[𝓝 (a,z)] (fun p => ‖p - (a,z)‖) :=
      isBigO_of_le _ fun p => by simpa using norm_fst_le (p - (a,z))
    rw [hasFDerivAt_iff_isLittleO]
    simpa [g, isLittleO_norm_right] using hb.mul_isLittleO ho
  have h : DifferentiableAt ℂ (fun p : ℂ × ℂ => F a p.2 + (p.1-a) * D F a a z + g p) (a,z) :=
    ((hd.comp (a,z) differentiableAt_snd).add
      ((differentiableAt_fst.sub_const a).mul_const _)).add h0.differentiableAt
  apply h.congr_of_eventuallyEq
  apply Eventually.of_forall
  intro p
  have he := sub_smul_dslope (fun t => F t p.2) a p.1
  change (p.1 - a) * D F a p.1 p.2 = F p.1 p.2 - F a p.2 at he
  simp only [Function.uncurry, g]
  linear_combination -he

private lemma jointDiv {u v : ℂ × ℂ → ℂ} {x : ℂ × ℂ} (hu : DifferentiableAt ℂ u x)
    (hv : DifferentiableAt ℂ v x) (hne : v x ≠ 0) :
    DifferentiableAt ℂ (fun p => u p / v p) x := by
  simp only [div_eq_mul_inv]
  exact hu.mul (hv.inv hne)

private lemma Joint.divided {F} (h : Joint F) (a : ℂ) : Joint (D F a) := by
  have away (p : ℂ × ℂ) (hz : p.2 ∈ slitPlane) (hne : p.1 ≠ a) :
      DifferentiableAt ℂ (Function.uncurry (D F a)) p := by
    have hh := jointDiv ((h p hz).sub ((h (a,p.2) hz).comp p
      (f := fun q : ℂ × ℂ => (a,q.2)) (by fun_prop)))
      (show DifferentiableAt ℂ (fun q : ℂ × ℂ => q.1-a) p by fun_prop) (sub_ne_zero.mpr hne)
    apply hh.congr_of_eventuallyEq
    filter_upwards [continuousAt_fst.preimage_mem_nhds (isOpen_ne.mem_nhds hne)] with q hq
    simp [Function.uncurry, D, dslope_of_ne _ (show q.1 ≠ a from hq), slope_def_field]
  have hc (p : ℂ × ℂ) (hz : p.2 ∈ slitPlane) :
      ContinuousAt (Function.uncurry (D F a)) p := by
    by_cases e : p.1 = a
    · obtain ⟨w,z⟩ := p
      change w = a at e
      subst w
      exact contD (fun q hq => (h q hq).continuousAt) (fun _ hy => h.ord hy) a z hz
    exact (away p hz e).continuousAt
  rintro ⟨w,z⟩ hz
  by_cases e : w = a
  · subst w
    apply diffFromD
    · apply contD hc _ a z hz
      intro y hy
      exact differentiableOn_univ.mp ((differentiableOn_dslope univ_mem).mpr
        (h.ord hy).differentiableOn)
    have hu := localConv (F := D F a) isOpen_slitPlane a (nhdsWithin_le_nhds (s := {a}ᶜ))
      fun y hy => hc (a,y) hy
    apply DifferentiableOn.differentiableAt (hu.differentiableOn _ isOpen_slitPlane)
      (isOpen_slitPlane.mem_nhds hz)
    filter_upwards [self_mem_nhdsWithin] with t ht
    intro y hy
    exact ((away (t,y) hy ht).comp y (f := fun u => (t,u)) (by fun_prop)).differentiableWithinAt
  exact away (w,z) hz e

private lemma sinD (a : ℂ) :
    HasDerivAt orderSin (cos (π*a) * π) a :=
  by simpa [orderSin, Function.comp_def] using! (hasDerivAt_sin _).comp a ((hasDerivAt_id' a).const_mul (π : ℂ))

private lemma simple {a : ℂ} (h : orderSin a = 0) : deriv orderSin a ≠ 0 := by
  rw [(sinD a).deriv]
  refine mul_ne_zero (fun e => ?_) (ofReal_ne_zero.mpr Real.pi_ne_zero)
  have he := sin_sq_add_cos_sq (π*a)
  unfold orderSin at h
  simp [h,e] at he

private lemma zeroIff (a : ℂ) : orderSin a = 0 ↔ ∃ n : ℤ, a = n := by
  rw [orderSin, sin_eq_zero_iff]
  exact exists_congr fun n => by
    rw [mul_comm (n : ℂ), mul_right_inj' (ofReal_ne_zero.mpr Real.pi_ne_zero)]

private lemma regular (a : ℂ) : ∀ᶠ w in 𝓝[≠] a, orderSin w ≠ 0 := by
  by_cases h : orderSin a = 0
  · exact (sinD a).differentiableAt.hasDerivAt.eventually_ne (simple h)
  exact ((sinD a).continuousAt.tendsto.eventually_ne h).filter_mono nhdsWithin_le_nhds

private lemma Joint.quotient {F} (h : Joint F)
    (hv : ∀ a z, orderSin a = 0 → z ∈ slitPlane → F a z = 0) :
    Joint (orderQuot F) := by
  rintro ⟨a,z⟩ hz
  by_cases e : orderSin a = 0
  · have ds : Differentiable ℂ (dslope orderSin a) :=
      differentiableOn_univ.mp ((differentiableOn_dslope univ_mem).mpr
        (fun t _ => (sinD t).differentiableAt.differentiableWithinAt))
    have hh := jointDiv (h.divided a (a,z) hz)
      ((ds a).comp (a,z) (f := Prod.fst) differentiableAt_fst)
      (show dslope orderSin a a ≠ 0 by rw [dslope_same]; exact simple e)
    apply hh.congr_of_eventuallyEq
    have he : ∀ᶠ w in 𝓝 a, w ≠ a → orderSin w ≠ 0 :=
      eventually_nhdsWithin_iff.mp (regular a)
    filter_upwards [continuousAt_fst.preimage_mem_nhds he,
      continuousAt_snd.preimage_mem_nhds (isOpen_slitPlane.mem_nhds hz)] with p hp hy
    change p.1 ≠ a → orderSin p.1 ≠ 0 at hp
    change p.2 ∈ slitPlane at hy
    by_cases hw : p.1 = a
    · simp [Function.uncurry, orderQuot, hw, e, D]
    simp only [Function.uncurry, Function.comp_apply, orderQuot, ite_eq_right (hp hw), D,
      dslope_of_ne _ hw, slope_def_field, hv a _ e hy, e, sub_zero]
    field_simp [sub_ne_zero.mpr hw, hp hw]
  · have hh := jointDiv (h (a,z) hz)
      ((sinD a).differentiableAt.comp (a,z) (f := Prod.fst) differentiableAt_fst) e
    apply hh.congr_of_eventuallyEq
    filter_upwards [continuousAt_fst.preimage_mem_nhds
      ((sinD a).continuousAt.tendsto.eventually_ne e)] with p hp
    exact ite_eq_right hp

private lemma jJoint : Joint besselJ := fun p hp => (first_joint p hp).1
private lemma iJoint : Joint besselI := fun p hp => (first_joint p hp).2

private lemma numJoint : Joint yNum ∧ Joint kNum := by
  have neg {F} (h : Joint F) (p : ℂ × ℂ) (hp : p.2 ∈ slitPlane) :
      DifferentiableAt ℂ (fun q : ℂ × ℂ => F (-q.1) q.2) p :=
    (h (-p.1,p.2) hp).comp p (f := fun q : ℂ × ℂ => (-q.1,q.2)) (by fun_prop)
  constructor
  · intro p hp
    exact ((show DifferentiableAt ℂ (fun q : ℂ × ℂ => cos (π*q.1)) p by fun_prop).mul
      (jJoint p hp)).sub (neg jJoint p hp)
  · intro p hp
    exact ((neg iJoint p hp).sub (iJoint p hp)).const_mul (π/2 : ℂ)

private lemma vanish (a z : ℂ) (ha : orderSin a = 0) (hz : z ∈ slitPlane) :
    yNum a z = 0 ∧ kNum a z = 0 := by
  obtain ⟨n,rfl⟩ := (zeroIff a).mp ha
  have h (k : ℕ) : cos (π * (k : ℂ)) = (-1)^k := by
    rw [mul_comm]
    exact_mod_cast congrArg (fun x : ℝ => (x : ℂ)) (Real.cos_nat_mul_pi k) |>.trans rfl
  have pos (k : ℕ) : yNum k z = 0 ∧ kNum k z = 0 := by
    simp [yNum, kNum, h, (first_negative k z hz).1, (first_negative k z hz).2]
  cases n with
  | ofNat k => exact_mod_cast pos k
  | negSucc k =>
    rw [Int.cast_negSucc]
    simp only [yNum, kNum, mul_neg, cos_neg, neg_neg, h, (first_negative _ z hz).1,
      (first_negative _ z hz).2, ← mul_assoc, ← mul_pow, mul_one, one_mul, one_pow,
      sub_self, mul_zero, and_self]

private lemma yJoint : Joint besselY :=
  numJoint.1.quotient fun a z ha hz => (vanish a z ha hz).1
private lemma kJoint : Joint besselK :=
  numJoint.2.quotient fun a z ha hz => (vanish a z ha hz).2

theorem second_joint : Specs.second_joint := fun p hp => ⟨yJoint p hp, kJoint p hp⟩

theorem second_formula : Specs.second_formula := by
  intro a z _ ha
  have he : orderSin a ≠ 0 := fun h => (zeroIff a).mp h |>.elim fun n hn => ha n hn
  simp [besselY, besselK, orderQuot, he]

theorem second_limits : Specs.second_limits := by
  intro n z hz
  constructor
  · apply (yJoint.ord hz n).continuousAt.continuousWithinAt.tendsto.congr'
    filter_upwards [regular n] with w hw
    exact ite_eq_right hw
  · apply (kJoint.ord hz n).continuousAt.continuousWithinAt.tendsto.congr'
    filter_upwards [regular n] with w hw
    exact ite_eq_right hw

theorem second_even : Specs.second_even := by
  intro a z hz
  have h := (kJoint.ord hz).continuous
  apply tendsto_nhds_unique_of_eventuallyEq
    ((h.continuousAt.comp (continuousAt_id.neg : ContinuousAt (fun t : ℂ => -t) a)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := {a}ᶜ))) (h.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  filter_upwards [regular a] with w hw
  have he : orderSin (-w) = -orderSin w := by simp [orderSin]
  simp [besselK, orderQuot, he, hw, kNum]
  ring

private lemma conjTwo : conj (2 : ℂ) = 2 := by
  rw [one_add_one_eq_two.symm, map_add, map_one]

private lemma realSum {s b : ℂ} (hs : conj s = s) (a x : ℝ) (hx : 0 < x)
    (h : HasSum (fun k => cylinderTerm s a k x) b) : conj b = b := by
  have eq : conj ∘ (fun k => cylinderTerm s a k x) = (fun k => cylinderTerm s a k x) := by
    funext k
    have he : ((x : ℂ)/2).arg ≠ π := by
      rw [show (x : ℂ)/2 = ((x/2 : ℝ) : ℂ) by push_cast; rfl,
        arg_ofReal_of_nonneg (by positivity)]
      exact Real.pi_pos.ne
    have hp := conj_cpow ((x : ℂ)/2) (↑(2*k) + (a : ℂ)) he
    simp [conjTwo] at hp
    simp [cylinderTerm, hs, ← Gamma_conj, ← hp]
  have hh := h.map (conj : ℂ →+* ℂ) continuous_conj
  rw [eq] at hh
  exact hh.unique h

private lemma realFirst (a x : ℝ) (hx : 0 < x) :
    conj (besselJ a x) = besselJ a x ∧ conj (besselI a x) = besselI a x := by
  obtain ⟨hj,hi⟩ := first_series a x (ofReal_mem_slitPlane.mpr hx)
  exact ⟨realSum (by simp) a x hx hj, realSum (by simp) a x hx hi⟩

private lemma realQuot {F} (h : Joint (orderQuot F)) (a x : ℝ) (hx : 0 < x)
    (hr : ∀ t : ℝ, conj (F t x) = F t x) :
    conj (orderQuot F a x) = orderQuot F a x := by
  have ht : Tendsto ofReal (𝓝[≠] a) (𝓝[≠] (a : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨continuous_ofReal.continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact fun e => ht (ofReal_injective e)
  have hl := ((h.ord (ofReal_mem_slitPlane.mpr hx) a).continuousAt.tendsto.comp
    (ht.mono_right nhdsWithin_le_nhds))
  apply tendsto_nhds_unique_of_eventuallyEq (continuous_conj.continuousAt.tendsto.comp hl) hl
  filter_upwards [ht.eventually (regular a)] with t ht'
  simp [orderQuot, ht', hr, show conj (orderSin t) = orderSin t by simp [orderSin, ← sin_conj]]

theorem second_real : Specs.second_real := by
  intro a x hx
  constructor
  · apply realQuot yJoint a x hx
    intro t
    have hn := (realFirst (-t) x hx).1
    rw [ofReal_neg] at hn
    simp [yNum, (realFirst t x hx).1, hn, ← cos_conj]
  · apply realQuot kJoint a x hx
    intro t
    have hn := (realFirst (-t) x hx).2
    rw [ofReal_neg] at hn
    simp [conjTwo, kNum, (realFirst t x hx).2, hn]

private def L (c z : ℂ) (f : ℂ → ℂ) :=
  z^2 * deriv (deriv f) z + z * deriv f z + c * f z

private lemma linearODE {c z : ℂ} (hz : z ∈ slitPlane) {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f slitPlane) (hg : DifferentiableOn ℂ g slitPlane)
    (ef : L c z f = 0) (eg : L c z g = 0) (a b : ℂ) :
    L c z (fun t => a * f t + b * g t) = 0 := by
  have d {u v : ℂ → ℂ} (hu : DifferentiableOn ℂ u slitPlane)
      (hv : DifferentiableOn ℂ v slitPlane) (t : ℂ) (ht : t ∈ slitPlane) :
      deriv (fun y => a * u y + b * v y) t = a * deriv u t + b * deriv v t :=
    (((hu.differentiableAt (isOpen_slitPlane.mem_nhds ht)).hasDerivAt.const_mul a).add
      ((hv.differentiableAt (isOpen_slitPlane.mem_nhds ht)).hasDerivAt.const_mul b)).deriv
  have he : deriv (fun t => a * f t + b * g t) =ᶠ[𝓝 z]
      (fun t => a * deriv f t + b * deriv g t) :=
    (isOpen_slitPlane.eventually_mem hz).mono (d hf hg)
  unfold L at *
  rw [he.deriv_eq, d (hf.deriv isOpen_slitPlane) (hg.deriv isOpen_slitPlane) z hz, d hf hg z hz]
  linear_combination a * ef + b * eg

private lemma extendODE {F} (h : Joint F) (a z c : ℂ) (hz : z ∈ slitPlane)
    (he : ∀ w, orderSin w ≠ 0 → L (c - w^2) z (F w) = 0) :
    L (c - a^2) z (F a) = 0 := by
  have hu := localConv (F := F) isOpen_slitPlane a
    (nhdsWithin_le_nhds (s := {a}ᶜ)) fun t ht => (h (a,t) ht).continuousAt
  have hd := hu.deriv (Eventually.of_forall h.arg) isOpen_slitPlane
  have hdd := hd.deriv (Eventually.of_forall fun t => (h.arg t).deriv isOpen_slitPlane)
    isOpen_slitPlane
  have hc : Tendsto (fun w : ℂ => c - w^2) (𝓝[≠] a) (𝓝 (c - a^2)) :=
    (show ContinuousAt (fun w : ℂ => c - w^2) a by fun_prop).tendsto.mono_left nhdsWithin_le_nhds
  exact tendsto_nhds_unique_of_eventuallyEq
    ((((hdd.tendsto_at hz).const_mul (z^2)).add ((hd.tendsto_at hz).const_mul z)).add
      (hc.mul (hu.tendsto_at hz))) tendsto_const_nhds ((regular a).mono he)

theorem second_ode : Specs.second_ode := by
  intro a z hz
  constructor
  · apply extendODE yJoint a z (z^2) hz
    intro w hw
    have hj : L (z^2 - w^2) z (besselJ (-w)) = 0 := by
      simpa [L] using (first_ode (-w) z hz).1
    have e : besselY w = fun t => cos (π*w) / orderSin w * besselJ w t +
        (-1 / orderSin w) * besselJ (-w) t := by
      funext t
      simp only [besselY, orderQuot, ite_eq_right hw, yNum]
      ring
    rw [e]
    exact linearODE hz (jJoint.arg w) (jJoint.arg (-w)) (first_ode w z hz).1 hj _ _
  · have hi (w : ℂ) : L (-(z^2) - w^2) z (besselI w) = 0 := by
      unfold L
      linear_combination (first_ode w z hz).2
    have hk : L (-(z^2) - a^2) z (besselK a) = 0 := by
      apply extendODE kJoint a z (-(z^2)) hz
      intro w hw
      have e : besselK w = fun t => (π/2 : ℂ) / orderSin w * besselI (-w) t +
          (-(π/2 : ℂ) / orderSin w) * besselI w t := by
        funext t
        simp only [besselK, orderQuot, ite_eq_right hw, kNum]
        ring
      rw [e]
      exact linearODE hz (iJoint.arg (-w)) (iJoint.arg w) (by simpa using hi (-w)) (hi w) _ _
    unfold L at hk
    linear_combination hk

end JointExpansions.AN14
