import Mathlib.Analysis.Real.Pi.Bounds
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.BesselCircle
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.BesselChart
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.BesselSeries
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.RealTransfer
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.D01_CUBIC_DIVISION
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Batteries.Tactic.OpenPrivate

open Filter Metric Set MeasureTheory Complex
open scoped Topology ContDiff Real ComplexConjugate
noncomputable section
namespace JointExpansions.AN15
open _root_.Specs.JointExpansions.AN15
open Division Transfer
namespace Circle
open private decay from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.RealTransfer
open private box small from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.D01_FOLD

@[local fun_prop] private lemma ofSm : ContDiff ℝ ∞ Complex.ofReal := Complex.ofRealCLM.contDiff

private def W (x : ℝ) : ℂ :=
  ↑(Real.smoothTransition (x+π)) - ↑(Real.smoothTransition (x-π))

private lemma Wsm : ContDiff ℝ ∞ W := by
  have h : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  unfold W
  fun_prop

private lemma Wzero (x : ℝ) (h : x ≤ -π ∨ π+1 ≤ x) : W x = 0 := by
  have := Real.pi_pos
  rcases h with h|h
  · simp [W, Real.smoothTransition.zero_of_nonpos (show x+π ≤ 0 by linarith),
      Real.smoothTransition.zero_of_nonpos (show x-π ≤ 0 by linarith)]
  · simp [W, Real.smoothTransition.one_of_one_le (show 1 ≤ x+π by linarith),
      Real.smoothTransition.one_of_one_le (show 1 ≤ x-π by linarith)]

private lemma window {f : ℝ → ℂ} (hc : Continuous f) (hp : Function.Periodic f (2*π)) :
    (∫ x in -π..π, f x) = ∫ x, f x * W x := by
  have h := Real.pi_gt_three
  have c : Continuous (fun x => f x * W x) := hc.mul Wsm.continuous
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc (-π) (π+2*π))
    (f := fun x => f x * W x) (by
      intro x hx
      simp only [mem_Ioc,not_and] at hx
      have hx' : x ≤ -π ∨ π+1 ≤ x := by
        by_cases e : -π < x
        · specialize hx e
          right; linarith
        · left; linarith
      rw [Wzero x hx', mul_zero]),
    ← intervalIntegral.integral_of_le (by linarith : -π ≤ π+2*π),
    ← intervalIntegral.integral_add_adjacent_intervals
      (c.intervalIntegrable (-π) π) (c.intervalIntegrable π (π+2*π))]
  have shift := intervalIntegral.integral_comp_add_right (a := -π) (b := π)
    (fun x => f x * W x) (2*π)
  rw [show -π+2*π = π by ring] at shift
  rw [← shift, ← intervalIntegral.integral_add (c.intervalIntegrable _ _)
    ((show Continuous (fun x => f (x+2*π) * W (x+2*π)) from c.comp (continuous_id.add continuous_const)).intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le (by linarith : -π ≤ π)] at hx
  obtain ⟨l,u⟩ := hx
  simp only [hp x,W, Real.smoothTransition.zero_of_nonpos (show x-π ≤ 0 by linarith),
    Real.smoothTransition.one_of_one_le (show 1 ≤ x+2*π+π by linarith),
    show x+2*π-π = x+π by ring, ofReal_one, ofReal_zero]
  ring

private def phase (s x : ℝ) : ℂ := ↑(x - (1+s)*Real.sin x)
private def E (s L x : ℝ) := exp (I * L * phase s x)
private lemma phaseSm : ContDiff ℝ ∞ (fun p : ℝ × ℝ => phase p.1 p.2) := by
  unfold phase
  fun_prop

private lemma periodic (s : ℝ) (n : ℕ) : Function.Periodic (E s n) (2*π) := by
  intro x
  unfold E phase
  rw [Real.sin_add_two_pi]
  simp only [ofReal_sub, ofReal_mul, ofReal_add, ofReal_one, ofReal_ofNat, ofReal_natCast]
  rw [show I * n * ((x + 2 * (π : ℂ)) - (1+s)*Real.sin x) =
    I * n * (x - (1+(s : ℂ))*Real.sin x) + n * (2*π*I) by ring,
    Complex.exp_add, exp_nat_mul_two_pi_mul_I, mul_one]

private lemma dj {f : Family} (hf : ContDiff ℝ ∞ (fun p : ℝ × ℝ => f p.1 p.2)) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => deriv (f p.1) p.2) := by
  let F := fun p : ℝ × ℝ => f p.1 p.2
  have e : (fun p : ℝ × ℝ => deriv (f p.1) p.2) = fun p => fderiv ℝ F p (0,1) := by
    funext p
    exact ((hf.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt
      (f := fun t => (p.1,t)) p.2 ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' _))).deriv
  rw [e]
  exact (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private lemma jets {f a : Family} {D : ℝ} {K : Set ℝ} (hk : IsCompact K)
    (ha : ∀ s, |s| ≤ D → tsupport (a s) ⊆ K)
    (hf : ContDiff ℝ ∞ (fun p : ℝ × ℝ => f p.1 p.2)) : boundedJets D a f := by
  intro n
  have sm : ContDiff ℝ ∞ (fun p : ℝ × ℝ => iteratedDeriv n (f p.1) p.2) := by
    induction n with
    | zero => simpa using hf
    | succ n ih =>
      simp_rw [iteratedDeriv_succ]
      exact dj (f := fun s => iteratedDeriv n (f s)) ih
  obtain ⟨B,hB⟩ := ((isCompact_Icc (a := -D) (b := D)).prod hk).exists_bound_of_continuousOn
    sm.continuous.continuousOn
  exact ⟨B,fun s hs x hx => hB (s,x) ⟨abs_le.mp hs,ha s hs hx⟩⟩

private lemma exteriorDecay {k : Family}
    (sm : ContDiff ℝ ∞ (fun p : ℝ × ℝ => k p.1 p.2))
    (out : ∀ s x, 1 ≤ |x| → k s x = 0)
    (near : ∀ᶠ p : ℝ × ℝ in 𝓝 (0,0), k p.1 p.2 = 1) :
    ∃ D : ℝ, 0 < D ∧ rapid D (exterior phase (fun s x => W x - k s x)) := by
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp near
  have pi := Real.pi_gt_three
  let b := min (r/2) 1
  have hb : 0 < b := by unfold b; positivity
  have br : b < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  have b1 : b ≤ 1 := min_le_right _ _
  let K := Icc (-π) (π+1) ∩ {x : ℝ | b ≤ |x|}
  have hk : IsCompact K := isCompact_Icc.inter_right (isClosed_le continuous_const continuous_abs)
  obtain ⟨y,hy,hm⟩ := hk.exists_isMinOn ⟨π,⟨by linarith,by linarith⟩,
    show b ≤ |π| by rw [abs_of_pos Real.pi_pos]; linarith⟩
    (f := fun x => 1 - Real.cos x) (by fun_prop)
  obtain ⟨⟨l,u⟩,e⟩ := hy
  change b ≤ |y| at e
  have pos : 0 < 1 - Real.cos y := sub_pos.mpr ((Real.cos_le_one y).lt_of_ne (by
    intro he
    have := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith : -(2*π) < y)
      (by linarith : y < 2*π)).mp he
    simp [this] at e
    linarith))
  let D := min b ((1 - Real.cos y)/2)
  have hd : 0 < D := lt_min hb (half_pos pos)
  let a : Family := fun s x => W x - k s x
  have ha : ContDiff ℝ ∞ (fun p : ℝ × ℝ => a p.1 p.2) := (Wsm.comp contDiff_snd).sub sm
  have sup (s : ℝ) (hs : |s| ≤ D) : tsupport (a s) ⊆ K := by
    apply closure_minimal _ hk.isClosed
    intro x hx
    change W x - k s x ≠ 0 at hx
    have mid : -π < x ∧ x < π+1 := by
      by_contra! hh
      have hh' : x ≤ -π ∨ π+1 ≤ x := or_iff_not_imp_left.mpr fun j => hh (not_le.mp j)
      rw [Wzero x hh',out s x (by rcases hh' with g|g <;> grind [abs_le',le_abs_self,neg_le_abs]),sub_zero] at hx
      contradiction
    refine ⟨⟨mid.1.le,mid.2.le⟩,show b ≤ |x| from ?_⟩
    by_contra! lt
    have j := abs_lt.mp lt
    have hkx : k s x = 1 := h (show (s,x) ∈ ball ((0,0) : ℝ × ℝ) r by
      simpa [Prod.dist_eq,Real.dist_eq] using
        And.intro ((hs.trans (min_le_left _ _)).trans_lt br) (lt.trans br))
    simp [W,hkx, Real.smoothTransition.one_of_one_le (show 1 ≤ x+π by linarith),
      Real.smoothTransition.zero_of_nonpos (show x-π ≤ 0 by linarith)] at hx
  refine ⟨D,hd,decay hk hd ?_ (jets hk sup ha) (jets hk sup (dj (f := phase) phaseSm))⟩
  intro s hs
  have smooth (f : Family) (hf : ContDiff ℝ ∞ (fun p : ℝ × ℝ => f p.1 p.2)) :
      ContDiff ℝ ∞ (f s) := hf.comp (contDiff_const.prodMk contDiff_id)
  refine ⟨smooth a ha,sup s hs,fun x hx => ⟨Eventually.of_forall fun t =>
    (smooth phase phaseSm).contDiffAt,ofReal_im _,?_⟩⟩
  have der : deriv (phase s) x = ↑(1 - (1+s)*Real.cos x) :=
    ((hasDerivAt_id' x).sub ((Real.hasDerivAt_sin x).const_mul (1+s))).ofReal_comp.deriv
  rw [der,Complex.norm_real,Real.norm_eq_abs]
  apply le_trans _ (le_abs_self _)
  have p : s * Real.cos x ≤ D := (le_abs_self _).trans (by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one x)).trans hs)
  have q : 1 - Real.cos y ≤ 1 - Real.cos x := hm (sup s hs hx)
  have d : D ≤ (1 - Real.cos y)/2 := min_le_right _ _
  linarith

private lemma splitCircle {k : Family}
    (sm : ContDiff ℝ ∞ (fun p : ℝ × ℝ => k p.1 p.2))
    (out : ∀ s x, 1 ≤ |x| → k s x = 0)
    (near : ∀ᶠ p : ℝ × ℝ in 𝓝 (0,0), k p.1 p.2 = 1) :
    ∃ D : ℝ, 0 < D ∧ ∀ M : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (s : ℝ), 0 < n → |s| ≤ D →
      ‖besselJ n (n * (1 + (s : ℂ))) -
        (2 * (π : ℂ))⁻¹ * (∫ x, E s n x * k s x)‖ ≤ C / (n : ℝ)^M := by
  obtain ⟨D,hD,rap⟩ := exteriorDecay sm out near
  refine ⟨D,hD,fun M => ?_⟩
  obtain ⟨C,hC,bound⟩ := rap M
  let q := (2 * (π : ℂ))⁻¹
  refine ⟨‖q‖ * C,by positivity,?_⟩
  intro n s hn hs
  have ec : Continuous (E s n) := by unfold E phase; fun_prop
  have kc : Continuous (k s) := sm.continuous.comp (continuous_const.prodMk continuous_id)
  have integ (f : ℝ → ℂ) (hf : Continuous f) (ho : ∀ x, x ≤ -π ∨ π+1 ≤ x → f x = 0) :
      Integrable (fun x => E s n x * f x) := by
    apply (ec.mul hf).integrable_of_hasCompactSupport
    apply HasCompactSupport.intro (isCompact_Icc (a := -π) (b := π+1))
    intro x hx
    simp only [mem_Icc,not_and] at hx
    simp only [Pi.mul_apply,mul_eq_zero]
    right
    apply ho
    by_cases w : -π ≤ x
    · exact Or.inr (le_of_not_ge (hx w))
    · exact Or.inl (le_of_not_ge w)
  have ik := integ _ kc (by
    intro x hx
    apply out
    have := Real.pi_gt_three
    rcases hx with h|h <;> linarith [neg_le_abs x,le_abs_self x])
  have iw := integ _ Wsm.continuous Wzero
  have eq : (fun x : ℝ => exp (I * (n * (x : ℂ) - n*(1+(s : ℂ))*Real.sin x))) = E s n := by
    funext x
    unfold E phase
    push_cast
    congr 1
    ring
  rw [besselJ_circle,eq,window ec (periodic s n),← mul_sub,← integral_sub iw ik,norm_mul,
    mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  simp_rw [← mul_sub]
  exact bound s n hs (by exact_mod_cast hn)

private lemma changeVar {s z R : ℝ} {X : Hol} {k χ : ℝ → ℂ}
    (hi : InjOn (Xr X s) (Ioo (-R) R))
    (hk : ∀ x, k x ≠ 0 → x ∈ Xr X s '' Ioo (-R) R)
    (hc : ∀ u, χ u ≠ 0 → |u| < R)
    (info : ∀ u : ℝ, |u| < R →
      HasDerivAt (Xr X s) (inverseJacobian X (u,s)).re u ∧
      ↑|(inverseJacobian X (u,s)).re| = inverseJacobian X (u,s) ∧
      phase s (Xr X s u) = ↑(realCubicPhase z u) ∧ k (Xr X s u) = χ u)
    (L : ℝ) :
    (∫ x, E s L x * k x) = ∫ u, wave z L u * (χ u * inverseJacobian X (u,s)) := by
  have der (u : ℝ) (hu : u ∈ Ioo (-R) R) :=
    (info u (abs_lt.mpr hu)).1.hasDerivWithinAt (s := Ioo (-R) R)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Xr X s '' Ioo (-R) R)
    (f := fun x => E s L x * k x) (by
      intro x hx
      rw [show k x = 0 from Classical.byContradiction fun h => hx (hk x h),mul_zero]),
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo der hi,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo (-R) R)
      (f := fun u => wave z L u * (χ u * inverseJacobian X (u,s))) (by
        intro u hu
        rw [show χ u = 0 from Classical.byContradiction fun h => hu (abs_lt.mp (hc u h)),zero_mul,mul_zero])]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro u hu
  obtain ⟨_,a,b,c⟩ := info u (abs_lt.mpr hu)
  simp only [E,wave,real_smul,a,b,c]
  ring

open private afst asnd from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.D01_FOLD
private lemma coefficients {R η : ℝ} {a : Hol}
    (hR : 0 < R) (hη : 0 < η) (hs : η < R^2)
    (ha : AnalyticOnNhd ℂ a (domain R η))
    (h0 : a (0,0) = besselScale)
    (he : ∀ t z : ℂ, ‖t‖ < R → ‖z‖ < η → a (-t,z) = a (t,z)) :
    ∃ (α β : ℂ → ℂ) (H : Hol), step R η a α β H ∧
      α 0 = besselScale ∧ ∀ z, ‖z‖ < η → β z = 0 := by
  obtain ⟨f,A,B,H,hf,h⟩ := cubicDivision R η hR hη hs a ha
  have st := (h 0).2.1
  rw [hf] at st
  obtain ⟨an,bn,hn,eq⟩ := st.1
  have other : divides R η a (A 0) (fun z => -B 0 z) (fun p => H 0 (-p.1,p.2)) := by
    refine ⟨an,fun z hz => (bn z hz).neg,?_,?_⟩
    · intro p hp
      exact (hn (-p.1,p.2) ⟨by simpa using hp.1,hp.2⟩).comp (f := fun q : ℂ × ℂ => (-q.1,q.2)) (afst.neg.prod asnd)
    intro t z ht hz
    rw [← he t z ht hz,eq (-t) z (by simpa) hz]
    ring
  refine ⟨_,_,_,st,st.2.2.2.1.trans h0,fun z hz => ?_⟩
  have l : B 0 z = -B 0 z := (st.2.1 _ _ _ other).2.1 (by simpa)
  exact neg_eq_self.mp l.symm

private def pull (t : Hol) (b : ContDiffBump ((0,0) : ℝ × ℝ)) (χ : ℝ → ℂ) : Family :=
  fun s x => b (s,x) * χ (t (x,s)).re

private lemma pullSm {t : Hol} {b : ContDiffBump ((0,0) : ℝ × ℝ)} {χ : ℝ → ℂ}
    (ht : ∀ x s : ℂ, ‖x‖ ≤ b.rOut → ‖s‖ ≤ b.rOut → AnalyticAt ℂ t (x,s))
    (hc : ContDiff ℝ ∞ χ) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => pull t b χ p.1 p.2) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  by_cases h : dist p (0,0) ≤ b.rOut
  · simp only [Prod.dist_eq,Real.dist_eq,sub_zero,max_le_iff] at h
    let j := fun p : ℝ × ℝ => ((p.2 : ℂ),(p.1 : ℂ))
    have hj : ContDiff ℝ ∞ j := by unfold j; fun_prop
    have atp : AnalyticAt ℂ t (j p) := ht p.2 p.1 (by simpa using h.2) (by simpa using h.1)
    have ht' : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => (t (j p)).re) p :=
      Complex.reCLM.contDiff.contDiffAt.comp p (((atp.restrictScalars (𝕜 := ℝ)).contDiffAt).comp
        p hj.contDiffAt)
    exact (ofSm.contDiffAt.comp p b.contDiffAt).mul (hc.contDiffAt.comp p ht')
  · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [((continuous_id.dist (continuous_const (y := ((0,0) : ℝ × ℝ)))).continuousAt
      (Ioi_mem_nhds (not_le.mp h)))] with q hq
    simp [pull,b.zero_of_le_dist (show b.rOut ≤ dist q (0,0) from le_of_lt hq)]

private lemma pullNear {t : Hol} {b : ContDiffBump ((0,0) : ℝ × ℝ)} {χ : ℝ → ℂ}
    (ht : AnalyticAt ℂ t (0,0)) (ht0 : t (0,0) = 0)
    {r : ℝ} (hr : 0 < r) (hc : ∀ u, |u| ≤ r → χ u = 1) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (0,0), pull t b χ p.1 p.2 = 1 := by
  let j := fun p : ℝ × ℝ => ((p.2 : ℂ),(p.1 : ℂ))
  have hj : Continuous j := by unfold j; fun_prop
  have tj : Tendsto j (𝓝 (0,0)) (𝓝 (0,0)) := by simpa [j] using hj.tendsto (0,0)
  have h : Tendsto (fun p => |(t (j p)).re|) (𝓝 (0,0)) (𝓝 0) := by
    simpa [ht0, Function.comp_def] using
      (Complex.continuous_re.continuousAt.tendsto.comp (ht.continuousAt.tendsto.comp tj)).abs
  filter_upwards [b.eventuallyEq_one,h.eventually (gt_mem_nhds hr)] with p hp hq
  change b p = 1 at hp
  change |(t (j p)).re| < r at hq
  change (b p : ℂ) * χ (t (j p)).re = 1
  rw [hp,hc _ hq.le,ofReal_one,one_mul]

private lemma cutoff {R : ℝ} (hR : 0 < R) :
    ∃ (r : ℝ) (χ : ℝ → ℂ), 0 < r ∧ r < R ∧ ContDiff ℝ ∞ χ ∧
      tsupport χ ⊆ Ioo (-R) R ∧ ∀ u, |u| ≤ r → χ u = 1 := by
  let b : ContDiffBump (0 : ℝ) := ⟨R/4,R/2,by linarith,by linarith⟩
  refine ⟨R/4,fun x => b x,by linarith,by linarith,ofSm.comp b.contDiff,?_,?_⟩
  · have sub : tsupport (fun x => (b x : ℂ)) ⊆ tsupport b := by
      apply closure_mono
      intro x hx
      simpa [Function.mem_support] using hx
    rw [b.tsupport_eq] at sub
    intro u hu
    have h : |u| ≤ R/2 := by simpa [b,Real.dist_eq] using sub hu
    exact abs_lt.mp (by linarith)
  intro u hu
  change (b u : ℂ) = 1
  rw [b.one_of_mem_closedBall (by simpa [b,Real.dist_eq]),ofReal_one]

open private jacD from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.BesselChart

private lemma rv {x : ℝ} : ‖(x : ℂ)‖ = |x| := by simp

private lemma radius {Q : ℂ → Prop} (h : ∀ᶠ z in 𝓝 (0 : ℂ), Q z) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z : ℂ, ‖z‖ ≤ δ → Q z := by
  obtain ⟨d,hd,H⟩ := Metric.mem_nhds_iff.mp h
  exact ⟨d/2,half_pos hd,fun z hz => H (by simpa using hz.trans_lt (half_lt_self hd))⟩

private lemma amplitudeBox {X : Hol} {g : ℂ → ℂ}
    (ag : AnalyticAt ℂ g 0) (g0 : g 0 = 0)
    (aj : AnalyticAt ℂ (inverseJacobian X) (0,0))
    (ev : ∀ᶠ p : ℂ × ℂ in 𝓝 (0,0), inverseJacobian X (-p.1,p.2) = inverseJacobian X p) :
    let a : Hol := fun p => inverseJacobian X (p.1,g p.2)
    ∃ d : ℝ, 0 < d ∧ ∀ u z : ℂ, ‖u‖ ≤ d → ‖z‖ ≤ d →
      AnalyticAt ℂ a (u,z) ∧ a (-u,z) = a (u,z) := by
  intro a
  let j : Hol := fun p => g p.2
  have gj : AnalyticAt ℂ j (0,0) := ag.comp (f := fun p : ℂ × ℂ => p.2) asnd
  have hj := (afst.prod gj)
  have p0 : ((0 : ℂ),j (0,0)) = (0,0) := by simp [j,g0]
  have aj' : AnalyticAt ℂ (inverseJacobian X) (0,j (0,0)) := by rwa [p0]
  have aa : AnalyticAt ℂ a (0,0) := AnalyticAt.comp (g := inverseJacobian X) (x := (0,0)) (f := fun p : ℂ × ℂ => (p.1,j p)) aj' hj
  apply box (Q := fun p => AnalyticAt ℂ a p ∧ a (-p.1,p.2) = a p)
  apply aa.eventually_analyticAt.and
  have ev' : ∀ᶠ p : ℂ × ℂ in 𝓝 (0,j (0,0)), inverseJacobian X (-p.1,p.2) = inverseJacobian X p := by rwa [p0]
  exact hj.continuousAt.eventually ev'

private lemma transport {t X : Hol} {R m s z : ℝ} {χ : ℝ → ℂ}
    {b : ContDiffBump ((0,0) : ℝ × ℝ)}
    (bs : |s| ≤ b.rIn) (bm : b.rOut < m)
    (tr : ∀ x : ℝ, |x| ≤ b.rOut → conj (t (x,s)) = t (x,s))
    (inj : InjOn (fun x => t (x,s)) (ball (0 : ℂ) m))
    (norm : ∀ x : ℂ, ‖x‖ < m → besselPhase (x,s) = cubicPhase z (t (x,s)))
    (iv : ∀ u : ℝ, |u| < R →
      ‖X (u,s)‖ < b.rIn ∧ t (X (u,s),s) = u ∧ AnalyticAt ℂ X (u,s) ∧
      conj (X (u,s)) = X (u,s) ∧ conj (inverseJacobian X (u,s)) = inverseJacobian X (u,s) ∧
      0 < (inverseJacobian X (u,s)).re)
    (sup : tsupport χ ⊆ Ioo (-R) R) (L : ℝ) :
    (∫ x, E s L x * pull t b χ s x) =
      ∫ u, wave z L u * (χ u * inverseJacobian X (u,s)) := by
  have c (u : ℝ) (hu : χ u ≠ 0) := abs_lt.mpr (sup (subset_closure (show u ∈ Function.support χ from hu)))
  have re (u : ℝ) (hu : |u| < R) : (Xr X s u : ℂ) = X (u,s) :=
    conj_eq_iff_re.mp (iv u hu).2.2.2.1
  have sub : b.rIn < m := b.rIn_lt_rOut.trans bm
  apply changeVar _ _ c _ L
  · intro u hu v hv eq
    have a := abs_lt.mpr hu
    have d := abs_lt.mpr hv
    have f := congrArg Complex.ofReal eq
    rw [re u a,re v d] at f
    apply Complex.ofReal_injective
    exact (iv u a).2.1.symm.trans ((congrArg (fun w => t (w,s)) f).trans (iv v d).2.1)
  · intro x hx
    have xsmall : |x| ≤ b.rOut := by
      by_contra! h
      have q : b (s,x) = 0 := b.zero_of_le_dist (by
        simp only [Prod.dist_eq, Real.dist_eq, sub_zero]
        exact h.le.trans (le_max_right _ _))
      simp [pull,q] at hx
    let u := (t (x,s)).re
    have hu : |u| < R := c u (by intro h; exact hx (by unfold pull; rw [show χ (t (x,s)).re = 0 from h,mul_zero]))
    have eq : X (u,s) = x := inj
      (by simpa using (iv u hu).1.trans sub) (by simpa using xsmall.trans_lt bm)
      ((iv u hu).2.1.trans (conj_eq_iff_re.mp (tr x xsmall)))
    exact ⟨u,abs_lt.mp hu,by simp [Xr,eq]⟩
  intro u hu
  obtain ⟨xs,tx,ax,_,jr,jp⟩ := iv u hu
  refine ⟨(jacD ax).real_of_complex,by rw [abs_of_pos jp,conj_eq_iff_re.mp jr],?_,?_⟩
  · have h := norm _ (xs.trans sub)
    rw [tx,← re u hu] at h
    simpa [phase,besselPhase,ofReal_realCubicPhase] using h
  · have w : b (s,Xr X s u) = 1 := b.one_of_mem_closedBall (by
      simp only [mem_closedBall,Prod.dist_eq,Real.dist_eq,sub_zero,max_le_iff]
      exact ⟨bs,(abs_re_le_norm _).trans xs.le⟩)
    simp [pull,w,re u hu,tx]

end Circle
open Circle
open private box small from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.D01_FOLD

set_option maxHeartbeats 1600000 in
theorem besselCircle : circleLocalization := by
  obtain ⟨A,ζ,g,t,X,chart,az,dz,rem,ag,gl,gr,rz,odd,aj,j0,ev,real⟩ := besselChart
  have chart' := chart
  obtain ⟨_,_,z0,t0,_,m,ρ,d,hm,hρ,hd,_,_,at',ax,H⟩ := chart
  have g0 : g 0 = 0 := by simpa [z0] using gl.self_of_nhds
  let a : Hol := fun p => inverseJacobian X (p.1,g p.2)
  obtain ⟨l,hl,ab⟩ := amplitudeBox ag g0 aj ev
  have tAn : AnalyticAt ℂ t (0,0) := at' _ ⟨mem_ball_self hm,mem_ball_self hd⟩
  have xAn : AnalyticAt ℂ X (0,0) := ax _ ⟨mem_ball_self hρ,mem_ball_self hd⟩
  have x0 : X (0,0) = 0 := by
    have j := odd.self_of_nhds.2
    simp only [neg_zero] at j
    exact neg_eq_self.mp j.symm
  obtain ⟨v,hv,vb⟩ := box (tAn.eventually_analyticAt.and real)
  let B := min (min v 1) (m/2)
  have hB : 0 < B := by unfold B; positivity
  let b : ContDiffBump ((0,0) : ℝ × ℝ) := ⟨B/2,B,half_pos hB,half_lt_self hB⟩
  have bv : b.rOut ≤ v := (min_le_left _ _).trans (min_le_left _ _)
  have bm : b.rOut < m := (min_le_right _ _).trans_lt (half_lt_self hm)
  have b1 : b.rOut ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have xsmall : ∀ᶠ p in 𝓝 (0,0), ‖X p‖ < b.rIn :=
    xAn.continuousAt.eventually (by rw [x0]; exact small b.rIn_pos)
  obtain ⟨w,hw,wb⟩ := box (xsmall.and (xAn.eventually_analyticAt.and real))
  let R := min l (min w ρ)
  have hR : 0 < R := by unfold R; positivity
  obtain ⟨r,χ,hr,hrR,hc,sup,one⟩ := cutoff hR
  let η := min l (r^2/2)
  have hη : 0 < η := by unfold η; positivity
  have ηr : η < r^2 := (min_le_right _ _).trans_lt (half_lt_self (pow_pos hr 2))
  let Z := η/2
  have hZ := half_pos hη
  have aa : AnalyticOnNhd ℂ a (domain R η) := by
    intro p hp
    obtain ⟨h,k⟩ := hp
    simp only [mem_ball,dist_zero_right] at h k
    exact (ab _ _ (h.le.trans (min_le_left _ _)) (k.le.trans (min_le_left _ _))).1
  have ae (u z : ℂ) (hu : ‖u‖ < R) (hz : ‖z‖ < η) : a (-u,z) = a (u,z) :=
    (ab u z (hu.le.trans (min_le_left _ _)) (hz.le.trans (min_le_left _ _))).2
  have cf := coefficients hR hη (ηr.trans (by gcongr)) aa (by simpa [a,g0] using j0) ae
  have ks := pullSm (t := t) (b := b) (fun x s hx hs =>
    (vb x s (hx.trans bv) (hs.trans bv)).1) hc
  have ko (s x : ℝ) (hx : 1 ≤ |x|) : pull t b χ s x = 0 := by
    have e : b (s,x) = 0 := b.zero_of_le_dist (by
      simp only [Prod.dist_eq,Real.dist_eq,sub_zero]
      exact (b1.trans hx).trans (le_max_right _ _))
    simp [pull,e]
  obtain ⟨D,hD,err⟩ := splitCircle ks ko (pullNear tAn t0 hr one)
  have tz : Tendsto ζ (𝓝 0) (𝓝 0) := by simpa [z0] using dz.continuousAt.tendsto
  obtain ⟨δ,hδ,hp⟩ := radius ((small hD).and ((small b.rIn_pos).and ((small hw).and
    ((small hd).and (az.and (gl.and (rz.and (tz.eventually (small hZ)))))))))
  have param (s : ℝ) (hs : |s| ≤ δ) :
      ζ s = ((ζ s).re : ℂ) ∧ |(ζ s).re| ≤ Z ∧ g (ζ s) = s := by
    obtain ⟨_,_,_,_,_,inv,rlt,lt⟩ := hp s (by simpa)
    exact ⟨(conj_eq_iff_re.mp (rlt (conj_ofReal s))).symm,
      (abs_re_le_norm _).trans lt.le,inv⟩
  refine ⟨A,ζ,g,t,X,a,χ,R,η,r,Z,δ,chart',az,odd,rem,ag,gr,
    hr,hrR,hZ,half_lt_self hη,ηr,hδ,hc,sup,one,rfl,aa,param,cf,?_⟩
  intro M
  obtain ⟨C,hC,bd⟩ := err M
  refine ⟨C,hC,fun n s hn hs => ?_⟩
  obtain ⟨sd,sb,sw,sm,As,inv,_,_⟩ := hp s (by simpa)
  obtain ⟨form,inj,right⟩ := H s sm
  have bs : |s| ≤ b.rIn := by simpa using sb.le
  have tr (x : ℝ) (hx : |x| ≤ b.rOut) : conj (t (x,s)) = t (x,s) :=
    ((vb x s (by simpa using hx.trans bv)
      (sb.le.trans (b.rIn_lt_rOut.le.trans bv))).2 (conj_ofReal x) (conj_ofReal s)).1
  have norm (x : ℂ) (hx : ‖x‖ < m) :
      besselPhase (x,s) = cubicPhase (ζ s).re (t (x,s)) := by
    rw [form x hx,As,zero_add,← (param s hs).1]
  have localEq := transport (X := X) bs bm tr inj norm (R := R) (χ := χ) (by
    intro u hu
    have ur : ‖(u : ℂ)‖ < min w ρ := by rw [rv]; exact hu.trans_le (min_le_right _ _)
    obtain ⟨xs,ana,rl⟩ := wb u s (ur.le.trans (min_le_left _ _)) sw.le
    exact ⟨xs,(right u (ur.trans_le (min_le_right _ _))).2,ana,
      (rl (conj_ofReal u) (conj_ofReal s)).2⟩) sup n
  have est := bd n s hn (by simpa using sd.le)
  rw [localEq] at est
  simpa only [a,inv] using est

end JointExpansions.AN15
