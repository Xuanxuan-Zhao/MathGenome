import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.LogDerivativePointwise
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.CountingBridge
import Mathlib.Analysis.Complex.CanonicalDecomposition
import Mathlib.Analysis.Complex.Harmonic.Poisson
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Calculus.LogDeriv

noncomputable section
open Set Filter Metric Complex Real Function D12Complex D12Complex.LocalQuotientsArithmetic
open scoped Topology ComplexConjugate Classical
namespace FourVolumeAnalysis.Nevanlinna
open CountingBridge
open InnerProductSpace

private lemma regular_bound {h : ℂ → ℂ} {R : ℝ} {z : ℂ}
    (ha : AnalyticOnNhd ℂ h (closedBall 0 R))
    (hn : ∀ x ∈ closedBall (0 : ℂ) R, h x ≠ 0) (hz : ‖z‖ < R) :
    ‖logDeriv h z‖ ≤ 2 * R / (R - ‖z‖)^2 *
      circleAverage (fun x => |Real.log ‖h x‖|) 0 R := by
  have hp := (norm_nonneg z).trans_lt hz
  let u := fun x => Real.log ‖h x‖
  have hu : HarmonicOnNhd u (closedBall 0 R) :=
    fun x hx => (ha x hx).harmonicAt_log_norm (hn x hx)
  have hc : ContinuousOn u (sphere 0 R) :=
    fun x hx => (hu x (sphere_subset_closedBall hx)).1.continuousAt.continuousWithinAt
  have hi := hc.circleIntegrable hp.le
  have hi' := (Complex.continuous_ofReal.comp_continuousOn hc).circleIntegrable hp.le
  let H := fun w => circleAverage (fun x => herglotzRieszKernel 0 w x • (u x : ℂ)) 0 R
  have off : ∀ w ∈ ball (0 : ℂ) R, w ∉ sphere (0 : ℂ) |R| := by
    intro w hw
    rw [abs_of_pos hp]
    exact fun e => (mem_ball.mp hw).ne (mem_sphere.mp e)
  have hd (w) (hw : w ∈ ball (0 : ℂ) R) :
      HasDerivAt H (circleAverage (fun x => (2*x/(x-w)^2) • (u x : ℂ)) 0 R) w :=
    hasDerivAt_circleAverage_herglotzRieszKernel_smul hi' (off w hw)
  let q := h / (fun w => Complex.exp (H w))
  have hq (w) (hw : w ∈ ball (0 : ℂ) R) : ‖q w‖ = 1 := by
    have he : (H w).re = u w := (re_circleAverage_herglotzRieszKernel_smul hi (off w hw)).trans
      (hu.circleAverage_re_herglotzRieszKernel_smul hw)
    have hh := norm_pos_iff.mpr (hn w (ball_subset_closedBall hw))
    simp only [q, Pi.div_apply, norm_div, Complex.norm_exp, he, u, Real.exp_log hh, div_self hh.ne']
  have hb := mem_ball_zero_iff.mpr hz
  have ev := isOpen_ball.mem_nhds hb
  have eq : q =ᶠ[𝓝 z] fun _ => q z := by
    apply Complex.eventually_eq_of_isLocalMax_norm
    · filter_upwards [ev] with w hw
      exact (ha w (ball_subset_closedBall hw)).differentiableAt.div
        (hd w hw).cexp.differentiableAt (Complex.exp_ne_zero _)
    · filter_upwards [ev] with w hw
      exact le_of_eq ((hq w hw).trans (hq z hb).symm)
  have hzero : logDeriv q z = 0 := by rw [(logDeriv_congr_nhds eq).eq_of_nhds, logDeriv_const]; rfl
  unfold q at hzero
  rw [logDeriv_div (g := fun w => Complex.exp (H w)) z (hn z (ball_subset_closedBall hb)) (Complex.exp_ne_zero _)
    (ha z (ball_subset_closedBall hb)).differentiableAt (hd z hb).cexp.differentiableAt] at hzero
  rw [sub_eq_zero.mp hzero, logDeriv_apply, (hd z hb).cexp.deriv]
  simp only [mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]
  apply norm_circleAverage_le_circleAverage_norm.trans
  let A := 2 * R / (R - ‖z‖)^2
  change _ ≤ A • circleAverage (fun x => |u x|) 0 R
  rw [← circleAverage_fun_smul]
  have ne (x : ℂ) (hx : x ∈ sphere (0 : ℂ) R) : x - z ≠ 0 :=
    sub_ne_zero.mpr fun e => off z hb (by rw [abs_of_pos hp, ← e]; exact hx)
  apply circleAverage_mono
  · apply ContinuousOn.circleIntegrable hp.le
    exact ((continuousOn_const.mul continuousOn_id |>.div
      ((continuousOn_id.sub continuousOn_const).pow 2) (fun x hx => pow_ne_zero _ (ne x hx))).smul
        (Complex.continuous_ofReal.comp_continuousOn hc)).norm
  · exact (hc.abs.const_smul A).circleIntegrable hp.le
  intro x hx
  have ex : ‖x‖ = R := by simpa [mem_sphere, abs_of_pos hp] using hx
  have le : R - ‖z‖ ≤ ‖x-z‖ := ex ▸ norm_sub_norm_le x z
  simp only [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_ofNat,
    ex, smul_eq_mul, A]
  have : 0 < R - ‖z‖ := sub_pos.mpr hz
  gcongr

private lemma factor_bound {R : ℝ} {a z : ℂ} (ha : ‖a‖ < R) (hz : ‖z‖ < R)
    (hne : z ≠ a) :
    ‖logDeriv (canonicalFactor R a) z‖ ≤ 1 / ‖z-a‖ + 1 / (R-‖z‖) := by
  have hp := (norm_nonneg z).trans_lt hz
  have hr : (R : ℂ) ≠ 0 := ofReal_ne_zero.mpr hp.ne'
  let N := fun w : ℂ => (R : ℂ)^2 - conj a * w
  have low : R * (R-‖z‖) ≤ ‖N z‖ := by
    apply le_trans _ (norm_sub_norm_le _ _)
    rw [norm_pow, norm_real, Real.norm_eq_abs, abs_of_pos hp, norm_mul, norm_conj]
    nlinarith [mul_le_mul_of_nonneg_right ha.le (norm_nonneg z)]
  have pos := sub_pos.mpr hz
  have hn := norm_pos_iff.mp ((mul_pos hp pos).trans_le low)
  have dn : HasDerivAt N (-(conj a)) z := by
    simpa using (((hasDerivAt_id' z).const_mul (conj a)).const_sub ((R : ℂ)^2))
  have dd := (hasDerivAt_id' z).sub_const a
  change ‖logDeriv (N / fun w => (R : ℂ) * (w-a)) z‖ ≤ _
  rw [logDeriv_div (g := fun w => (R : ℂ) * (w-a)) z hn (mul_ne_zero hr (sub_ne_zero.mpr hne))
    dn.differentiableAt (dd.const_mul _).differentiableAt, logDeriv_const_mul z _ hr, add_comm]
  apply (norm_sub_le _ _).trans
  simp only [logDeriv_apply, dn.deriv, dd.deriv, norm_div, norm_neg, norm_conj, norm_one]
  exact add_le_add_left ((div_le_div_iff₀ (norm_pos_iff.mpr hn) pos).mpr
    (by rw [one_mul]; exact (mul_le_mul_of_nonneg_right ha.le pos.le).trans low)) _

private lemma avg_eq {F : Map} (hF : ScalarMeromorphicOn univ F) {R : ℝ} (hr : 1 ≤ R) :
    circleAverage (fun x => |Real.log ‖scalarFinitePart F x‖|) 0 R =
      proximity F R + proximity (meromorphicInv F) R := by
  have hm : MeromorphicOn (scalarFinitePart F) univ := scalar_meromorphicAt univ F hF
  have hi := (hm.inv.mono_set (subset_univ (sphere (0 : ℂ) |R|))).circleIntegrable_posLog_norm
  have he := (representatives (meromorphicInv F) _ (reciprocal F hF) R hr).2.1
  unfold proximity
  rw [he, ValueDistribution.proximity_top]
  refine Eq.trans ?_ (circleAverage_add (integrable F hF R).2 hi)
  congr 1
  ext x
  simp [Real.abs_log_eq_posLog_add_posLog_inv]

private lemma decompose {F : Map} (hF : NonzeroMap F) {R : ℝ} (hp : 0 < R)
    (hb : ∀ w : ℂ, ‖w‖ = R → F w ≠ sphereFinite 0 ∧ F w ≠ sphereInfty)
    {S : Finset ℂ} (hs : ∀ a, a ∈ S ↔ ‖a‖ < R ∧ (F a = sphereFinite 0 ∨ F a = sphereInfty)) :
    ∃ h : ℂ → ℂ, AnalyticOnNhd ℂ h (closedBall 0 R) ∧
      (∀ x ∈ closedBall (0 : ℂ) R, h x ≠ 0) ∧
      ∀ x ∈ closedBall (0 : ℂ) R, x ∉ S →
        scalarFinitePart F =ᶠ[𝓝 x]
          (∏ a ∈ S, canonicalFactor R a ^ (-(meromorphicOrderAt (scalarFinitePart F) a).untop₀)) * h := by
  let f := scalarFinitePart F
  have hm : MeromorphicOn f univ := scalar_meromorphicAt univ F hF.1
  have ht (x : ℂ) : meromorphicOrderAt f x ≠ ⊤ := by
    intro he
    obtain ⟨w,hw⟩ := hF.2
    exact hw ((scalar_eq_fill univ F hF.1 (mem_univ w)).trans (fill_of_order_top
      (hm.meromorphicOrderAt_eq_top_of_isPreconnected isPreconnected_univ
        (mem_univ x) (mem_univ w) he)))
  obtain ⟨h,D⟩ := (hm.mono_set (subset_univ (closedBall 0 R))).exists_canonicalDecomp
    (fun x => ht x)
  have reg (x : ℂ) (hx : x ∈ closedBall (0 : ℂ) R) (hsx : x ∉ S) :
      meromorphicOrderAt f x = 0 ∧ AnalyticAt ℂ f x := by
    have hn : F x ≠ sphereFinite 0 ∧ F x ≠ sphereInfty := by
      rcases (mem_closedBall_zero_iff.mp hx).eq_or_lt with e|e
      · exact hb x e
      · exact not_or.mp fun he => hsx ((hs x).mpr ⟨e,he⟩)
    have hz : F x = sphereFinite 0 ↔ 0 < meromorphicOrderAt f x := by
      simpa [f] using finite_iff hF.1 0 x
    exact ⟨le_antisymm (le_of_not_gt (mt hz.mpr hn.1))
      (le_of_not_gt (mt (pole_iff hF.1 x).mpr hn.2)),
      scalarMeromorphicOn_finite_analytic univ F hF.1 x trivial hn.2⟩
  let P := ∏ a ∈ S, canonicalFactor R a ^ (-(meromorphicOrderAt f a).untop₀)
  have he : f =ᶠ[codiscreteWithin (closedBall 0 R)] P * h := by
    have hd := D.eventuallyEq
    have hb' := hm.mono_set (subset_univ (ball (0 : ℂ) R))
    rw [finprod_eq_prod_of_mulSupport_subset _ (s := S)] at hd
    · have eq : (∏ a ∈ S, canonicalFactor R a ^ (-MeromorphicOn.divisor f (ball 0 R) a)) = P := by
        apply Finset.prod_congr rfl
        intro a ha
        rw [hb'.divisor_apply (mem_ball_zero_iff.mpr ((hs a).mp ha).1)]
      rw [eq] at hd
      exact hd
    · intro a ha
      by_contra hs'
      apply ha
      by_cases hba : a ∈ ball (0 : ℂ) R
      · simp [hb'.divisor_apply hba, (reg a (ball_subset_closedBall hba) hs').1]
      · simp [locallyFinsuppWithin.apply_eq_zero_of_notMem _ hba]
  have germ (x : ℂ) (hx : x ∈ closedBall (0 : ℂ) R) (hsx : x ∉ S) :
      meromorphicOrderAt h x = 0 ∧ f =ᶠ[𝓝 x] P * h := by
    have hn (a) (ha : a ∈ S) := canonicalFactor_ne_zero
      (mem_ball_zero_iff.mpr ((hs a).mp ha).1) hx (show x ≠ a from fun e => hsx (e.symm ▸ ha))
    have ap : AnalyticAt ℂ P x := by
      apply Finset.analyticAt_prod
      intro a ha
      exact (analyticOnNhd_canonicalFactor R a x
        (show x ≠ a from fun e => hsx (e.symm ▸ ha))).zpow (hn a ha)
    have np : P x ≠ 0 := by
      simp only [P, Finset.prod_apply, Pi.pow_apply]
      exact Finset.prod_ne_zero_iff.mpr fun a ha => zpow_ne_zero _ (hn a ha)
    have nf := D.meromorphicNFOn hx
    have e := (hm x trivial).eventuallyEq_nhdsNE_of_eventuallyEq_codiscreteWithin_preperfect
      (ap.meromorphicAt.mul nf.meromorphicAt) hx
      (by rw [← closure_ball 0 hp.ne']; exact isOpen_ball.perfect_closure.2) he
    have o := meromorphicOrderAt_congr e
    rw [meromorphicOrderAt_mul ap.meromorphicAt nf.meromorphicAt,
      ap.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr np, zero_add, (reg x hx hsx).1] at o
    have ah := nf.meromorphicOrderAt_nonneg_iff_analyticAt.mp o.le
    exact ⟨o.symm, ((reg x hx hsx).2.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
      (ap.mul ah).continuousAt).mp e⟩
  have ord (x) (hx : x ∈ closedBall (0 : ℂ) R) : meromorphicOrderAt h x = 0 := by
    by_cases hsx : x ∈ S
    · exact (D.meromorphicNFOn hx).meromorphicOrderAt_eq_zero_iff.mpr
        (D.ne_zero x (mem_ball_zero_iff.mpr ((hs x).mp hsx).1))
    exact (germ x hx hsx).1
  exact ⟨h, fun x hx => (D.meromorphicNFOn hx).meromorphicOrderAt_nonneg_iff_analyticAt.mp
    (ord x hx).symm.le, fun x hx => (D.meromorphicNFOn hx).meromorphicOrderAt_eq_zero_iff.mp
    (ord x hx), fun x hx hsx => (germ x hx hsx).2⟩

/-- The finite set used in the estimate exists also for nonzero constants. -/
lemma exists_divisor_finset {F : Map} (hF : NonzeroMap F) (R : ℝ) :
    ∃ S : Finset ℂ, ∀ a, a ∈ S ↔ ‖a‖ < R ∧ (F a = sphereFinite 0 ∨ F a = sphereInfty) := by
  have hz := (finiteFiber F (sphereFinite 0) (.inr ⟨hF, .inr rfl⟩)).2 R
  have hi := (finiteFiber F sphereInfty (.inr ⟨hF, .inl rfl⟩)).2 R
  have hs : {a : ℂ | ‖a‖ < R ∧ (F a = sphereFinite 0 ∨ F a = sphereInfty)}.Finite := by
    apply (hz.union hi).subset
    rintro a ⟨ha,h|h⟩
    · exact Or.inl ⟨ha.le,h⟩
    · exact Or.inr ⟨ha.le,h⟩
  exact ⟨hs.toFinset, fun _ => hs.mem_toFinset⟩

theorem logDerivativePointwise :
  ∀ (F : Map), NonzeroMap F → ∀ r R : ℝ, 1 ≤ r → r < R →
    (∀ w : ℂ, ‖w‖ = R → F w ≠ sphereFinite 0 ∧ F w ≠ sphereInfty) →
    ∀ S : Finset ℂ, (∀ a, a ∈ S ↔ ‖a‖ < R ∧ (F a = sphereFinite 0 ∨ F a = sphereInfty)) →
    ∀ z : ℂ, ‖z‖ = r → F z ≠ sphereFinite 0 → F z ≠ sphereInfty →
    ‖deriv (scalarFinitePart F) z / scalarFinitePart F z‖ ≤
      2 * R / (R - r)^2 * (proximity F R + proximity (meromorphicInv F) R) +
      ∑ a ∈ S, ((multiplicity F (sphereFinite 0) a + multiplicity F sphereInfty a : ℕ) : ℝ) *
        (1 / ‖z - a‖ + 1 / (R - r)) := by
  intro F hF r R hr hrR hb S hs z hz hz0 hzi
  have hp : 0 < R := lt_of_lt_of_le zero_lt_one (hr.trans hrR.le)
  have hzr := hz.trans_lt hrR
  have hzc := mem_closedBall_zero_iff.mpr hzr.le
  obtain ⟨h,ha,hn,he⟩ := decompose hF hp hb hs
  let n := fun a => -(meromorphicOrderAt (scalarFinitePart F) a).untop₀
  let p := fun a => canonicalFactor R a ^ n a
  have ballA (a) (hA : a ∈ S) := mem_ball_zero_iff.mpr ((hs a).mp hA).1
  have boundaryEq : circleAverage (fun x => |Real.log ‖h x‖|) 0 R =
      proximity F R + proximity (meromorphicInv F) R := by
    rw [← avg_eq hF.1 (hr.trans hrR.le)]
    apply circleAverage_congr_sphere
    intro x hx
    rw [abs_of_pos hp] at hx
    have ex : ‖x‖ = R := by simpa [mem_sphere] using hx
    have hxs : x ∉ S := fun e => ex.not_lt ((hs x).mp e).1
    have ep : ‖(∏ a ∈ S, p a) x‖ = 1 := by
      rw [Finset.prod_apply, norm_prod]
      apply Finset.prod_eq_one
      intro a hA
      simp [p, norm_zpow, norm_canonicalFactor_eval_circle_eq_one (ballA a hA) hx]
    have ef : scalarFinitePart F x = (∏ a ∈ S, p a) x * h x :=
      (he x (sphere_subset_closedBall hx) hxs).eq_of_nhds
    simp only [ef, norm_mul, ep, one_mul]
  have hreg := regular_bound ha hn hzr
  rw [boundaryEq, hz] at hreg
  have hzs : z ∉ S := fun e => ((hs z).mp e).2.elim hz0 hzi
  have hne (a) (hA : a ∈ S) : z ≠ a := fun e => hzs (e.symm ▸ hA)
  have cn (a) (hA : a ∈ S) := canonicalFactor_ne_zero (ballA a hA) hzc (hne a hA)
  have ca (a) (hA : a ∈ S) := analyticOnNhd_canonicalFactor R a z (hne a hA)
  have pn (a) (hA : a ∈ S) : p a z ≠ 0 := zpow_ne_zero _ (cn a hA)
  have pd (a) (hA : a ∈ S) : DifferentiableAt ℂ (p a) z :=
    ((ca a hA).zpow (n := n a) (cn a hA)).differentiableAt
  have np : (∏ a ∈ S, p a) z ≠ 0 := by
    rw [Finset.prod_apply]
    exact Finset.prod_ne_zero_iff.mpr pn
  change ‖logDeriv (scalarFinitePart F) z‖ ≤ _
  have eq : scalarFinitePart F =ᶠ[𝓝 z] (∏ a ∈ S, p a) * h := he z hzc hzs
  rw [(logDeriv_congr_nhds eq).eq_of_nhds, logDeriv_mul z np (hn z hzc)
    (DifferentiableAt.finsetProd pd) (ha z hzc).differentiableAt, logDeriv_prod pn pd, add_comm]
  apply (norm_add_le _ _).trans
  refine add_le_add hreg ((norm_sum_le _ _).trans (Finset.sum_le_sum ?_))
  intro a hA
  have em : |(n a : ℝ)| =
      ((multiplicity F (sphereFinite 0) a + multiplicity F sphereInfty a : ℕ) : ℝ) := by
    rw [multiplicity_finite hF.1, multiplicity_pole hF.1]
    simp only [n, sub_zero, Int.cast_neg, abs_neg]
    generalize (meromorphicOrderAt (scalarFinitePart F) a).untop₀ = k
    rcases le_total 0 k with hk | hk
    · simp [Int.toNat_eq_zero.mpr (neg_nonpos.mpr hk), abs_of_nonneg (show (0:ℝ) ≤ k by exact_mod_cast hk)]
      exact_mod_cast (Int.toNat_of_nonneg hk).symm
    · simp [Int.toNat_eq_zero.mpr hk, abs_of_nonpos (show (k:ℝ) ≤ 0 by exact_mod_cast hk)]
      exact_mod_cast (Int.toNat_of_nonneg (neg_nonneg.mpr hk)).symm
  change ‖logDeriv (fun w => canonicalFactor R a w ^ n a) z‖ ≤ _
  rw [logDeriv_fun_zpow (ca a hA).differentiableAt, norm_mul, Complex.norm_intCast, em, ← hz]
  exact mul_le_mul_of_nonneg_left (factor_bound ((hs a).mp hA).1 hzr (hne a hA)) (by positivity)

end FourVolumeAnalysis.Nevanlinna
