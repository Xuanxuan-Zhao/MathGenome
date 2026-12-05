import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Oscillation.RapidNonstationary
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.Ring

namespace AN06.Oscillation

open Complex Filter Function MeasureTheory Set
open scoped ContDiff Topology

private noncomputable def phaseFactor (φ : ℝ → ℝ) (lam t : ℝ) : ℂ :=
  Complex.exp ((↑(lam * φ t) : ℂ) * Complex.I)

private noncomputable def phaseQuotient (φ : ℝ → ℝ) (u : ℝ → ℂ) (t : ℝ) : ℂ :=
  u t * (↑(deriv φ t) : ℂ)⁻¹

private theorem contDiff_of_contDiffAt_on_tsupport {f : ℝ → ℂ}
    (hf : ∀ x ∈ tsupport f, ContDiffAt ℝ ∞ f x) : ContDiff ℝ ∞ f := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  by_cases hx : x ∈ tsupport f
  · exact hf x hx
  · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hx)

private theorem tsupport_phaseQuotient_subset (φ : ℝ → ℝ) (u : ℝ → ℂ) :
    tsupport (phaseQuotient φ u) ⊆ tsupport u := by
  exact tsupport_mul_subset_left (f := u) (g := fun t => (↑(deriv φ t) : ℂ)⁻¹)

private theorem contDiff_phaseQuotient {s : Set ℝ} (hs : IsOpen s)
    {φ : ℝ → ℝ} {u : ℝ → ℂ} (hφ : ContDiffOn ℝ ∞ φ s) (hu : ContDiff ℝ ∞ u)
    (h : tsupport u ⊆ {t ∈ s | deriv φ t ≠ 0}) :
    ContDiff ℝ ∞ (phaseQuotient φ u) := by
  have hd := (contDiffOn_infty_iff_deriv_of_isOpen hs).1 hφ |>.2
  refine contDiff_of_contDiffAt_on_tsupport fun x hx => ?_
  have hx' := h (tsupport_phaseQuotient_subset φ u hx)
  have hlocal := (hd x hx'.1).contDiffAt (hs.mem_nhds hx'.1)
  have hcast : ContDiffAt ℝ ∞ (fun t => (↑(deriv φ t) : ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x hlocal
  exact (hu.contDiffAt (x := x)).mul (hcast.fun_inv (Complex.ofReal_ne_zero.mpr hx'.2))

private theorem contDiff_phaseMul {s : Set ℝ} (hs : IsOpen s)
    {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ ∞ φ s) {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u)
    (hsu : tsupport u ⊆ s) (lam : ℝ) :
    ContDiff ℝ ∞ (fun t => phaseFactor φ lam t * u t) := by
  refine contDiff_of_contDiffAt_on_tsupport fun x hx => ?_
  have hxs := hsu (tsupport_mul_subset_right hx)
  have hlocal := (hφ x hxs).contDiffAt (hs.mem_nhds hxs)
  have hscaled : ContDiffAt ℝ ∞ (fun t => lam * φ t) x :=
    contDiffAt_const.mul hlocal
  have hcast : ContDiffAt ℝ ∞ (fun t => (↑(lam * φ t) : ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x hscaled
  exact (hcast.mul contDiffAt_const).cexp.mul hu.contDiffAt

/-- One integration by parts on the real line. The product being differentiated
is smooth and compactly supported because the quotient is locally zero off
the amplitude's support. -/
private theorem norm_integral_phaseMul_step {s : Set ℝ} (hs : IsOpen s)
    {φ : ℝ → ℝ} {u : ℝ → ℂ} (hφ : ContDiffOn ℝ ∞ φ s) (hu : ContDiff ℝ ∞ u)
    (hc : HasCompactSupport u) (h : tsupport u ⊆ {t ∈ s | deriv φ t ≠ 0})
    (lam : ℝ) :
    |lam| * ‖∫ t, phaseFactor φ lam t * u t‖ =
      ‖∫ t, phaseFactor φ lam t * deriv (phaseQuotient φ u) t‖ := by
  let q := phaseQuotient φ u
  let c : ℂ := (lam : ℂ) * Complex.I
  have hq : ContDiff ℝ ∞ q := contDiff_phaseQuotient hs hφ hu h
  have hsq : tsupport q ⊆ tsupport u := tsupport_phaseQuotient_subset φ u
  have hqc : HasCompactSupport q := hc.mono' ((subset_tsupport _).trans hsq)
  have hds : tsupport (deriv q) ⊆ tsupport u := tsupport_deriv_subset.trans hsq
  have hus : tsupport u ⊆ s := fun _ hx => (h hx).1
  have hprod := contDiff_phaseMul hs hφ hq (hsq.trans hus) lam
  have hdq : ContDiff ℝ ∞ (deriv q) := hq.deriv'
  have hiu : Integrable (fun t => phaseFactor φ lam t * u t) :=
    (contDiff_phaseMul hs hφ hu hus lam).continuous.integrable_of_hasCompactSupport
      (hc.mono (support_mul_subset_right _ _))
  have hidq : Integrable (fun t => phaseFactor φ lam t * deriv q t) :=
    (contDiff_phaseMul hs hφ hdq (hds.trans hus) lam).continuous.integrable_of_hasCompactSupport
      (hqc.deriv.mono (support_mul_subset_right _ _))
  have hiprod : Integrable (fun t => phaseFactor φ lam t * q t) :=
    hprod.continuous.integrable_of_hasCompactSupport (hqc.mono (support_mul_subset_right _ _))
  have hD (x : ℝ) : HasDerivAt (fun t => phaseFactor φ lam t * q t)
      (c * (phaseFactor φ lam x * u x) + phaseFactor φ lam x * deriv q x) x := by
    by_cases hx : x ∈ tsupport u
    · have hxs := h hx
      have hφ' := ((hφ x hxs.1).contDiffAt (hs.mem_nhds hxs.1)).differentiableAt (by simp)
      have hphase : HasDerivAt (phaseFactor φ lam)
          (phaseFactor φ lam x * ((↑(lam * deriv φ x) : ℂ) * Complex.I)) x :=
        (((hφ'.hasDerivAt.const_mul lam).ofReal_comp).mul_const Complex.I).cexp
      have hq' := (hq.differentiable (by simp) x).hasDerivAt
      have hcancel : (↑(deriv φ x) : ℂ) * q x = u x := by
        change (↑(deriv φ x) : ℂ) * (u x * (↑(deriv φ x) : ℂ)⁻¹) = u x
        rw [mul_left_comm, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hxs.2), mul_one]
      have hrearrange : c * (phaseFactor φ lam x * u x) =
          phaseFactor φ lam x * ((↑(lam * deriv φ x) : ℂ) * Complex.I) * q x := by
        rw [Complex.ofReal_mul, ← hcancel]
        simp only [c]
        ring
      rw [hrearrange]
      exact hphase.mul hq'
    · have hux := image_eq_zero_of_notMem_tsupport hx
      have hdqx := image_eq_zero_of_notMem_tsupport (fun hx' => hx (hds hx'))
      have heq : (fun t => phaseFactor φ lam t * q t) =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp
          (show x ∉ tsupport q from fun hx' => hx (hsq hx'))] with y hy
        simp [hy]
      simpa only [hux, hdqx, mul_zero, add_zero] using
        (hasDerivAt_const x (0 : ℂ)).congr_of_eventuallyEq heq
  have hzero := integral_eq_zero_of_hasDerivAt_of_integrable hD
    ((hiu.const_mul c).add hidq) hiprod
  rw [integral_add (hiu.const_mul c) hidq, integral_const_mul] at hzero
  have heq : c * (∫ t, phaseFactor φ lam t * u t) =
      -(∫ t, phaseFactor φ lam t * deriv q t) :=
    eq_neg_of_add_eq_zero_left hzero
  simpa only [norm_mul, norm_neg, c, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_I, mul_one] using congrArg norm heq

private theorem rapidNonstationary_mul_pow {s : Set ℝ} (hs : IsOpen s)
    {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ ∞ φ s) (N : ℕ) :
    ∀ (u : ℝ → ℂ), ContDiff ℝ ∞ u → HasCompactSupport u →
      tsupport u ⊆ {t ∈ s | deriv φ t ≠ 0} →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ lam : ℝ,
        |lam| ^ N * ‖∫ t, phaseFactor φ lam t * u t‖ ≤ C := by
  induction N with
  | zero =>
    intro u _ _ _
    refine ⟨∫ t, ‖u t‖, integral_nonneg (fun _ => norm_nonneg _), fun lam => ?_⟩
    rw [pow_zero, one_mul]
    calc
      ‖∫ t, phaseFactor φ lam t * u t‖ ≤ ∫ t, ‖phaseFactor φ lam t * u t‖ :=
        norm_integral_le_integral_norm _
      _ = ∫ t, ‖u t‖ := by
        simp only [norm_mul, phaseFactor, Complex.norm_exp_ofReal_mul_I, one_mul]
  | succ N ih =>
    intro u hu hc h
    have hq := contDiff_phaseQuotient hs hφ hu h
    have hsq := tsupport_phaseQuotient_subset φ u
    have hds := tsupport_deriv_subset.trans hsq
    obtain ⟨C, hC, hbound⟩ :=
      ih (deriv (phaseQuotient φ u)) hq.deriv' (hc.mono' ((subset_tsupport _).trans hds)) (hds.trans h)
    refine ⟨C, hC, fun lam => ?_⟩
    rw [pow_succ, mul_assoc, norm_integral_phaseMul_step hs hφ hu hc h lam]
    exact hbound lam

/-- Rapid decay for an amplitude supported in any open set on which the
phase is smooth. The real-line integral only uses phase values on the
compact support. -/
theorem rapidNonstationaryOn {s : Set ℝ} (hs : IsOpen s)
    {φ : ℝ → ℝ} {u : ℝ → ℂ} (hφ : ContDiffOn ℝ ∞ φ s)
    (hu : ContDiffOn ℝ ∞ u s) (hc : HasCompactSupport u)
    (h : tsupport u ⊆ {t ∈ s | deriv φ t ≠ 0}) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ lam : ℝ, lam ≠ 0 →
      ‖∫ t, Complex.exp ((↑(lam * φ t) : ℂ) * Complex.I) * u t‖ ≤ C / |lam| ^ N := by
  have hu' : ContDiff ℝ ∞ u := contDiff_of_contDiffAt_on_tsupport fun x hx =>
    (hu x (h hx).1).contDiffAt (hs.mem_nhds (h hx).1)
  obtain ⟨C, hC, hbound⟩ := rapidNonstationary_mul_pow hs hφ N u hu' hc h
  refine ⟨C, hC, fun lam hlam => (le_div_iff₀ (pow_pos (abs_pos.mpr hlam) N)).2 ?_⟩
  rw [mul_comm]
  exact hbound lam

/-- A compactly supported smooth amplitude away from critical points has
arbitrary polynomial decay in the frequency. -/
theorem rapidNonstationary : Specs.AN06.Oscillation.RapidNonstationary := by
  intro a b _ φ u hφ hu hc h N _
  obtain ⟨C, hC, hbound⟩ := rapidNonstationaryOn isOpen_Ioo hφ hu hc h N
  refine ⟨C, hC, fun lam hlam => ?_⟩
  rw [intervalIntegral.integral_eq_integral_of_support_subset]
  · exact hbound lam hlam
  · exact (support_mul_subset_right _ _).trans ((subset_tsupport _).trans fun x hx =>
      ⟨(h hx).1.1, (h hx).1.2.le⟩)

end AN06.Oscillation
