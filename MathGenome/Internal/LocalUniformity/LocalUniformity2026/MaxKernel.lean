import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.MaxKernel
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Euler
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.PhragmenLindelof

namespace LocalUniformity.MaxKernel

open Complex Set Filter Finset MeasureTheory
open MaxKernelSpec EulerSpec
open scoped Topology

private theorem vertical_re (c t : ℝ) : (vertical c t).re = c := by simp [vertical]

private theorem vertical_im (c t : ℝ) : (vertical c t).im = t := by simp [vertical]

private theorem abscissa_gt {L : ℝ} (hL : 0 < L) : 1 < abscissa L := by
  unfold abscissa
  linarith [show 0 < 1 / L by positivity]

private theorem one_bounded_one : OneBounded (1 : ArithmeticSequence) := by
  intro n hn
  simp

private theorem norm_dirichlet_le_zeta {f : ArithmeticSequence} (hf : OneBounded f)
    {s : ℂ} (hs : 1 < s.re) :
    ‖dirichletSeries f s‖ ≤ (riemannZeta (s.re : ℂ)).re := by
  have hsr : (s.re : ℂ) ∈ rightHalfPlane := by simpa [rightHalfPlane] using hs
  have hterm (n : ℕ) : ‖LSeries.term (1 : ArithmeticSequence) s n‖ =
      (LSeries.term (1 : ArithmeticSequence) (s.re : ℂ) n).re := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    rw [LSeries.norm_term_eq, ite_eq_right hn, LSeries.term_of_ne_zero hn]
    have hn' : 0 ≤ (n : ℝ) := by positivity
    simp only [Pi.one_apply, norm_one]
    rw [← ofReal_natCast, ← ofReal_cpow hn', ← ofReal_one, ← ofReal_div, ofReal_re]
  have hs₀ := (Euler.series_convergence f hf).2 s (by exact hs)
  have hs₁ := (Euler.series_convergence 1 one_bounded_one).2 (s.re : ℂ) hsr
  have hsum₁ : LSeriesSummable (1 : ArithmeticSequence) (s.re : ℂ) :=
    hs₁.of_norm
  rw [← LSeries_one_eq_riemannZeta (by simpa using hs)]
  change ‖∑' n, LSeries.term f s n‖ ≤ (∑' n, LSeries.term 1 (s.re : ℂ) n).re
  rw [Complex.re_tsum hsum₁]
  refine (norm_tsum_le_tsum_norm hs₀).trans (hs₀.tsum_le_tsum (fun n ↦ ?_) (Complex.reCLM.summable hsum₁))
  rw [← hterm]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · exact LSeries.norm_term_le s (by simpa using hf n (Nat.pos_of_ne_zero hn))

private theorem zeta_real_bounds {c : ℝ} (hc : 1 < c) :
    1 / (c - 1) ≤ (riemannZeta (c : ℂ)).re ∧
      ‖riemannZeta (c : ℂ)‖ ≤ 1 + 1 / (c - 1) := by
  let g : ℝ → ℝ := fun x ↦ x ^ (-c)
  have hanti : AntitoneOn g (Ici (↑(1 : ℕ) : ℝ)) := by
    intro a ha b hb hab
    exact Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le (by simpa using ha))
      hab (by linarith)
  have hnonneg : ∀ x ∈ Ioi (↑(1 : ℕ) : ℝ), 0 ≤ g x := by
    intro x hx
    exact Real.rpow_nonneg (by linarith [show (1 : ℝ) < x from by simpa using hx]) _
  have hrep : (riemannZeta (c : ℂ)).re = ∑' n : ℕ, g (n + 1 : ℕ) := by
    have hc' : 1 < (c : ℂ).re := by simpa using hc
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hc']
    rw [Complex.re_tsum]
    · apply tsum_congr
      intro n
      have h : 0 ≤ (n : ℝ) + 1 := by positivity
      simp only [g, Nat.cast_add, Nat.cast_one, ← ofReal_natCast, ← ofReal_one,
        ← ofReal_add, ← ofReal_cpow h, ← ofReal_div, ofReal_re, one_div, Real.rpow_neg h]
    · simpa using (summable_nat_add_iff 1).2 (Complex.summable_one_div_nat_cpow.mpr hc')
  have hi : IntegrableOn g (Ioi (↑(1 : ℕ) : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) (by positivity)
  have hs : Summable (fun n : ℕ ↦ g (n : ℝ)) :=
    hanti.summable_of_integrableOn_Ioi hi hnonneg
  have hint : ∫ x in Ioi (↑(1 : ℕ) : ℝ), g x = 1 / (c - 1) := by
    rw [show (↑(1 : ℕ) : ℝ) = 1 by norm_num, show g = fun x ↦ x ^ (-c) from rfl,
      integral_Ioi_rpow_of_lt (by linarith) zero_lt_one, Real.one_rpow, neg_div,
      ← div_neg]
    ring_nf
  have hnorm : ‖riemannZeta (c : ℂ)‖ = (riemannZeta (c : ℂ)).re := by
    nth_rw 1 [← re_add_im (riemannZeta (c : ℂ))]
    simp [riemannZeta_im_eq_zero_of_one_lt hc, abs_of_pos (riemannZeta_re_pos_of_one_lt hc)]
  rw [hnorm, hrep, ← hint]
  constructor
  · exact hanti.integral_le_tsum_comp_add 1 hs hnonneg
  · have htail := hanti.tsum_comp_add_le_integral 1 hi hnonneg
    have hshift := ((summable_nat_add_iff 1).2 hs).tsum_eq_zero_add
    have heq : (∑' n : ℕ, g (n + 1 : ℕ)) =
        g 1 + ∑' n : ℕ, g (n + 1 + 1 : ℕ) := by
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hshift
    rw [heq, show g 1 = 1 by simp [g]]
    gcongr

theorem zeta_real : zetaRealStatement := by
  refine ⟨1, 2, by norm_num, by norm_num, fun L hL ↦ ?_⟩
  have hL₀ : 0 < L := by linarith
  have h := zeta_real_bounds (abscissa_gt hL₀)
  have he : 1 / (abscissa L - 1) = L := by unfold abscissa; ring_nf; simp
  rw [he] at h
  constructor <;> linarith [h.1, h.2]

private theorem dirichlet_differentiable (f : ArithmeticSequence) (hf : OneBounded f) :
    DifferentiableOn ℂ (dirichletSeries f) rightHalfPlane := by
  have h : LSeries.abscissaOfAbsConv f ≤ (1 : EReal) := by
    apply LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
    intro s hs
    exact ((Euler.series_convergence f hf).2 s (by exact hs)).of_norm
  exact (LSeries_differentiableOn f).mono fun s hs ↦
    h.trans_lt (by exact_mod_cast (show 1 < s.re from hs))

theorem maximizer_exists : maximizerExistsStatement := by
  intro f L hf hL
  have hL₀ : 0 < L := by linarith
  have hcont : Continuous fun t ↦ ‖dirichletSeries f (vertical (abscissa L) t)‖ := by
    refine continuousOn_univ.mp ?_
    apply ContinuousOn.norm
    refine (dirichlet_differentiable f hf).continuousOn.comp ?_ ?_
    · unfold vertical
      fun_prop
    · intro t _
      simpa [rightHalfPlane, vertical_re] using abscissa_gt hL₀
  obtain ⟨β, hβ, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (s := Icc (-L) L) ⟨0, by constructor <;> linarith⟩ hcont.continuousOn
  exact ⟨β, abs_le.mpr hβ, fun t ht ↦ hmax (abs_le.mp ht)⟩

private theorem norm_difference_le {f : ArithmeticSequence} (hf : OneBounded f)
    {L w β u t : ℝ} (hL : 2 ≤ L) (hw : 1 ≤ w) (hu : 0 ≤ u) :
    ‖difference f L w β u t‖ ≤ 4 * L := by
  have hc : 1 < abscissa L := abscissa_gt (by linarith)
  have hs : 1 < (vertical (abscissa L + u) t).re := by rw [vertical_re]; linarith
  have hz := (zeta_real_bounds (show 1 < abscissa L + u by linarith)).2
  have hinv : 1 / (abscissa L + u - 1) ≤ L := by
    have he : abscissa L + u - 1 = 1 / L + u := by unfold abscissa; ring
    rw [he, div_le_iff₀ (by positivity)]
    have hLn : L ≠ 0 := by linarith
    rw [mul_add, mul_one_div_cancel hLn]
    nlinarith
  have hF := norm_dirichlet_le_zeta hf hs
  rw [vertical_re] at hF
  have hF' : ‖dirichletSeries f (vertical (abscissa L + u) t)‖ ≤ 2 * L :=
    hF.trans ((Complex.re_le_norm _).trans (hz.trans (by linarith)))
  have hw' : ‖(w : ℂ) ^ vertical (-u) (β - t)‖ ≤ 1 := by
    rw [norm_cpow_eq_rpow_re_of_pos (by linarith), vertical_re]
    exact Real.rpow_le_one_of_one_le_of_nonpos hw (by linarith)
  have hv : ‖(1 : ℂ) - (w : ℂ) ^ vertical (-u) (β - t)‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
  rw [difference, norm_mul]
  calc
    _ ≤ (2 * L) * 2 := mul_le_mul hF' hv (norm_nonneg _) (by linarith)
    _ = 4 * L := by ring

theorem exterior : exteriorStatement := by
  refine ⟨8, by norm_num, fun f L w β u t hf _ _ hL hw _ hu ht ↦ ?_⟩
  have hnorm : |t| ≤ ‖vertical (abscissa L + u) t‖ := by
    simpa only [vertical_im] using Complex.abs_im_le_norm (vertical (abscissa L + u) t)
  rw [norm_div, div_le_iff₀ (show 0 < ‖vertical (abscissa L + u) t‖ by linarith)]
  exact (norm_difference_le hf hL hw.1 hu.le).trans (by linarith)

/-- The inequality follows by squaring the norm and completing a square. -/
private theorem unit_phase_norm (z : ℂ) (hz : ‖z‖ = 1) :
    ‖1 + z‖ ≤ (3 + z.re) / 2 := by
  have hsq : ‖1 + z‖ ^ 2 = 2 + 2 * z.re := by
    rw [Complex.sq_norm, Complex.normSq_add, ← Complex.sq_norm z, hz]
    simp
    ring
  nlinarith [sq_nonneg (‖1 + z‖ - 2)]

private theorem phase_sub (a t b : ℝ) :
    exp ((a * t : ℝ) * I) =
      exp ((a * b : ℝ) * I) * exp ((a * (t - b) : ℝ) * I) := by
  rw [← exp_add]
  congr 1
  push_cast
  ring

private theorem phase_norm (a : ℝ) : ‖exp ((a : ℂ) * I)‖ = 1 := by
  simp [norm_exp, mul_re]

private theorem realPart_pair_bound {z : ℂ} {W a t b : ℝ} (hz : ‖z‖ ≤ W) :
    ((z * exp ((a * t : ℝ) * I)).re + (z * exp ((a * b : ℝ) * I)).re) / 2 ≤
      (3 * W + W * (exp ((a * (t - b) : ℝ) * I)).re) / 4 := by
  have h := unit_phase_norm (exp ((a * (t - b) : ℝ) * I)) (phase_norm _)
  have hW : 0 ≤ W := (norm_nonneg z).trans hz
  have he :
      z * exp ((a * t : ℝ) * I) + z * exp ((a * b : ℝ) * I) =
        (z * exp ((a * b : ℝ) * I)) * (1 + exp ((a * (t - b) : ℝ) * I)) := by
    rw [phase_sub a t b]
    ring
  have hsum := re_le_norm (z * exp ((a * t : ℝ) * I) + z * exp ((a * b : ℝ) * I))
  rw [he, norm_mul, norm_mul, phase_norm, mul_one, ← he, add_re] at hsum
  have hh := mul_le_mul hz h (norm_nonneg _) hW
  linarith

private theorem one_multiplicative : CompletelyMultiplicative (1 : ArithmeticSequence) := by
  intro m n hm hn
  simp

open private logCoeff eulerLog_eq from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Euler

private theorem term_vertical {f : ArithmeticSequence} {n : ℕ} (hn : n ≠ 0) (c t : ℝ) :
    LSeries.term f (vertical c t) n =
      LSeries.term f (c : ℂ) n * exp ((-Real.log (n : ℝ) * t : ℝ) * I) := by
  rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn]
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have hp : 0 ≤ (n : ℝ) := by positivity
  rw [vertical, cpow_add _ _ hn', cpow_def_of_ne_zero hn' ((t : ℂ) * I),
    ← ofReal_natCast, ← ofReal_log hp]
  rw [div_mul_eq_div_div, div_eq_mul_inv _ (exp _), ← exp_neg]
  push_cast
  ring_nf

private theorem logCoeff_real_weight (f : ArithmeticSequence) (hf : OneBounded f)
    (c : ℝ) (n : ℕ) :
    ‖LSeries.term (logCoeff f) (c : ℂ) n‖ ≤
      (LSeries.term (logCoeff 1) (c : ℂ) n).re ∧
    LSeries.term (logCoeff 1) (c : ℂ) n =
      ((LSeries.term (logCoeff 1) (c : ℂ) n).re : ℂ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hn' : 0 ≤ (n : ℝ) := by positivity
  have hl : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero hn)
  let a := (ArithmeticFunction.vonMangoldt n : ℝ) / Real.log (n : ℝ) / (n : ℝ) ^ c
  have ha : 0 ≤ a := div_nonneg
    (div_nonneg ArithmeticFunction.vonMangoldt_nonneg hl) (Real.rpow_nonneg hn' _)
  have he (g : ArithmeticSequence) :
      LSeries.term (logCoeff g) (c : ℂ) n = g n * (a : ℂ) := by
    rw [LSeries.term_of_ne_zero hn, logCoeff, mangoldtTwist]
    push_cast [a, ofReal_cpow hn']
    rw [mul_div_assoc, mul_div_assoc]
  rw [he, he, Pi.one_apply, one_mul, ofReal_re, norm_mul, Complex.norm_of_nonneg ha]
  exact ⟨mul_le_of_le_one_left ha (hf n (Nat.pos_of_ne_zero hn)), rfl⟩

private theorem logCoeff_pair {f : ArithmeticSequence} (hf : OneBounded f)
    (c t b : ℝ) (n : ℕ) :
    ((LSeries.term (logCoeff f) (vertical c t) n).re +
      (LSeries.term (logCoeff f) (vertical c b) n).re) / 2 ≤
      (3 * (LSeries.term (logCoeff 1) (c : ℂ) n).re +
        (LSeries.term (logCoeff 1) (vertical c (t - b)) n).re) / 4 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [term_vertical hn, term_vertical hn, term_vertical hn,
    (logCoeff_real_weight f hf c n).2, re_ofReal_mul]
  exact realPart_pair_bound (logCoeff_real_weight f hf c n).1

open private logCoeff_bounded from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Euler

private theorem log_pair_bound {f : ArithmeticSequence} (hf : OneBounded f)
    (hm : CompletelyMultiplicative f) (h1 : f 1 = 1) {c : ℝ} (hc : 1 < c) (t b : ℝ) :
    (Real.log ‖dirichletSeries f (vertical c t)‖ +
      Real.log ‖dirichletSeries f (vertical c b)‖) / 2 ≤
      (3 * Real.log ‖riemannZeta (c : ℂ)‖ +
        Real.log ‖riemannZeta (vertical c (t - b))‖) / 4 := by
  have log_norm (g : ArithmeticSequence) (hg : OneBounded g) (hgm : CompletelyMultiplicative g)
      (hg1 : g 1 = 1) {s : ℂ} (hs : 1 < s.re) :
      Real.log ‖dirichletSeries g s‖ = (∑' n, LSeries.term (logCoeff g) s n).re := by
    have h := ((Euler.euler_logarithm g hg hgm hg1).2.2 s (by exact hs)).2
    rw [← h, norm_exp, Real.log_exp]
    change (Euler.eulerLogarithm g s).re = _
    rw [eulerLog_eq hgm hg1]
    rfl
  have vgt (t' : ℝ) : 1 < (vertical c t').re := by simpa [vertical_re] using hc
  have cgt : 1 < (c : ℂ).re := by simpa
  rw [← LSeries_one_eq_riemannZeta cgt, ← LSeries_one_eq_riemannZeta (vgt (t - b))]
  change (_ + _) / 2 ≤ (3 * Real.log ‖dirichletSeries 1 (c : ℂ)‖ +
    Real.log ‖dirichletSeries 1 (vertical c (t - b))‖) / 4
  rw [log_norm f hf hm h1 (vgt t), log_norm f hf hm h1 (vgt b),
    log_norm 1 one_bounded_one one_multiplicative rfl cgt,
    log_norm 1 one_bounded_one one_multiplicative rfl (vgt (t - b))]
  have sum_re (g : ArithmeticSequence) (hg : OneBounded g) {s : ℂ} (hs : 1 < s.re) :
      Summable (fun n ↦ (LSeries.term (logCoeff g) s n).re) :=
    Complex.reCLM.summable (((Euler.series_convergence _ (logCoeff_bounded hg)).2 s hs).of_norm)
  have eq_re (g : ArithmeticSequence) (hg : OneBounded g) {s : ℂ} (hs : 1 < s.re) :
      (∑' n, LSeries.term (logCoeff g) s n).re =
        ∑' n, (LSeries.term (logCoeff g) s n).re :=
    Complex.re_tsum (((Euler.series_convergence _ (logCoeff_bounded hg)).2 s hs).of_norm)
  rw [eq_re f hf (vgt t), eq_re f hf (vgt b),
    eq_re 1 one_bounded_one cgt, eq_re 1 one_bounded_one (vgt (t - b))]
  have hst := sum_re f hf (vgt t)
  have hsb := sum_re f hf (vgt b)
  have hsc := sum_re 1 one_bounded_one cgt
  have hsbt := sum_re 1 one_bounded_one (vgt (t - b))
  simpa only [tsum_div_const, hst.tsum_add hsb, (hsc.mul_left 3).tsum_add hsbt, tsum_mul_left] using
    ((hst.add hsb).div_const 2).tsum_le_tsum (logCoeff_pair hf c t b)
      (((hsc.mul_left 3).add hsbt).div_const 4)

theorem comparison : comparisonStatement := by
  intro f L β t hf hm h1 hL hβ ht
  have hc := abscissa_gt (show 0 < L by linarith)
  have hlog := log_pair_bound hf hm h1 hc t β
  have hpos (v : ℝ) : 0 < ‖dirichletSeries f (vertical (abscissa L) v)‖ := by
    rw [← ((Euler.euler_logarithm f hf hm h1).2.2 _ (by simpa [rightHalfPlane, vertical_re])).2,
      norm_exp]
    exact Real.exp_pos _
  have hmax := Real.strictMonoOn_log.monotoneOn (hpos t) (hpos β) (hβ.2 t ht)
  have hz₀ : 0 < ‖riemannZeta (abscissa L : ℂ)‖ :=
    norm_pos_iff.mpr (riemannZeta_ne_zero_of_one_lt_re (by simpa))
  have hz₁ : 0 < ‖riemannZeta (vertical (abscissa L) (t - β))‖ :=
    norm_pos_iff.mpr (riemannZeta_ne_zero_of_one_lt_re (by simpa [vertical_re]))
  rw [Real.rpow_def_of_pos hz₀, Real.rpow_def_of_pos hz₁, ← Real.exp_add,
    ← Real.exp_log (hpos t)]
  apply Real.exp_le_exp.mpr
  linarith

/-- Partial summation of the tail, whose counting function is the floor minus `M`. -/
private theorem zeta_split (s : ℂ) (hs : 1 < s.re) (M : ℕ) (hM : 1 ≤ M) :
    riemannZeta s = (∑ n ∈ range (M + 1), LSeries.term 1 s n) +
      s * ∫ x in Ioi (M : ℝ), ((⌊x⌋₊ : ℂ) - M) * (x : ℂ) ^ (-(s + 1)) := by
  let g : ArithmeticSequence := fun n ↦ if M < n then 1 else 0
  have hg (n : ℕ) : (∑ k ∈ Finset.Icc 1 n, g k) = ((n - M : ℕ) : ℂ) := by
    have hfilter :
        (Finset.Icc 1 n).filter (fun k ↦ M < k) = Finset.Icc (M + 1) n := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    simp only [g, ← Finset.sum_filter, hfilter, Finset.sum_const, nsmul_one,
      Nat.card_Icc, Nat.add_sub_add_right]
  have hO : (fun n ↦ ∑ k ∈ Finset.Icc 1 n, g k) =O[atTop] fun n ↦ (n : ℝ) ^ (1 : ℝ) := by
    apply Asymptotics.isBigO_of_le
    intro n
    rw [hg, Real.rpow_one, Complex.norm_natCast, Real.norm_natCast]
    exact_mod_cast Nat.sub_le n M
  have hgs : LSeriesSummable g s :=
    ((Euler.series_convergence _ (by intro n hn; by_cases h : M < n <;> simp [g, h])).2 s hs).of_norm
  have hrep := LSeries_eq_mul_integral g zero_le_one hs hgs hO
  rw [← LSeries_one_eq_riemannZeta hs]
  change _ = _ + _
  rw [LSeries, ← (LSeriesSummable_one_iff.mpr hs).sum_add_tsum_compl (s := range (M + 1))]
  congr 1
  have hcompl : (∑' n : ↑((range (M + 1) : Finset ℕ)ᶜ : Set ℕ), LSeries.term 1 s n) =
      LSeries g s := by
    rw [LSeries, _root_.tsum_subtype]
    apply tsum_congr
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    rw [LSeries.term_of_ne_zero hn]
    by_cases h : M < n
    · simp [LSeries.term_of_ne_zero hn, g, h, Set.indicator_of_mem]
    · simp [g, h, Set.indicator_of_notMem]
  rw [hcompl, hrep]
  congr 1
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : (M : ℝ) < x
  · have h1x : (1 : ℝ) < x := (by exact_mod_cast hM : (1 : ℝ) ≤ M).trans_lt hx
    have hfloor : M ≤ ⌊x⌋₊ := Nat.le_floor hx.le
    simp [Set.indicator_of_mem, hx, h1x, hg, Nat.cast_sub hfloor]
  · have ht : ⌊x⌋₊ ≤ M := Nat.floor_le_of_le (le_of_not_gt hx)
    by_cases h1x : (1 : ℝ) < x
    · simp [Set.indicator_of_mem, Set.indicator_of_notMem, hx, h1x, hg, Nat.sub_eq_zero_of_le ht]
    · simp [Set.indicator_of_notMem, hx, h1x]

/-- The floor differs from the continuous counting function by at most one. -/
private theorem zeta_error (s : ℂ) (hs : 1 < s.re) (M : ℕ) (hM : 1 ≤ M) :
    ‖riemannZeta s - (∑ n ∈ range (M + 1), LSeries.term 1 s n) -
        (M : ℂ) ^ (1 - s) / (s - 1)‖ ≤
      ‖s‖ * ((M : ℝ) ^ (-s.re) / s.re) := by
  have hM₀ : 0 < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hnexp : (-(s + 1)).re < -1 := by simp; linarith
  have hsexp : (-s).re < -1 := by simp; linarith
  let K : ℝ → ℂ := fun x ↦ (x : ℂ) ^ (-(s + 1))
  have hK : IntegrableOn K (Ioi (M : ℝ)) := integrableOn_Ioi_cpow_of_lt hnexp hM₀
  have hmain_eq (x : ℝ) (hx : x ∈ Ioi (M : ℝ)) :
      (x : ℂ) * K x = (x : ℂ) ^ (-s) := by
    have hx₀ := hM₀.trans hx
    change (x : ℂ) * (x : ℂ) ^ (-(s + 1)) = _
    conv_lhs => arg 1; rw [← cpow_one (x : ℂ)]
    rw [← cpow_add _ _ (ofReal_ne_zero.mpr hx₀.ne')]
    congr 1
    ring
  have hmx : IntegrableOn (fun x : ℝ ↦ (x : ℂ) * K x) (Ioi (M : ℝ)) :=
    (integrableOn_Ioi_cpow_of_lt hsexp hM₀).congr_fun
      (fun x hx ↦ (hmain_eq x hx).symm) measurableSet_Ioi
  have hmain : s * (∫ x in Ioi (M : ℝ), ((x : ℂ) - M) * K x) =
      (M : ℂ) ^ (1 - s) / (s - 1) := by
    simp_rw [sub_mul]
    rw [integral_sub hmx (hK.const_mul _),
      setIntegral_congr_fun measurableSet_Ioi hmain_eq, integral_const_mul]
    show s * ((∫ x in Ioi (M : ℝ), (x : ℂ) ^ (-s)) -
      M * (∫ x in Ioi (M : ℝ), (x : ℂ) ^ (-(s + 1)))) = _
    rw [integral_Ioi_cpow_of_lt hsexp hM₀, integral_Ioi_cpow_of_lt hnexp hM₀]
    simp only [neg_add, neg_add_cancel_right, ofReal_natCast]
    rw [add_comm (-s) 1]
    have hMc : (M : ℂ) ≠ 0 := ofReal_ne_zero.mpr hM₀.ne'
    have hpow : (M : ℂ) * (M : ℂ) ^ (-s) = (M : ℂ) ^ (1 - s) := by
      conv_lhs => arg 1; rw [← cpow_one (M : ℂ)]
      rw [← cpow_add _ _ hMc, sub_eq_add_neg]
    have hs0 : s ≠ 0 := ne_zero_of_one_lt_re hs
    have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr (by intro h; simp [h] at hs)
    rw [← mul_div_assoc, mul_neg, hpow, ← sub_eq_add_neg]
    have hden : 1 - s ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hs1))
    field_simp [hs0, hs1, hden]
    ring
  let E : ℝ → ℂ := fun x ↦ ((⌊x⌋₊ : ℂ) - x) * K x
  have hE_norm (x : ℝ) (hx : x ∈ Ioi (M : ℝ)) : ‖E x‖ ≤ ‖K x‖ := by
    have hx₀ := hM₀.trans hx
    have hlo := Nat.floor_le hx₀.le
    have hhi := Nat.lt_floor_add_one x
    dsimp only [E]
    rw [norm_mul, ← ofReal_natCast, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩)
  have hEm : AEStronglyMeasurable E (volume.restrict (Ioi (M : ℝ))) := by
    have hfloor : Measurable fun x : ℝ ↦ (⌊x⌋₊ : ℂ) :=
      (measurable_of_countable (fun n : ℕ ↦ (n : ℂ))).comp Nat.measurable_floor
    exact ((hfloor.sub Complex.continuous_ofReal.measurable).aestronglyMeasurable).mul
      hK.aestronglyMeasurable
  have hE : IntegrableOn E (Ioi (M : ℝ)) :=
    hK.norm.mono' hEm (ae_restrict_mem measurableSet_Ioi |>.mono hE_norm)
  have hsplit (x : ℝ) : ((⌊x⌋₊ : ℂ) - M) * K x = ((x : ℂ) - M) * K x + E x := by
    unfold E
    ring
  have hmain_int : IntegrableOn (fun x : ℝ ↦ ((x : ℂ) - M) * K x) (Ioi (M : ℝ)) := by
    have h := hmx.sub (hK.const_mul (M : ℂ))
    change IntegrableOn (fun x : ℝ ↦ (x : ℂ) * K x - M * K x) _ at h
    simpa only [sub_mul] using h
  rw [zeta_split s hs M hM, add_sub_cancel_left]
  change ‖s * (∫ x in Ioi (M : ℝ), ((⌊x⌋₊ : ℂ) - M) * K x) -
    (M : ℂ) ^ (1 - s) / (s - 1)‖ ≤ _
  simp_rw [hsplit]
  rw [integral_add hmain_int hE, mul_add, hmain, add_sub_cancel_left, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine (norm_integral_le_integral_norm _).trans ?_
  have heq : ∫ x in Ioi (M : ℝ), ‖K x‖ = (M : ℝ) ^ (-s.re) / s.re := by
    rw [setIntegral_congr_fun measurableSet_Ioi
      (fun (x : ℝ) (hx : x ∈ Ioi (M : ℝ)) ↦
        norm_cpow_eq_rpow_re_of_pos (hM₀.trans hx) (-(s + 1))),
      integral_Ioi_rpow_of_lt hnexp hM₀]
    simp [neg_re, add_re]
  rw [← heq]
  exact setIntegral_mono_on hE.norm hK.norm measurableSet_Ioi hE_norm

private theorem norm_zeta_prefix {s : ℂ} (hs : 1 < s.re) {M : ℕ} (hM : 1 ≤ M) :
    ‖∑ n ∈ range (M + 1), LSeries.term 1 s n‖ ≤ 1 + Real.log M := by
  rw [Nat.range_succ_eq_Icc_zero, ← insert_Icc_add_one_left_eq_Icc (show 0 ≤ M by omega),
    sum_insert (by simp)]
  simp only [zero_add, LSeries.term_zero]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans (Finset.sum_le_sum (fun n hn ↦ ?_))
    (show (∑ n ∈ Finset.Icc 1 M, (n : ℝ)⁻¹) ≤ 1 + Real.log M by
      simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
        using harmonic_le_one_add_log M)
  have hn₀ : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
  rw [LSeries.norm_term_eq, ite_eq_right hn₀, Pi.one_apply, norm_one, one_div]
  exact inv_anti₀ (by positivity) (by simpa using Real.rpow_le_rpow_of_exponent_le hn₁ hs.le)

theorem zeta_vertical : zetaVerticalStatement := by
  refine ⟨5, by norm_num, fun L v hL ↦ ?_⟩
  have hL₀ : 0 < L := by linarith
  let c := abscissa L
  let s := vertical c v
  let M := ⌊2 + |v|⌋₊
  have hc : 1 < c := abscissa_gt hL₀
  have hc₂ : c ≤ 2 := by
    unfold c abscissa
    have := (div_le_one hL₀).mpr (show 1 ≤ L by linarith)
    linarith
  have hs : 1 < s.re := by change 1 < (vertical c v).re; rwa [vertical_re]
  have hsr : s.re = c := vertical_re _ _
  have hMv₁ : 1 + |v| ≤ (M : ℝ) := by
    have ht := Nat.lt_floor_add_one (2 + |v|)
    dsimp [M]
    linarith
  have hMv₂ : (M : ℝ) ≤ 2 + |v| := Nat.floor_le (by positivity)
  have hM₁ : 1 ≤ M := by exact_mod_cast (show (1 : ℝ) ≤ M by linarith [abs_nonneg v])
  have hM₀ : 0 < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hnorms : ‖s‖ ≤ 2 * M := by
    change ‖(c : ℂ) + (v : ℂ) * I‖ ≤ _
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_I, mul_one, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (by linarith : 0 < c)]
    linarith [abs_nonneg v]
  have herror := zeta_error s hs M hM₁
  have herror' : ‖s‖ * ((M : ℝ) ^ (-s.re) / s.re) ≤ 2 := by
    have hpow : (M : ℝ) ^ (-s.re) ≤ (M : ℝ)⁻¹ :=
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hM₁)
        (show -s.re ≤ -1 by linarith)).trans_eq (Real.rpow_neg_one _)
    have hdiv : (M : ℝ) ^ (-s.re) / s.re ≤ (M : ℝ)⁻¹ := by
      rw [div_le_iff₀ (by linarith : 0 < s.re)]
      exact hpow.trans (le_mul_of_one_le_right (by positivity) (by linarith))
    calc
      _ ≤ (2 * (M : ℝ)) * (M : ℝ)⁻¹ := mul_le_mul hnorms hdiv (by positivity) (by positivity)
      _ = 2 := by rw [mul_assoc, mul_inv_cancel₀ hM₀.ne', mul_one]
  have hre : (s - 1).re = 1 / L := by simp [s, c, abscissa, vertical_re]
  have him : (s - 1).im = v := by simp [s, vertical_im]
  have hden : 1 / L + |v| ≤ 2 * ‖s - 1‖ := by
    have h₁ := Complex.re_le_norm (s - 1)
    have h₂ := Complex.abs_im_le_norm (s - 1)
    rw [hre] at h₁
    rw [him] at h₂
    linarith
  have h1v : 0 < 1 / L + |v| := by positivity
  have hpole : ‖(M : ℂ) ^ (1 - s) / (s - 1)‖ ≤ 2 * (L / (1 + L * |v|)) := by
    have hbound : ‖(M : ℂ) ^ (1 - s)‖ ≤ 1 := by
      rw [← ofReal_natCast, norm_cpow_eq_rpow_re_of_pos hM₀, sub_re, one_re]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hM₁) (by linarith)
    have he : 2 / (1 / L + |v|) = 2 * (L / (1 + L * |v|)) := by
      field_simp
    rw [norm_div, ← he, div_le_div_iff₀ (by linarith : 0 < ‖s - 1‖) h1v]
    exact (mul_le_of_le_one_left h1v.le hbound).trans hden
  have hprefix := norm_zeta_prefix hs hM₁
  have hlog : Real.log (M : ℝ) ≤ Real.log (3 + |v|) :=
    Real.log_le_log hM₀ (by linarith)
  have hlog₀ : (3 : ℝ) / 4 ≤ Real.log (3 + |v|) := by
    have h2 := Real.one_sub_inv_le_log_of_pos (show 0 < (3 : ℝ) / 2 by norm_num)
    have h3 := Real.one_sub_inv_le_log_of_pos (show 0 < (2 : ℝ) by norm_num)
    have hh := Real.log_le_log (show 0 < (3 : ℝ) by norm_num)
      (show (3 : ℝ) ≤ 3 + |v| by linarith [abs_nonneg v])
    rw [show (3 : ℝ) = (3 / 2) * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)] at hh
    norm_num at h2 h3
    linarith
  have hn := norm_le_insert' (riemannZeta s)
    ((∑ n ∈ range (M + 1), LSeries.term 1 s n) + (M : ℂ) ^ (1 - s) / (s - 1))
  rw [← sub_sub] at hn
  have hn' := norm_add_le (∑ n ∈ range (M + 1), LSeries.term 1 s n)
    ((M : ℂ) ^ (1 - s) / (s - 1))
  have hnonneg : 0 ≤ L / (1 + L * |v|) := by positivity
  change ‖riemannZeta s‖ ≤ _
  linarith [herror.trans herror']

private theorem norm_oscillation {w β t : ℝ} (hw : 1 ≤ w) :
    ‖(1 : ℂ) - (w : ℂ) ^ vertical 0 (β - t)‖ ≤ 2 ∧
      ‖(1 : ℂ) - (w : ℂ) ^ vertical 0 (β - t)‖ ≤ |t - β| * Real.log w := by
  have hw₀ : 0 < w := by linarith
  have he : (w : ℂ) ^ vertical 0 (β - t) =
      exp (I * ((β - t) * Real.log w : ℝ)) := by
    rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hw₀.ne'), ← ofReal_log hw₀.le, vertical]
    push_cast
    ring_nf
  rw [he]
  constructor
  · have h := norm_sub_le (1 : ℂ) (exp (I * ((β - t) * Real.log w : ℝ)))
    simpa [norm_exp, mul_re, one_add_one_eq_two] using h
  · rw [norm_sub_rev]
    simpa only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.log_nonneg hw),
      abs_sub_comm β t] using
      (Real.norm_exp_I_mul_ofReal_sub_one_le (x := (β - t) * Real.log w))

private theorem rpow_quarter_pow_four {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (1 / 4 : ℝ)) ^ 4 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

theorem boundary : boundaryStatement := by
  obtain ⟨C, hC, hzeta⟩ := zeta_vertical
  refine ⟨1 + 128 * C, by positivity, fun f L w β t hf hm h1 hL hw hβ ht ↦ ?_⟩
  have hL₀ : 0 < L := by linarith
  have hlog : 0 ≤ Real.log w := Real.log_nonneg hw.1
  have hlogL : 0 ≤ Real.log (3 * L) := Real.log_nonneg (by linarith)
  have hρ : 0 ≤ scale L w := div_nonneg (add_nonneg hlog hlogL) hL₀.le
  let d := |t - β|
  let m := ‖(1 : ℂ) - (w : ℂ) ^ vertical 0 (β - t)‖
  have hd : 0 ≤ d := abs_nonneg _
  have hm₀ : 0 ≤ m := norm_nonneg _
  have hm₁ : m ≤ 2 := (norm_oscillation hw.1).1
  have hm₂ : m ≤ d * Real.log w := (norm_oscillation hw.1).2
  have hm₄ : m ^ 4 ≤ 16 := by simpa only [show (2 : ℝ) ^ 4 = 16 by norm_num, show (2 : ℝ) ^ 3 = 8 by norm_num] using pow_le_pow_left₀ hm₀ hm₁ 4
  have hm₅ : m ^ 4 ≤ 16 * (d * Real.log w) := by
    have hcube : m ^ 3 ≤ 8 := by simpa only [show (2 : ℝ) ^ 4 = 16 by norm_num, show (2 : ℝ) ^ 3 = 8 by norm_num] using pow_le_pow_left₀ hm₀ hm₁ 3
    calc
      _ = m ^ 3 * m := by ring
      _ ≤ 8 * (d * Real.log w) := mul_le_mul hcube hm₂ hm₀ (by norm_num)
      _ ≤ _ := by nlinarith [mul_nonneg hd hlog]
  have hv : d ≤ 2 * L := by
    have h := abs_sub t β
    linarith [hβ.1]
  have hlogd' : Real.log (3 + d) ≤ 2 * Real.log (3 * L) := by
    have h := Real.log_le_log (show 0 < 3 + d by positivity)
      (show 3 + d ≤ (3 * L) ^ 2 by nlinarith)
    rwa [Real.log_pow, Nat.cast_ofNat] at h
  have hmain := comparison f L β t hf hm h1 hL hβ ht
  have hCz : ‖riemannZeta (abscissa L : ℂ)‖ ≤ 2 * L := (zeta_real_bounds (abscissa_gt hL₀)).2.trans
    (by have he : 1 / (abscissa L - 1) = L := by unfold abscissa; ring_nf; simp
        rw [he]; linarith)
  let F := ‖dirichletSeries f (vertical (abscissa L) t)‖
  have hF : F ^ 4 ≤ (2 * L) ^ 3 * (C * (Real.log (3 + d) + L / (1 + L * d))) := by
    have h := pow_le_pow_left₀ (show 0 ≤ F from norm_nonneg _) hmain 4
    have he (x : ℝ) (hx : 0 ≤ x) : (x ^ (3 / 4 : ℝ)) ^ 4 = x ^ 3 := by
      rw [← Real.rpow_mul_natCast hx, show (3 / 4 : ℝ) * (4 : ℕ) = (3 : ℕ) by norm_num,
        Real.rpow_natCast]
    rw [mul_pow, he _ (norm_nonneg _), rpow_quarter_pow_four (norm_nonneg _)] at h
    exact h.trans (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hCz 3)
      (hzeta L (t - β) hL) (norm_nonneg _) (by positivity))
  have hmass : L / (1 + L * d) * m ^ 4 ≤ 16 * Real.log w := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have h := mul_le_mul_of_nonneg_left hm₅ hL₀.le
    nlinarith
  have hlogs : Real.log (3 + d) * m ^ 4 ≤ 32 * Real.log (3 * L) := by
    have h := mul_le_mul hlogd' hm₄ (pow_nonneg hm₀ _) (by positivity : 0 ≤ 2 * Real.log (3 * L))
    linarith
  have hco : 256 * C ≤ (1 + 128 * C) ^ 4 := by
    have hpos : 1 ≤ 1 + 128 * C := by linarith
    have hsq : (1 + 128 * C) ^ 2 ≤ (1 + 128 * C) ^ 4 := by
      have := pow_le_pow_right₀ hpos (show 2 ≤ (4 : ℕ) by norm_num)
      exact this
    nlinarith [sq_nonneg (128 * C)]
  apply le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity)
  simp only [difference, add_zero, neg_zero, norm_mul, mul_pow, rpow_quarter_pow_four hρ]
  change F ^ 4 * m ^ 4 ≤ (1 + 128 * C) ^ 4 * L ^ 4 * scale L w
  calc
    _ ≤ (2 * L) ^ 3 * (C * (Real.log (3 + d) + L / (1 + L * d))) * m ^ 4 :=
      mul_le_mul_of_nonneg_right hF (pow_nonneg hm₀ _)
    _ = (2 * L) ^ 3 * C * (Real.log (3 + d) * m ^ 4 + L / (1 + L * d) * m ^ 4) := by ring
    _ ≤ (2 * L) ^ 3 * C * (32 * (Real.log w + Real.log (3 * L))) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = (256 * C) * L ^ 4 * scale L w := by
      unfold scale
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hco (by positivity)) hρ

/-- A local boundary bound for a bounded holomorphic function on the right half-plane.
The real part of `z / (z + a)` is nonnegative throughout the half-plane, at least
one half on the imaginary axis outside `[-a, a]`, and at most `u / a` at real `u ≥ 0`.
Apply the half-plane maximum principle to the exponential of a rotated function
minus this multiple of the barrier. -/
private theorem halfPlane_bound {g : ℂ → ℂ} {A M a u : ℝ}
    (ha : 0 < a) (hA : 0 ≤ A) (hM : 0 ≤ M) (hu : 0 ≤ u)
    (hg : DifferentiableOn ℂ g {z : ℂ | 0 ≤ z.re})
    (hgM : ∀ z : ℂ, 0 ≤ z.re → ‖g z‖ ≤ M)
    (hgA : ∀ v : ℝ, |v| ≤ a → ‖g ((v : ℂ) * I)‖ ≤ A) :
    ‖g (u : ℂ)‖ ≤ A + 2 * M * (u / a) := by
  by_cases hzero : g (u : ℂ) = 0
  · rw [hzero, norm_zero]
    positivity
  let q : ℂ := (starRingEnd ℂ) (g (u : ℂ)) / (‖g (u : ℂ)‖ : ℂ)
  have hq : ‖q‖ = 1 := by
    simp [q, hzero]
  have hqu : (q * g (u : ℂ)).re = ‖g (u : ℂ)‖ := by
    have hnorm := norm_pos_iff.mpr hzero
    dsimp [q]
    rw [div_mul_eq_mul_div, mul_comm ((starRingEnd ℂ) _), Complex.mul_conj',
      ← ofReal_pow, ← ofReal_div, ofReal_re, pow_two, mul_div_cancel_right₀ _ hnorm.ne']
  have hden (z : ℂ) (hz : 0 ≤ z.re) : z + (a : ℂ) ≠ 0 := by
    apply ne_zero_of_re_pos
    simp only [add_re, ofReal_re]
    linarith
  have hbar (z : ℂ) (hz : 0 ≤ z.re) : 0 ≤ (z / (z + (a : ℂ))).re := by
    rw [Complex.div_re, add_re, add_im, ofReal_re, ofReal_im, add_zero]
    exact add_nonneg (div_nonneg (mul_nonneg hz (by linarith)) (normSq_nonneg _))
      (div_nonneg (mul_self_nonneg _) (normSq_nonneg _))
  have hbar_axis (v : ℝ) (hv : a ≤ |v|) :
      (1 : ℝ) / 2 ≤ (((v : ℂ) * I) / ((v : ℂ) * I + (a : ℂ))).re := by
    have hdenom : 0 < a * a + v * v := add_pos_of_pos_of_nonneg (mul_pos ha ha) (mul_self_nonneg _)
    rw [Complex.div_re]
    simp only [mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero, zero_mul,
      sub_zero, mul_one, add_zero, zero_add, add_re, add_im, normSq_apply]
    rw [zero_div, zero_add, div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hdenom]
    nlinarith [pow_le_pow_left₀ ha.le hv 2, sq_abs v]
  let h : ℂ → ℂ := fun z ↦ exp (q * g z - (A : ℂ) - ((2 * M : ℝ) : ℂ) * (z / (z + a)))
  have hh : DifferentiableOn ℂ h {z : ℂ | 0 ≤ z.re} := by
    have hb : DifferentiableOn ℂ (fun z : ℂ ↦ z / (z + (a : ℂ))) {z : ℂ | 0 ≤ z.re} :=
      differentiableOn_id.div (differentiableOn_id.add_const _) hden
    exact (((hg.const_mul q).sub_const (A : ℂ)).sub (hb.const_mul _)).cexp
  have hhc : DiffContOnCl ℂ h {z : ℂ | 0 < z.re} := by
    refine ⟨hh.mono (fun z hz ↦ (show 0 < z.re from hz).le), ?_⟩
    rw [Complex.closure_setOfPred_lt_re]
    exact hh.continuousOn
  have hn (z : ℂ) :
      ‖h z‖ = Real.exp ((q * g z).re - A - (2 * M) * (z / (z + (a : ℂ))).re) := by
    simp only [h, norm_exp, sub_re, ofReal_re, re_ofReal_mul]
  have hqg (z : ℂ) : (q * g z).re ≤ ‖g z‖ := by
    simpa only [norm_mul, hq, one_mul] using re_le_norm (q * g z)
  have hbounded (z : ℂ) (hz : 0 ≤ z.re) : ‖h z‖ ≤ Real.exp M := by
    rw [hn]
    exact Real.exp_le_exp.mpr
      (by linarith [(hqg z).trans (hgM z hz), mul_nonneg (show 0 ≤ 2 * M by positivity) (hbar z hz)])
  have haxis (v : ℝ) : ‖h ((v : ℂ) * I)‖ ≤ 1 := by
    rw [hn, Real.exp_le_one_iff]
    have hvre : (((v : ℂ) * I)).re = 0 := by simp [mul_re]
    have hz : 0 ≤ (((v : ℂ) * I)).re := le_of_eq hvre.symm
    by_cases hv : |v| ≤ a
    · have h₁ := (hqg _).trans (hgA v hv)
      have h₂ := mul_nonneg (show 0 ≤ 2 * M by positivity) (hbar _ hz)
      linarith
    · have h₁ := (hqg _).trans (hgM _ hz)
      have h₂ := mul_le_mul_of_nonneg_left (hbar_axis v (le_of_not_ge hv)) (show 0 ≤ 2 * M by positivity)
      linarith
  have hfinal : ‖h (u : ℂ)‖ ≤ 1 := by
    apply PhragmenLindelof.right_half_plane_of_bounded_on_real hhc ?_ ?_ haxis
      (by simpa using hu)
    · refine ⟨0, by norm_num, 0, Asymptotics.IsBigO.of_bound (Real.exp M) ?_⟩
      apply eventually_inf_principal.mpr
      exact Eventually.of_forall fun z hz ↦ by
        simpa using hbounded z (show 0 < z.re from hz).le
    · refine ⟨Real.exp M, eventually_atTop.2 ⟨0, fun x hx ↦ ?_⟩⟩
      exact hbounded x (by simpa using hx)
  rw [hn, Real.exp_le_one_iff, hqu, ← ofReal_add, ← ofReal_div, ofReal_re] at hfinal
  have hfrac : u / (u + a) ≤ u / a :=
    div_le_div_of_nonneg_left hu ha (by linarith)
  linarith [mul_le_mul_of_nonneg_left hfrac (show 0 ≤ 2 * M by positivity)]

theorem interior : interiorStatement := by
  obtain ⟨C, hC, hboundary⟩ := boundary
  refine ⟨C + 16, by positivity, fun f L w β u t hf hm h1 hL hw hβ hu ht ↦ ?_⟩
  have hL₀ : 0 < L := by linarith
  have hw₀ : 0 < w := by linarith [hw.1]
  have hρ : 0 ≤ scale L w := div_nonneg
    (add_nonneg (Real.log_nonneg hw.1) (Real.log_nonneg (by linarith))) hL₀.le
  let g : ℂ → ℂ := fun z ↦ dirichletSeries f (vertical (abscissa L) t + z) *
    (1 - (w : ℂ) ^ (vertical 0 (β - t) - z))
  have hgeq (z : ℂ) : g z = difference f L w β z.re (t + z.im) := by
    have hp : vertical (abscissa L) t + z = vertical (abscissa L + z.re) (t + z.im) := by
      apply Complex.ext <;> simp [vertical_re, vertical_im]
    have hv : vertical 0 (β - t) - z = vertical (-z.re) (β - (t + z.im)) := by
      apply Complex.ext
      · simp [vertical_re]
      · simp [vertical_im]; ring
    simp only [g, difference, hp, hv]
  have hg : DifferentiableOn ℂ g {z : ℂ | 0 ≤ z.re} := by
    have hg₁ : DifferentiableOn ℂ (fun z ↦ dirichletSeries f (vertical (abscissa L) t + z))
        {z : ℂ | 0 ≤ z.re} := by
      refine (dirichlet_differentiable f hf).comp (differentiableOn_id.const_add _) ?_
      intro z hz
      have hc := abscissa_gt hL₀
      change 1 < (vertical (abscissa L) t + z).re
      rw [add_re, vertical_re]
      exact hc.trans_le (le_add_of_nonneg_right hz)
    have hg₂ : Differentiable ℂ (fun z : ℂ ↦ (w : ℂ) ^ (vertical 0 (β - t) - z)) := by
      simp_rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hw₀.ne')]
      fun_prop
    exact hg₁.mul (hg₂.const_sub 1).differentiableOn
  have hgM (z : ℂ) (hz : 0 ≤ z.re) : ‖g z‖ ≤ 4 * L := by
    rw [hgeq]
    exact norm_difference_le hf hL hw.1 hz
  have hgA (v : ℝ) (hv : |v| ≤ L / 2) :
      ‖g ((v : ℂ) * I)‖ ≤ C * L * scale L w ^ (1 / 4 : ℝ) := by
    rw [hgeq]
    simp only [mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, sub_zero,
      mul_im, mul_one, add_zero]
    exact hboundary f L w β (t + v) hf hm h1 hL hw hβ
      ((abs_add_le _ _).trans (by linarith))
  have h := halfPlane_bound (show 0 < L / 2 by positivity)
    (show 0 ≤ C * L * scale L w ^ (1 / 4 : ℝ) by positivity)
    (show 0 ≤ 4 * L by positivity) hu.le hg hgM hgA
  rw [hgeq, ofReal_re, ofReal_im, add_zero] at h
  have he : 2 * (4 * L) * (u / (L / 2)) = 16 * u := by field_simp; ring
  rw [he] at h
  exact h.trans (by nlinarith [mul_nonneg hL₀.le (Real.rpow_nonneg hρ (1 / 4))])

end LocalUniformity.MaxKernel
