import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Rough
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Gstable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Ghal
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Euler
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Ordinary
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Base
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ModelData
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.DirichletCharacter.Bounds

import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Ghal
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Gstable
namespace LocalUniformity.Rough

open Filter Set Complex RoughSpec MaxKernelSpec

noncomputable section

private def twisted (R : ℝ) (b : ArithmeticSequence) {q : ℕ} [NeZero q]
    (ψ : DirichletCharacter ℂ q) (v : ℝ) : ArithmeticSequence :=
  fun n => roughCoefficients R b ψ n * archimedeanTwist (-v) n

private theorem norm_twist (v : ℝ) (n : ℕ) : ‖archimedeanTwist v n‖ = 1 := by
  simp only [archimedeanTwist, Complex.norm_exp, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, zero_mul, sub_zero, Real.exp_zero]

private theorem twisted_bounded (R : ℝ) {b : ArithmeticSequence} (hb : OneBounded b)
    {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) (v : ℝ) :
    OneBounded (twisted R b ψ v) := by
  intro n hn
  rw [twisted, norm_mul, norm_twist, mul_one]
  classical
  unfold roughCoefficients
  split_ifs
  · rw [norm_mul, conjugate, norm_star]
    exact (mul_le_of_le_one_right (norm_nonneg _) (ψ.norm_le_one _)).trans (hb n hn)
  · simp

private theorem rough_mul_iff {R : ℝ} {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    m * n ∈ roughNumbers R ↔ m ∈ roughNumbers R ∧ n ∈ roughNumbers R := by
  simp only [roughNumbers, Set.mem_ofPred_eq, Nat.primeFactors_mul hm.ne' hn.ne', hm, hn,
    Nat.mul_pos hm hn, true_and, Finset.mem_union, or_imp, forall_and]

private theorem archimedean_mul (v : ℝ) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    archimedeanTwist v (m * n) = archimedeanTwist v m * archimedeanTwist v n := by
  unfold archimedeanTwist
  rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast hm.ne') (by exact_mod_cast hn.ne'),
    ofReal_add, mul_add, Complex.exp_add]

private theorem twisted_mul (R : ℝ) {b : ArithmeticSequence} (hb : CompletelyMultiplicative b)
    {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) (v : ℝ) :
    CompletelyMultiplicative (twisted R b ψ v) := by
  classical
  intro m n hm hn
  simp only [twisted, roughCoefficients, rough_mul_iff hm hn]
  by_cases hmr : m ∈ roughNumbers R <;> by_cases hnr : n ∈ roughNumbers R
  all_goals simp [hmr, hnr, hb m n hm hn, archimedean_mul (-v) hm hn,
    characterSequence, Nat.cast_mul, map_mul, conjugate, mul_assoc, mul_left_comm, mul_comm]

private theorem twisted_one (R : ℝ) {b : ArithmeticSequence} (hb : b 1 = 1)
    {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) (v : ℝ) :
    twisted R b ψ v 1 = 1 := by
  classical
  simp [twisted, roughCoefficients, ModelData.one_rough, hb, characterSequence,
    conjugate, archimedeanTwist]

private theorem vertical_re (c t : ℝ) : (vertical c t).re = c := by
  simp [vertical, Complex.mul_re]

private theorem twisted_series (R : ℝ) (b : ArithmeticSequence)
    {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) (v c t : ℝ) :
    EulerSpec.dirichletSeries (twisted R b ψ v) (vertical c t) =
      roughDirichletSeries R b ψ (vertical c (v + t)) := by
  unfold EulerSpec.dirichletSeries roughDirichletSeries LSeries
  congr 1
  funext n
  by_cases hn : n = 0
  · simp [hn]
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, twisted, archimedeanTwist,
    Complex.cpow_def_of_ne_zero hn', Complex.cpow_def_of_ne_zero hn', ← Complex.natCast_log]
  rw [mul_div_assoc, div_eq_mul_inv, div_eq_mul_inv, ← Complex.exp_neg,
    ← Complex.exp_neg, ← Complex.exp_add]
  congr 2
  simp only [vertical, ofReal_add, ofReal_neg]
  ring

private theorem normalized_zero (R z : ℝ) (hz : 0 < z) (b : ArithmeticSequence)
    {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) (v : ℝ) :
    GstableSpec.normalizedSum (twisted R b ψ v) z 0 =
      twistedRoughSum R z b ψ v / (z : ℂ) := by
  have hp : PerronSpec.positivePower z (vertical (-1) 0) = (z : ℂ)⁻¹ := by
    simp [PerronSpec.positivePower, vertical, Complex.exp_neg, ← Complex.ofReal_exp, Real.exp_log hz]
  rw [GstableSpec.normalizedSum, neg_zero, hp, div_eq_mul_inv, mul_comm]
  rfl

private theorem log_small_eventually (k a ε : ℝ) (ha : 0 < a) (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, Real.log L ^ k ≤ ε * L ^ a := by
  filter_upwards [(isLittleO_log_rpow_rpow_atTop k ha).bound hε, eventually_ge_atTop (0 : ℝ)]
    with L hL hnonneg
  exact (le_abs_self _).trans (by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hnonneg _)] using hL)

private theorem model_logs {X : ℝ} (hX : 0 < X) :
    Real.log (modelLower X) = modelLog X - modelLogLog X ^ 5 ∧
      modelUpperLog X = modelLog X + modelLogLog X ^ 5 := by
  unfold modelLower modelUpperLog modelUpper
  rw [Real.log_mul hX.ne' (Real.exp_pos _).ne', Real.log_mul hX.ne' (Real.exp_pos _).ne']
  simp [modelLog, sub_eq_add_neg]

private theorem positive_model_lower {X : ℝ} (hX : 0 < X) : 0 < modelLower X := by
  unfold modelLower
  positivity

private theorem positive_model_upper {X : ℝ} (hX : 0 < X) : 0 < modelUpper X := by
  unfold modelUpper
  positivity

private theorem model_eventually :
    ∀ᶠ X : ℝ in atTop, 2 ≤ X ∧ 2 ≤ modelLogLog X ∧
      modelLogLog X ^ 5 ≤ modelLog X / 10 ∧
      modelLogLog X ^ 9 ≤ modelLog X ^ (1 / 5 : ℝ) := by
  have h5 := Real.tendsto_log_atTop.eventually
    (log_small_eventually 5 1 (1 / 10) (by norm_num) (by norm_num))
  have h9 := Real.tendsto_log_atTop.eventually
    (log_small_eventually 9 (1 / 5) 1 (by norm_num) (by norm_num))
  filter_upwards [eventually_ge_atTop (2 : ℝ),
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 2, h5, h9]
    with X hX hl h5 h9
  have h5' : Real.log (Real.log X) ^ (5 : ℝ) ≤ (1 / 10) * Real.log X ^ (1 : ℝ) := h5
  have h9' : Real.log (Real.log X) ^ (9 : ℝ) ≤ 1 * Real.log X ^ (1 / 5 : ℝ) := h9
  simp only [Real.rpow_one, Real.rpow_ofNat] at h5'
  simp only [Real.rpow_ofNat, one_mul] at h9'
  exact ⟨hX, hl, by simpa only [modelLogLog, modelLog, div_eq_mul_inv, one_mul, mul_comm] using h5', h9'⟩

private theorem stability_scale {L l A w : ℝ} (hL : 0 < L) (hl : 2 ≤ l)
    (hlL : Real.log L = l) (hAl : L ≤ A) (hAu : A ≤ 2 * L)
    (hw : 1 ≤ w) (hwlog : Real.log w ≤ 2 * l ^ 5)
    (h9 : l ^ 9 ≤ L ^ (1 / 5 : ℝ)) :
    scale A w ^ (1 / 4 : ℝ) * Real.log A ≤
      (2 * 5 ^ (1 / 4 : ℝ)) * L ^ (-(1 / 5 : ℝ)) := by
  have hA : 0 < A := hL.trans_le hAl
  have hl2 : Real.log 2 ≤ l := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by linarith)
  have hl6 : Real.log 6 ≤ 2 * l := by
    have he : (6 : ℝ) ≤ Real.exp 4 := by
      have := Real.add_one_lt_exp (show (2 : ℝ) ≠ 0 by norm_num)
      rw [show (4 : ℝ) = 2 + 2 by norm_num, Real.exp_add]
      nlinarith [Real.exp_pos 2]
    linarith [Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 6) |>.2 he]
  have hlogA : Real.log A ≤ 2 * l := by
    calc
      _ ≤ Real.log (2 * L) := Real.log_le_log hA hAu
      _ ≤ _ := by rw [Real.log_mul (by norm_num) hL.ne', hlL]; linarith
  have hlog3A : Real.log (3 * A) ≤ 3 * l := by
    calc
      _ ≤ Real.log (6 * L) := Real.log_le_log (by positivity) (by linarith)
      _ ≤ _ := by rw [Real.log_mul (by norm_num) hL.ne', hlL]; linarith
  have hlog3pos : 0 ≤ Real.log (3 * A) := by
    apply Real.log_nonneg
    have hL1 : 1 < L := (Real.log_pos_iff hL.le).mp (by rw [hlL]; linarith)
    linarith
  have hl5 : l ≤ l ^ 5 := by
    simpa using (pow_le_pow_right₀ (show 1 ≤ l by linarith) (show 1 ≤ 5 by decide))
  have hs0 : 0 ≤ scale A w := div_nonneg (add_nonneg (Real.log_nonneg hw) hlog3pos) hA.le
  have hs : scale A w ≤ 5 * l ^ 5 / L :=
    (div_le_div_of_nonneg_left (add_nonneg (Real.log_nonneg hw) hlog3pos) hL hAl).trans
      (div_le_div_of_nonneg_right (by linarith) hL.le)
  have hcombine : (5 * l ^ 5 / L) ^ (1 / 4 : ℝ) * (2 * l) =
      (2 * 5 ^ (1 / 4 : ℝ)) * ((l ^ 9 / L) ^ (1 / 4 : ℝ)) := by
    rw [Real.div_rpow (show 0 ≤ 5 * l ^ 5 by positivity) hL.le,
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 5) (by positivity),
      Real.div_rpow (show 0 ≤ l ^ 9 by positivity) hL.le]
    have hl4 : (l ^ 4) ^ (1 / 4 : ℝ) = l := by
      rw [← Real.rpow_natCast_mul (by positivity)]
      norm_num
    conv_lhs => arg 2; arg 2; rw [← hl4]
    rw [show l ^ 9 = l ^ 5 * l ^ 4 by ring, Real.mul_rpow (by positivity) (by positivity)]
    ring
  calc
    _ ≤ (5 * l ^ 5 / L) ^ (1 / 4 : ℝ) * (2 * l) :=
      mul_le_mul (Real.rpow_le_rpow hs0 hs (by norm_num)) hlogA
        (Real.log_nonneg (by linarith [(Real.log_pos_iff hL.le).mp (show 0 < Real.log L by rw [hlL]; linarith)]))
        (by positivity)
    _ = _ := hcombine
    _ ≤ (2 * 5 ^ (1 / 4 : ℝ)) * (L ^ (1 / 5 : ℝ) / L) ^ (1 / 4 : ℝ) := by
      gcongr
    _ = _ := by
      rw [show L ^ (1 / 5 : ℝ) / L = L ^ (1 / 5 - 1 : ℝ) by
        rw [Real.rpow_sub hL, Real.rpow_one], ← Real.rpow_mul hL.le]
      norm_num

theorem rough_stability_conditional (hstable : GstableSpec.stabilityStatement) :
    roughStabilityStatement := by
  obtain ⟨K, Y, hK, hY, hstable⟩ := hstable
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp model_eventually
  refine ⟨K * (2 * 5 ^ (1 / 4 : ℝ)), max Y X₁, by positivity, le_max_of_le_left hY, ?_⟩
  intro X hX b hb hm hcases q inst ψ _ _ v hv Z hZ
  have ⟨hX2, hl, h5, h9⟩ := hX₁ X ((le_max_right _ _).trans hX)
  have hXpos : 0 < X := by linarith
  have hZpos : 0 < Z := (positive_model_lower hXpos).trans_le hZ.1
  have hUpos := positive_model_upper hXpos
  have hL : 0 < modelLog X := Real.log_pos (by linarith)
  have hlogs := model_logs hXpos
  rcases hcases with h1 | hzero
  · let w := modelUpper X / Z
    have hw : 1 ≤ w := (one_le_div hZpos).mpr hZ.2
    have hlogw : Real.log w ≤ 2 * modelLogLog X ^ 5 := by
      rw [Real.log_div hUpos.ne' hZpos.ne']
      have h := Real.log_le_log (positive_model_lower hXpos) hZ.1
      change modelUpperLog X - Real.log Z ≤ _
      rw [hlogs.1] at h
      rw [hlogs.2]
      linarith
    have hw' : w ≤ modelUpper X ^ (1 / 3 : ℝ) := by
      rw [← Real.log_le_log_iff (by positivity : 0 < w) (by positivity),
        Real.log_rpow hUpos]
      change Real.log w ≤ (1 / 3) * modelUpperLog X
      rw [hlogs.2]
      linarith
    have hY' : Y ≤ modelUpper X := by
      have hXX : X ≤ modelUpper X := by
        unfold modelUpper
        exact le_mul_of_one_le_right hXpos.le (Real.one_le_exp (by positivity))
      exact ((le_max_left _ _).trans hX).trans hXX
    have hA : modelLog X ≤ modelUpperLog X := by rw [hlogs.2]; exact le_add_of_nonneg_right (pow_nonneg (by linarith) _)
    let f := twisted (modelCutoff X) b ψ v
    have hmax : Maximizes f (modelUpperLog X) 0 := by
      refine ⟨by rw [abs_zero]; exact hL.le.trans hA, fun t ht => ?_⟩
      rw [twisted_series, twisted_series, add_zero]
      exact hv (v + t) (by rwa [add_sub_cancel_left])
    have h := hstable (modelUpper X) hY' f (twisted_bounded _ hb ψ v)
      (twisted_mul _ hm ψ v) (twisted_one _ h1 ψ v) 0 hmax w hw hw'
    have hzw : modelUpper X / w = Z := by
      dsimp [w]
      field_simp
    rw [hzw, normalized_zero _ _ hUpos, normalized_zero _ _ hZpos, norm_sub_rev] at h
    refine h.trans ?_
    have hscale := stability_scale hL hl rfl hA (by rw [hlogs.2]; linarith)
      hw hlogw h9
    calc
      _ = K * (scale (Real.log (modelUpper X)) w ^ (1 / 4 : ℝ) *
          Real.log (Real.log (modelUpper X))) := by ring
      _ ≤ _ := by simpa only [modelUpperLog, mul_assoc] using mul_le_mul_of_nonneg_left hscale hK.le
  · have hz (z : ℝ) : twistedRoughSum (modelCutoff X) z b ψ v = 0 := by
      classical
      unfold twistedRoughSum
      apply Finset.sum_eq_zero
      intro n hn
      have h : 0 < n := (Finset.mem_Icc.mp hn).1
      simp [roughCoefficients, hzero n h]
    rw [hz, hz]
    simp
    positivity


open EulerSpec

private theorem prime_term_bound {g : ArithmeticSequence} (hg : OneBounded g)
    (p : Nat.Primes) (s : ℂ) : ‖primeTerm g p s‖ ≤ (p : ℝ) ^ (-s.re) := by
  rw [primeTerm, norm_mul, norm_natCast_cpow_of_pos p.prop.pos, neg_re]
  exact mul_le_of_le_one_left (by positivity) (hg p p.prop.pos)

private theorem prime_term_inv_bound {g : ArithmeticSequence} (hg : OneBounded g)
    (p : Nat.Primes) {s : ℂ} (hs : 1 < s.re) : ‖primeTerm g p s‖ ≤ (p : ℝ)⁻¹ := by
  rw [← Real.rpow_neg_one]
  exact (prime_term_bound hg p s).trans
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast p.prop.one_lt.le) (by linarith))

private theorem log_remainder_bound {g : ArithmeticSequence} (hg : OneBounded g)
    {s : ℂ} (hs : 1 < s.re) :
    ∀ p : Nat.Primes,
      ‖∑' k : ℕ, logTerm g (p, k + 1) s‖ ≤ 2 * (p : ℝ) ^ (-2 : ℝ) := by
  intro p
  have hp : (0 : ℝ) < (p : ℝ) := by exact_mod_cast p.prop.pos
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.prop.two_le
  let z := primeTerm g p s
  have hz := prime_term_inv_bound hg p hs
  have hz2 : ‖z‖ ≤ 1 / 2 := hz.trans (by simpa only [one_div] using (inv_le_inv₀ hp (by norm_num)).2 hp2)
  have hgeom := (hasSum_geometric_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ))
    (by norm_num : (1 / 2 : ℝ) < 1)).mul_left ((p : ℝ) ^ (-2 : ℝ))
  have hb (k : ℕ) : ‖logTerm g (p, k + 1) s‖ ≤ (p : ℝ) ^ (-2 : ℝ) * (1 / 2) ^ k := by
    rw [logTerm, norm_div, norm_pow]
    change ‖z‖ ^ (k + 1 + 1) / ‖((↑(k + 1) : ℂ) + 1)‖ ≤ _
    have hden : 1 ≤ ‖((↑(k + 1) : ℂ) + 1)‖ := by
      rw [← Nat.cast_one (R := ℂ), ← Nat.cast_add, Complex.norm_natCast]
      exact_mod_cast (show 1 ≤ k + 1 + 1 by omega)
    refine (div_le_self (by positivity) hden).trans ?_
    rw [show k + 1 + 1 = 2 + k by omega, pow_add, show (-2 : ℝ) = -(2 : ℝ) by rfl,
      Real.rpow_neg hp.le, Real.rpow_two, ← inv_pow]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz _)
      (pow_le_pow_left₀ (norm_nonneg _) hz2 _) (by positivity) (by positivity)
  have hsum := hgeom.summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb
  calc
    _ ≤ ∑' k : ℕ, ‖logTerm g (p, k + 1) s‖ := norm_tsum_le_tsum_norm hsum
    _ ≤ _ := by
      have h := hsum.tsum_le_tsum hb hgeom.summable
      rw [hgeom.tsum_eq] at h
      norm_num at h
      simpa [mul_comm] using h

private theorem log_prime_approximation :
    ∃ K : ℝ, 0 ≤ K ∧
    ∀ (g : ArithmeticSequence), OneBounded g → CompletelyMultiplicative g → g 1 = 1 →
      ∀ s : ℂ, 1 < s.re →
        dirichletSeries g s ≠ 0 ∧ Summable (fun p => ‖primeTerm g p s‖) ∧
          ‖eulerLogarithm g s - ∑' p, primeTerm g p s‖ ≤ K := by
  have hp2 : Summable (fun n : ℕ => 2 * (n : ℝ) ^ (-2 : ℝ)) :=
    ((Real.summable_nat_rpow).mpr (by norm_num)).mul_left _
  let K := ∑' n : ℕ, 2 * (n : ℝ) ^ (-2 : ℝ)
  refine ⟨K, tsum_nonneg (fun _ => by positivity), fun g hg hm h1 s hs => ?_⟩
  obtain ⟨hlog, hexp⟩ := (Euler.euler_logarithm g hg hm h1).2.2 s hs
  have hzero (p : Nat.Primes) : logTerm g (p, 0) s = primeTerm g p s := by simp [logTerm]
  have hmain : Summable (fun p => ‖primeTerm g p s‖) := by
    have h := hlog.comp_injective (show Function.Injective (fun p : Nat.Primes => (p, (0 : ℕ)))
        from fun _ _ h => (Prod.mk.inj h).1)
    change Summable (fun p : Nat.Primes => ‖logTerm g (p, 0) s‖) at h
    simpa only [hzero] using h
  refine ⟨hexp ▸ Complex.exp_ne_zero _, hmain, ?_⟩
  have hpoint (p : Nat.Primes) :
      (∑' k : ℕ, logTerm g (p, k) s) =
        primeTerm g p s + ∑' k : ℕ, logTerm g (p, k + 1) s := by
    have hrow := hlog.of_norm.comp_injective
      (show Function.Injective (fun k : ℕ => (p, k)) from fun _ _ h => (Prod.mk.inj h).2)
    simpa only [Function.comp_apply, hzero] using hrow.tsum_eq_zero_add
  have hr := log_remainder_bound hg hs
  have hp2' := hp2.subtype Nat.Prime
  have hrem := hp2'.of_nonneg_of_le (fun _ => norm_nonneg _) hr
  rw [eulerLogarithm, hlog.of_norm.tsum_prod]
  simp_rw [hpoint]
  rw [hmain.of_norm.tsum_add hrem.of_norm, add_sub_cancel_left]
  exact (norm_tsum_le_tsum_norm hrem).trans
    ((hrem.tsum_le_tsum hr hp2').trans (Summable.tsum_subtype_le _ {n : ℕ | n.Prime} (fun _ => by positivity) hp2))


private theorem at_real_prime (g : ArithmeticSequence) (p : Nat.Primes) (u : ℝ) :
    primeTerm g p (↑(1 + u) : ℂ) = g p * ((p : ℝ) ^ (-1 - u) : ℝ) := by
  rw [primeTerm, Complex.cpow_def_of_ne_zero
    (by exact_mod_cast p.prop.ne_zero : (p : ℂ) ≠ 0), ← Complex.natCast_log,
    Real.rpow_def_of_pos (by exact_mod_cast p.prop.pos), Complex.ofReal_exp]
  congr 2
  push_cast
  ring

private theorem damping_bound (p : Nat.Primes) {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (p : ℝ)⁻¹ - (p : ℝ) ^ (-1 - u) ∧
      (p : ℝ)⁻¹ - (p : ℝ) ^ (-1 - u) ≤ u * (Real.log (p : ℝ) / (p : ℝ)) := by
  have hp : (0 : ℝ) < (p : ℝ) := by exact_mod_cast p.prop.pos
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.prop.one_lt.le
  have hx : 0 ≤ u * Real.log (p : ℝ) := mul_nonneg hu (Real.log_nonneg hp1)
  rw [show (-1 - u) = -1 + -u by ring, Real.rpow_add hp, Real.rpow_neg_one, Real.rpow_def_of_pos hp (-u),
    show Real.log (p : ℝ) * -u = -(u * Real.log (p : ℝ)) by ring]
  have hfactor : (p : ℝ)⁻¹ - (p : ℝ)⁻¹ * Real.exp (-(u * Real.log (p : ℝ))) =
      (p : ℝ)⁻¹ * (1 - Real.exp (-(u * Real.log (p : ℝ)))) := by ring
  rw [hfactor]
  constructor
  · exact mul_nonneg (inv_nonneg.mpr hp.le)
      (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)))
  · have h := Real.add_one_le_exp (-(u * Real.log (p : ℝ)))
    calc
      _ ≤ (p : ℝ)⁻¹ * (u * Real.log (p : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hp.le)
      _ = _ := by ring

/-- At an abscissa comparable to (1+1/\log Y), replace the Euler logarithm
by its undamped finite prime sum. -/
private theorem finite_prime_approximation :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (g : ArithmeticSequence), OneBounded g → CompletelyMultiplicative g → g 1 = 1 →
        ∀ Y u : ℝ, 2 ≤ Y → 0 < u → u ≤ 1 → 1 / 2 ≤ u * Real.log Y →
          u * Real.log Y ≤ 2 →
          let F := dirichletSeries g (↑(1 + u))
          F ≠ 0 ∧
            |Real.log ‖F‖ - ∑ p ∈ primesUpTo Y, (g p).re / (p : ℝ)| ≤ K := by
  classical
  obtain ⟨K, hK, hlog⟩ := log_prime_approximation
  obtain ⟨A, hA, hweighted⟩ := Ordinary.weightedMertens
  obtain ⟨B, hB, htail⟩ := Ordinary.primeTail (1 / 2) (by norm_num)
  refine ⟨K + (2 + A) + B, by positivity, fun g hg hm h1 Y u hY hu hu1 hlow hupl => ?_⟩
  have hs : 1 < ((↑(1 + u) : ℂ)).re := by simp; exact hu
  let s : ℂ := ↑(1 + u)
  obtain ⟨hne, hmain, happrox⟩ := hlog g hg hm h1 s hs
  refine ⟨hne, ?_⟩
  let P : Finset Nat.Primes := (primesUpTo Y).subtype Nat.Prime
  have hmem (p : Nat.Primes) : p ∈ P ↔ (p : ℝ) ≤ Y := by
    change (p : {n : ℕ // n.Prime}) ∈ (primesUpTo Y).subtype Nat.Prime ↔ _
    erw [Finset.mem_subtype, mem_primesUpTo]
    exact and_iff_right p.prop
  let a (p : Nat.Primes) := primeTerm g p s
  have hsplit := hmain.of_norm.sum_add_tsum_compl (s := P)
  change (∑ p ∈ P, a p) + (∑' p : ↑(↑P : Set Nat.Primes)ᶜ, a p) = ∑' p, a p at hsplit
  have hsfinite (j : ℕ → ℝ) : (∑ p ∈ P, j p) = ∑ p ∈ primesUpTo Y, j p := by
    change (∑ p ∈ (primesUpTo Y).subtype Nat.Prime, j p.val) = _
    rw [Finset.sum_subtype_eq_sum_filter, Finset.filter_eq_self.mpr]
    exact fun p hp => (mem_primesUpTo Y p |>.mp hp).1
  have hh := (Euler.euler_logarithm g hg hm h1).2.2 s hs |>.2
  have hreal : Real.log ‖dirichletSeries g s‖ = (eulerLogarithm g s).re := by
    rw [← hh, Complex.norm_exp, Real.log_exp]
  have h₁ : |(eulerLogarithm g s).re - (∑' p, a p).re| ≤ K := by
    rw [← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans happrox
  let r : ℕ → ℝ := fun p => if p.Prime ∧ Y < (p : ℝ) then (p : ℝ) ^ (-1 - u) else 0
  obtain ⟨hr, hrB⟩ := htail Y u (by linarith) hu hu1 hlow
  let e : ↑(↑P : Set Nat.Primes)ᶜ → ℕ := fun p => p.val.val
  have he : Function.Injective e := Subtype.val_injective.comp Subtype.val_injective
  have hrat : ∀ p, 0 ≤ r p := fun p => by dsimp [r]; split <;> positivity
  have htail_point (p : ↑(↑P : Set Nat.Primes)ᶜ) : ‖a p‖ ≤ r (e p) := by
    have hpY : Y < (p.val : ℝ) := lt_of_not_ge (fun h => p.prop ((hmem p).mpr h))
    simpa [r, e, p.val.prop, hpY, s, a, show -(1 + u) = -1 - u by ring] using
      prime_term_bound hg p.val s
  have h₂ : |(∑' p : ↑(↑P : Set Nat.Primes)ᶜ, a p).re| ≤ B := by
    have hs' := hr.comp_injective he
    have ha := hs'.of_nonneg_of_le (fun _ => norm_nonneg _) htail_point
    exact (Complex.abs_re_le_norm _).trans ((norm_tsum_le_tsum_norm ha).trans
      ((ha.tsum_le_tsum htail_point hs').trans
        ((show (∑' p, r (e p)) ≤ ∑' n, r n from by
          calc
            _ = ∑' p : Set.range e, r p :=
              (Equiv.ofInjective e he).tsum_eq (fun p : Set.range e => r p)
            _ ≤ _ := Summable.tsum_subtype_le r _ hrat hr).trans hrB)))
  have h₃ : |(∑ p ∈ P, a p).re - ∑ p ∈ primesUpTo Y, (g p).re / (p : ℝ)| ≤ 2 + A := by
    rw [← hsfinite]
    change |(Complex.reCLM : ℂ →+ ℝ) (∑ p ∈ P, a p) - _| ≤ _
    rw [map_sum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ p ∈ P, u * (Real.log (p : ℝ) / (p : ℝ)) := by
        apply Finset.sum_le_sum
        intro p _
        have hd := damping_bound p hu.le
        have hgre := (Complex.abs_re_le_norm (g p)).trans (hg p p.prop.pos)
        change |(a p).re - (g p).re / (p : ℝ)| ≤ _
        rw [show (a p).re = (g p).re * (p : ℝ) ^ (-1 - u) by
          erw [show a p = primeTerm g p (↑(1 + u)) from rfl, at_real_prime]; simp [Complex.mul_re]]
        rw [show (g p).re * (p : ℝ) ^ (-1 - u) - (g p).re / (p : ℝ) =
          -((g p).re * ((p : ℝ)⁻¹ - (p : ℝ) ^ (-1 - u))) by ring,
          abs_neg, abs_mul, abs_of_nonneg hd.1]
        exact (mul_le_of_le_one_left hd.1 hgre).trans hd.2
      _ = u * ∑ p ∈ primesUpTo Y, Real.log (p : ℝ) / (p : ℝ) := by
        rw [← Finset.mul_sum]
        exact congrArg (u * ·) (hsfinite fun p => Real.log (p : ℝ) / (p : ℝ))
      _ ≤ _ := by
        have hM := (abs_le.mp (hweighted Y hY)).2
        have hh := mul_le_mul_of_nonneg_left (show
          (∑ p ∈ primesUpTo Y, Real.log (p : ℝ) / (p : ℝ)) ≤ Real.log Y + A by linarith) hu.le
        rw [mul_add] at hh
        have hAu := mul_le_of_le_one_left hA hu1
        linarith
  change |Real.log ‖dirichletSeries g s‖ - _| ≤ _
  rw [← hsplit, Complex.add_re] at h₁
  rw [hreal]
  have htri := abs_add_le ((eulerLogarithm g s).re -
      ((∑ p ∈ P, a p).re + (∑' p : ↑(↑P : Set Nat.Primes)ᶜ, a p).re))
      ((∑' p : ↑(↑P : Set Nat.Primes)ᶜ, a p).re +
        ((∑ p ∈ P, a p).re - ∑ p ∈ primesUpTo Y, (g p).re / (p : ℝ)))
  rw [show (eulerLogarithm g s).re -
      ((∑ p ∈ P, a p).re + (∑' p : ↑(↑P : Set Nat.Primes)ᶜ, a p).re) +
      ((∑' p : ↑(↑P : Set Nat.Primes)ᶜ, a p).re +
        ((∑ p ∈ P, a p).re - ∑ p ∈ primesUpTo Y, (g p).re / (p : ℝ))) =
      (eulerLogarithm g s).re - ∑ p ∈ primesUpTo Y, (g p).re / (p : ℝ) by ring] at htri
  linarith [abs_add_le (∑' p : ↑(↑P : Set Nat.Primes)ᶜ, a p).re
    ((∑ p ∈ P, a p).re - ∑ p ∈ primesUpTo Y, (g p).re / (p : ℝ))]


private theorem rough_prime_sum (Y R : ℝ) (b : ArithmeticSequence)
    {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) (v : ℝ) :
    (∑ p ∈ primesUpTo Y, (twisted R b ψ v p).re / (p : ℝ)) =
      (∑ p ∈ (primesUpTo Y).filter (fun p : ℕ => R < (p : ℝ)), (p : ℝ)⁻¹) -
        roughDistanceSq Y R b ψ v := by
  classical
  let P := (primesUpTo Y).filter (fun p : ℕ => R < (p : ℝ))
  rw [roughDistanceSq, ← Finset.sum_sub_distrib]
  apply Eq.trans _ (Finset.sum_filter _ _).symm
  apply Finset.sum_congr rfl
  intro p hp
  have hprime := (mem_primesUpTo Y p |>.mp hp).1
  have hr : p ∈ roughNumbers R ↔ R < (p : ℝ) := by
    simp only [roughNumbers, Set.mem_ofPred_eq, hprime.pos, true_and, hprime.primeFactors,
      Finset.mem_singleton, forall_eq]
  simp only [twisted, roughCoefficients, hr]
  split_ifs
  · ring
  · simp

private theorem prime_band_approximation :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ Y R : ℝ, 2 ≤ R → R ≤ Y →
        0 < roughDensity R ∧
        |(∑ p ∈ (primesUpTo Y).filter (fun p : ℕ => R < (p : ℝ)), (p : ℝ)⁻¹) -
          Real.log (Real.log Y * roughDensity R)| ≤ K := by
  classical
  obtain ⟨B, E, hE, hM⟩ := Ordinary.reciprocalMertens
  obtain ⟨c, C, hc, hC, hP⟩ := Ordinary.primeProduct
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨2 * (E / Real.log 2) + (|Real.log c| + |Real.log C|), by positivity, ?_⟩
  intro Y R hR hRY
  have hY := hR.trans hRY
  have hRlog : 0 < Real.log R := Real.log_pos (by linarith)
  have hYlog : 0 < Real.log Y := Real.log_pos (by linarith)
  have hsub : primesUpTo R ⊆ primesUpTo Y := fun p hp =>
    (mem_primesUpTo Y p).mpr ⟨(mem_primesUpTo R p |>.mp hp).1,
      (mem_primesUpTo R p |>.mp hp).2.trans hRY⟩
  have hsplit := Finset.sum_filter_add_sum_filter_not (s := primesUpTo Y)
    (fun p : ℕ => R < (p : ℝ)) (fun p : ℕ => (p : ℝ)⁻¹)
  have hfilter : (primesUpTo Y).filter (fun p : ℕ => ¬R < (p : ℝ)) = primesUpTo R := by
    ext p
    simp only [Finset.mem_filter, not_lt]
    constructor
    · rintro ⟨hp, hpr⟩
      exact (mem_primesUpTo R p).mpr ⟨(mem_primesUpTo Y p |>.mp hp).1, hpr⟩
    · exact fun hp => ⟨hsub hp, (mem_primesUpTo R p |>.mp hp).2⟩
  rw [hfilter] at hsplit
  have hband := eq_sub_of_add_eq hsplit
  obtain ⟨hlow, hhigh⟩ := hP R hR
  have hlow' : c / Real.log R ≤ roughDensity R := by
    simpa only [roughDensity, one_div] using hlow
  have hhigh' : roughDensity R ≤ C / Real.log R := by
    simpa only [roughDensity, one_div] using hhigh
  clear hlow hhigh
  have hd : 0 < roughDensity R := (div_pos hc hRlog).trans_le hlow'
  refine ⟨hd, ?_⟩
  have hdc : c ≤ Real.log R * roughDensity R := by
    rw [mul_comm]; exact (div_le_iff₀ hRlog).mp hlow'
  have hdC : Real.log R * roughDensity R ≤ C := by
    rw [mul_comm]; exact (le_div_iff₀ hRlog).mp hhigh'
  have hlogc := Real.log_le_log hc hdc
  have hlogC := Real.log_le_log (mul_pos hRlog hd) hdC
  have hlogP : |Real.log (Real.log R * roughDensity R)| ≤ |Real.log c| + |Real.log C| := by
    rw [abs_le]
    constructor <;> linarith [le_abs_self (Real.log C), neg_abs_le (Real.log c),
      abs_nonneg (Real.log c), abs_nonneg (Real.log C)]
  have hmY := (hM Y hY).trans (div_le_div_of_nonneg_left hE hl2 (Real.log_le_log (by norm_num) hY))
  have hmR := (hM R hR).trans (div_le_div_of_nonneg_left hE hl2 (Real.log_le_log (by norm_num) hR))
  rw [hband, Real.log_mul hYlog.ne' hd.ne']
  rw [Real.log_mul hRlog.ne' hd.ne'] at hlogP
  have ha := abs_le.mp hmY
  have hb := abs_le.mp hmR
  have hp := abs_le.mp hlogP
  rw [abs_le]
  constructor <;> linarith

private theorem cutoff_bounds {X : ℝ} (hX : 2 ≤ X) (hl : 2 ≤ modelLogLog X)
    (h5 : modelLogLog X ^ 5 ≤ modelLog X / 10) :
    2 ≤ modelCutoff X ∧ Real.log (modelCutoff X) ≤ modelLog X / 10 ∧ modelCutoff X ≤ X := by
  have hl2 : modelLogLog X ^ 2 ≤ modelLogLog X ^ 5 :=
    pow_le_pow_right₀ (by linarith) (by decide)
  have hR : Real.log (modelCutoff X) = modelLogLog X ^ 2 := Real.log_exp _
  have hRX : Real.log (modelCutoff X) ≤ modelLog X / 10 := hR ▸ hl2.trans h5
  refine ⟨?_, hRX, ?_⟩
  · unfold modelCutoff
    linarith [Real.add_one_le_exp (modelLogLog X ^ 2), sq_nonneg (modelLogLog X - 2)]
  · have hpos : 0 < modelCutoff X := Real.exp_pos _
    apply (Real.log_le_log_iff hpos (by linarith)).mp
    have hL : 0 ≤ modelLog X := Real.log_nonneg (by linarith)
    change Real.log (modelCutoff X) ≤ modelLog X
    linarith

theorem rough_log_conditional : roughLogStatement := by
  obtain ⟨K, hK, hfinite⟩ := finite_prime_approximation
  obtain ⟨B, hB, hband⟩ := prime_band_approximation
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp model_eventually
  refine ⟨K + B + Real.log 2 + 1, max 2 X₀, by positivity, le_max_left _ _, ?_⟩
  intro X hX b hb hm h1 q inst ψ _ _ v
  have ⟨hX2, hl, h5, _⟩ := hX₀ X ((le_max_right _ _).trans hX)
  have hlogs := (model_logs (by linarith : 0 < X)).2
  let L := modelLog X
  let A := modelUpperLog X
  let R := modelCutoff X
  have hL1 : 1 ≤ L := by
    have hL : 0 ≤ L := Real.log_nonneg (by linarith)
    exact ((Real.log_pos_iff hL).mp (show 0 < Real.log L by change 0 < modelLogLog X; linarith)).le
  have hAl : L ≤ A := by
    dsimp [A, L]
    rw [hlogs]
    exact le_add_of_nonneg_right (pow_nonneg (by linarith) _)
  have hAu : A ≤ 2 * L := by dsimp [A, L]; rw [hlogs]; linarith
  have hA : 0 < A := by linarith
  have ⟨hR, _, hRX⟩ := cutoff_bounds hX2 hl h5
  let g := twisted R b ψ v
  have hlow : 1 / 2 ≤ 1 / A * Real.log X := by
    change 1 / 2 ≤ 1 / A * L
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hA]
    linarith
  have hhigh : 1 / A * Real.log X ≤ 2 := by
    change 1 / A * L ≤ 2
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hA]
    linarith
  obtain ⟨hne, happrox⟩ := hfinite g (twisted_bounded R hb ψ v) (twisted_mul R hm ψ v)
    (twisted_one R h1 ψ v) X (1 / A) hX2 (one_div_pos.mpr hA)
    ((div_le_iff₀ hA).mpr (by linarith)) hlow hhigh
  have hshift : dirichletSeries g (↑(1 + 1 / A)) =
      roughDirichletSeries R b ψ (vertical (abscissa A) v) := by
    simpa [abscissa, vertical] using twisted_series R b ψ v (abscissa A) 0
  rw [hshift] at hne happrox
  refine ⟨hne, ?_⟩
  change |Real.log ‖roughDirichletSeries R b ψ (vertical (abscissa A) v)‖ -
    (Real.log (A * roughDensity R) - roughDistanceSq X R b ψ v)| ≤ _
  change |_ - ∑ p ∈ primesUpTo X, (twisted R b ψ v p).re / (p : ℝ)| ≤ _ at happrox
  rw [rough_prime_sum] at happrox
  obtain ⟨hd, hBnd⟩ := hband X R hR hRX
  have hdiff : 0 ≤ Real.log A - Real.log L ∧ Real.log A - Real.log L ≤ Real.log 2 := by
    have hmono := Real.log_le_log (show 0 < L by linarith) hAl
    have hu := Real.log_le_log hA hAu
    rw [Real.log_mul (by norm_num) (show L ≠ 0 by linarith)] at hu
    exact ⟨by linarith, by linarith⟩
  change |_ - Real.log (L * roughDensity R)| ≤ _ at hBnd
  rw [Real.log_mul hA.ne' hd.ne']
  rw [Real.log_mul (show L ≠ 0 by linarith) hd.ne'] at hBnd
  have h₁ := abs_le.mp happrox
  have h₂ := abs_le.mp hBnd
  rw [abs_le]
  constructor <;> linarith [hdiff.1, hdiff.2, Real.log_nonneg (show 1 ≤ (2 : ℝ) by norm_num)]


private theorem distance_bounds (R : ℝ) {b : ArithmeticSequence} (hb : OneBounded b)
    {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) (v : ℝ) :
    let d := fun p : ℕ => if R < (p : ℝ) then
        (1 - (b p * conjugate (characterSequence ψ p) * archimedeanTwist (-v) p).re) /
          (p : ℝ) else 0
    ∀ p : ℕ, 0 < p → 0 ≤ d p ∧ d p ≤ 2 * (p : ℝ)⁻¹ := by
  classical
  intro d p hp
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
  have hn : ‖b p * conjugate (characterSequence ψ p) * archimedeanTwist (-v) p‖ ≤ 1 := by
    rw [norm_mul, norm_twist, mul_one, norm_mul, conjugate, norm_star]
    exact (mul_le_of_le_one_right (norm_nonneg _) (ψ.norm_le_one _)).trans (hb p hp)
  have h := abs_le.mp ((Complex.abs_re_le_norm _).trans hn)
  dsimp only [d]
  split_ifs
  · constructor
    · exact div_nonneg (by linarith) hp'.le
    · rw [← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right (by linarith) hp'.le
  · exact ⟨le_rfl, by positivity⟩

private theorem cutoff_distance :
    ∃ K : ℝ, 0 ≤ K ∧
    ∀ X Y R : ℝ, 2 ≤ X → 2 ≤ Y →
      ∀ (b : ArithmeticSequence), OneBounded b →
        ∀ {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) (v : ℝ),
          roughDistanceSq X R b ψ v ≤ roughDistanceSq Y R b ψ v +
            2 * max 0 (Real.log (Real.log X) - Real.log (Real.log Y)) + K := by
  classical
  obtain ⟨B, E, hE, hM⟩ := Ordinary.reciprocalMertens
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨4 * (E / Real.log 2), by positivity, fun X Y R hX hY b hb q inst ψ v => ?_⟩
  let d := fun p : ℕ => if R < (p : ℝ) then
      (1 - (b p * conjugate (characterSequence ψ p) * archimedeanTwist (-v) p).re) /
        (p : ℝ) else 0
  have hd := distance_bounds R hb ψ v
  simp only [roughDistanceSq, Finset.sum_filter]
  change (∑ p ∈ primesUpTo X, d p) ≤ (∑ p ∈ primesUpTo Y, d p) + _ + _
  have hsub {U V : ℝ} (hUV : U ≤ V) : primesUpTo U ⊆ primesUpTo V := fun p hp =>
    (mem_primesUpTo V p).mpr
      ⟨(mem_primesUpTo U p |>.mp hp).1, (mem_primesUpTo U p |>.mp hp).2.trans hUV⟩
  by_cases hXY : X ≤ Y
  · exact (Finset.sum_le_sum_of_subset_of_nonneg (hsub hXY)
      (fun p hp _ => (hd p (mem_primesUpTo Y p |>.mp hp).1.pos).1)).trans
      (by linarith [le_max_left (0 : ℝ) (Real.log (Real.log X) - Real.log (Real.log Y)),
        show 0 ≤ E / Real.log 2 by positivity])
  · have hi := hsub (le_of_not_ge hXY)
    have hD := Finset.sum_sdiff hi (f := d)
    have hP := Finset.sum_sdiff hi (f := fun p : ℕ => (p : ℝ)⁻¹)
    have hbound : (∑ p ∈ primesUpTo X \ primesUpTo Y, d p) ≤
        2 * (∑ p ∈ primesUpTo X \ primesUpTo Y, (p : ℝ)⁻¹) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun p hp =>
        (hd p (mem_primesUpTo X p |>.mp (Finset.mem_sdiff.mp hp).1).1.pos).2
    have herror (V : ℝ) (hV : 2 ≤ V) :=
      abs_le.mp ((hM V hV).trans (div_le_div_of_nonneg_left hE hlog2 (Real.log_le_log (by norm_num) hV)))
    have hx := (herror X hX).2
    have hy := (herror Y hY).1
    linarith [le_max_right (0 : ℝ) (Real.log (Real.log X) - Real.log (Real.log Y))]

private theorem minimum_attained (X R : ℝ) (b : ArithmeticSequence)
    {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) (v T : ℝ) (hT : 0 ≤ T) :
    ∃ β ∈ Icc (-T) T, minimumDistance X R b ψ v T = roughDistanceSq X R b ψ (v + β) ∧
      ∀ t ∈ Icc (-T) T, roughDistanceSq X R b ψ (v + β) ≤ roughDistanceSq X R b ψ (v + t) := by
  classical
  let d := fun β => roughDistanceSq X R b ψ (v + β)
  have hcont : Continuous d := by
    unfold d roughDistanceSq
    apply continuous_finsetSum
    intro p _
    unfold archimedeanTwist
    fun_prop
  have hn : (Icc (-T) T).Nonempty := ⟨0, by simp [hT]⟩
  obtain ⟨β, hβ, hmin⟩ := isCompact_Icc.exists_isMinOn hn hcont.continuousOn
  have hleast : IsLeast (d '' Icc (-T) T) (d β) := by
    refine ⟨⟨β, hβ, rfl⟩, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact hmin ht
  exact ⟨β, hβ, hleast.csInf_eq, fun t ht => hmin ht⟩

private theorem minimum_le (X R : ℝ) (b : ArithmeticSequence)
    {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) (v T t : ℝ) (ht : |t| ≤ T) :
    minimumDistance X R b ψ v T ≤ roughDistanceSq X R b ψ (v + t) := by
  obtain ⟨β, _, hβ, hmin⟩ := minimum_attained X R b ψ v T ((abs_nonneg t).trans ht)
  exact hβ ▸ hmin t (abs_le.mp ht)

private theorem exp_cutoff_ge_two {u : ℝ} (hu : 0 < u) (hu₁ : u ≤ 1) :
    2 ≤ Real.exp (1 / u) := by
  linarith [Real.add_one_le_exp (1 / u), (le_div_iff₀ hu).mpr (show 1 * u ≤ 1 by simpa)]

private theorem log_at_exp_cutoff {u : ℝ} :
    Real.log (Real.log (Real.exp (1 / u))) = -Real.log u := by
  rw [Real.log_exp, one_div, Real.log_inv]

private theorem twist_add_frequency (R : ℝ) (b : ArithmeticSequence)
    {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) (v u t : ℝ) :
    dirichletSeries (twisted R b ψ v) (vertical (1 + u) t) =
      dirichletSeries (twisted R b ψ (v + t)) (↑(1 + u)) := by
  rw [twisted_series]
  symm
  simpa [vertical] using twisted_series R b ψ (v + t) (1 + u) 0

private theorem rough_series_trivial :
    ∃ C : ℝ, 0 < C ∧
      ∀ (R : ℝ) (b : ArithmeticSequence), OneBounded b → CompletelyMultiplicative b → b 1 = 1 →
        ∀ {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) (v u t : ℝ), 0 < u → u ≤ 1 →
          ‖dirichletSeries (twisted R b ψ v) (vertical (1 + u) t)‖ ≤ C / u := by
  obtain ⟨K, hK, happrox⟩ := finite_prime_approximation
  obtain ⟨B, E, hE, hM⟩ := Ordinary.reciprocalMertens
  refine ⟨Real.exp (K + B + E / Real.log 2), Real.exp_pos _, ?_⟩
  intro R b hb hm h1 q inst ψ v u t hu hu₁
  rw [twist_add_frequency]
  let g := twisted R b ψ (v + t)
  let Y := Real.exp (1 / u)
  have hY : 2 ≤ Y := exp_cutoff_ge_two hu hu₁
  have hYu : u * Real.log Y = 1 := by dsimp [Y]; rw [Real.log_exp]; field_simp
  obtain ⟨hne, hlog⟩ := happrox g (twisted_bounded R hb ψ _) (twisted_mul R hm ψ _)
    (twisted_one R h1 ψ _) Y u hY hu hu₁ (by rw [hYu]; norm_num) (by rw [hYu]; norm_num)
  have hsum : (∑ p ∈ primesUpTo Y, (g p).re / (p : ℝ)) ≤
      ∑ p ∈ primesUpTo Y, (p : ℝ)⁻¹ := by
    apply Finset.sum_le_sum
    intro p hp
    have hpos := (mem_primesUpTo Y p |>.mp hp).1.pos
    rw [← one_div]
    exact div_le_div_of_nonneg_right ((Complex.re_le_norm _).trans
      (twisted_bounded R hb ψ _ p hpos)) (Nat.cast_nonneg _)
  have hMe := abs_le.mp ((hM Y hY).trans (div_le_div_of_nonneg_left hE
    (Real.log_pos (by norm_num)) (Real.log_le_log (by norm_num) hY)))
  have hlogupper : Real.log ‖dirichletSeries g (↑(1 + u))‖ ≤
      K + B + E / Real.log 2 - Real.log u := by
    have hYlog := log_at_exp_cutoff (u := u)
    have hh := (abs_le.mp hlog).2
    change Real.log (Real.log Y) = _ at hYlog
    linarith [hMe.2]
  have h := Real.exp_le_exp.mpr hlogupper
  rw [Real.exp_log (norm_pos_iff.mpr hne), Real.exp_sub, Real.exp_log hu] at h
  exact h

private theorem rough_series_sensitive :
    ∃ C : ℝ, 0 < C ∧
      ∀ X R M T : ℝ, 2 ≤ X → 2 ≤ R → 0 < M → Real.log X ≤ 2 * M →
        ∀ (b : ArithmeticSequence), OneBounded b → CompletelyMultiplicative b → b 1 = 1 →
          ∀ {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) (v u t : ℝ),
            0 < u → u ≤ 1 → 1 / M ≤ u → u * Real.log R ≤ 1 → |t| ≤ T →
            ‖dirichletSeries (twisted R b ψ v) (vertical (1 + u) t)‖ ≤
              C * (roughDensity R / u) *
                min 1 ((M * Real.exp (-minimumDistance X R b ψ v T / 2) * u) ^ 2) := by
  obtain ⟨K, hK, happrox⟩ := finite_prime_approximation
  obtain ⟨B, hB, hband⟩ := prime_band_approximation
  obtain ⟨D, hD, hdist⟩ := cutoff_distance
  let C := Real.exp (K + B + D + 2 * Real.log 2)
  refine ⟨C, Real.exp_pos _, ?_⟩
  intro X R M T hX hR hM hLM b hb hm h1 q inst ψ v u t hu hu₁ hMu huR ht
  rw [twist_add_frequency]
  let g := twisted R b ψ (v + t)
  let Y := Real.exp (1 / u)
  have hY : 2 ≤ Y := exp_cutoff_ge_two hu hu₁
  have hYu : u * Real.log Y = 1 := by dsimp [Y]; rw [Real.log_exp]; field_simp
  have hRY : R ≤ Y := (Real.log_le_iff_le_exp (by linarith : 0 < R)).mp
    ((le_div_iff₀ hu).mpr (by rwa [mul_comm]))
  obtain ⟨hne, hlog⟩ := happrox g (twisted_bounded R hb ψ _) (twisted_mul R hm ψ _)
    (twisted_one R h1 ψ _) Y u hY hu hu₁ (by rw [hYu]; norm_num) (by rw [hYu]; norm_num)
  obtain ⟨hd, hband⟩ := hband Y R hR hRY
  change |_ - ∑ p ∈ primesUpTo Y, (twisted R b ψ (v + t) p).re / (p : ℝ)| ≤ _ at hlog
  rw [rough_prime_sum] at hlog
  let m := minimumDistance X R b ψ v T
  have hmD := (minimum_le X R b ψ v T t ht).trans (hdist X Y R hX hY b hb ψ (v + t))
  have hYlog : Real.log (Real.log Y) = -Real.log u := log_at_exp_cutoff
  have hlogM : 0 ≤ Real.log (M * u) :=
    Real.log_nonneg (by have := (div_le_iff₀ hM).mp hMu; linarith [mul_comm M u])
  have hmax :
      max 0 (Real.log (Real.log X) - Real.log (Real.log Y)) ≤ Real.log 2 + Real.log (M * u) := by
    apply max_le (by linarith [Real.log_nonneg (show 1 ≤ (2 : ℝ) by norm_num)])
    have h := Real.log_le_log (Real.log_pos (by linarith : 1 < X)) hLM
    rw [Real.log_mul (by norm_num) hM.ne'] at h
    rw [hYlog, Real.log_mul hM.ne' hu.ne']
    linarith
  have hdist0 : 0 ≤ roughDistanceSq Y R b ψ (v + t) := by
    classical
    simp only [roughDistanceSq, Finset.sum_filter]
    exact Finset.sum_nonneg fun p hp => (distance_bounds R hb ψ (v + t) p
      (mem_primesUpTo Y p |>.mp hp).1.pos).1
  have hyu : Real.log Y * roughDensity R = roughDensity R / u := by
    dsimp [Y]; rw [Real.log_exp]; ring
  have hx := (abs_le.mp hlog).2
  have hbandhi := (abs_le.mp hband).2
  rw [hyu] at hbandhi
  have hlogbase : Real.log ‖dirichletSeries g (↑(1 + u))‖ ≤
      (K + B + D + 2 * Real.log 2) + Real.log (roughDensity R / u) := by
    linarith [Real.log_nonneg (show 1 ≤ (2 : ℝ) by norm_num)]
  have hlogsmall : Real.log ‖dirichletSeries g (↑(1 + u))‖ ≤
      (K + B + D + 2 * Real.log 2) + Real.log (roughDensity R / u) +
        (2 * Real.log (M * u) - m) := by
    change m ≤ _ at hmD
    linarith
  rw [mul_min_of_nonneg _ _ (show 0 ≤ C * (roughDensity R / u) by dsimp [C]; positivity)]
  apply le_min
  · have h := Real.exp_le_exp.mpr hlogbase
    rw [Real.exp_log (norm_pos_iff.mpr hne), Real.exp_add, Real.exp_log (div_pos hd hu)] at h
    simpa only [mul_one] using h
  · have h := Real.exp_le_exp.mpr hlogsmall
    rw [Real.exp_log (norm_pos_iff.mpr hne), Real.exp_add, Real.exp_add
      (K + B + D + 2 * Real.log 2), Real.exp_log (div_pos hd hu), Real.exp_sub,
      show 2 * Real.log (M * u) = Real.log ((M * u) ^ 2) by rw [Real.log_pow]; norm_num,
      Real.exp_log (by positivity : 0 < (M * u) ^ 2)] at h
    have hphase : Real.exp (-m / 2) ^ 2 = (Real.exp m)⁻¹ := by
      rw [pow_two, ← Real.exp_add, ← Real.exp_neg]
      congr 1
      ring
    rw [show (M * Real.exp (-m / 2) * u) ^ 2 = (M * u) ^ 2 * Real.exp (-m / 2) ^ 2 by ring,
      hphase, ← div_eq_mul_inv]
    exact h


open MeasureTheory intervalIntegral LongConvolutionSpec GhalSpec

private theorem inv_square_integral {a b r k : ℝ} (ha : 0 < a) (hab : a ≤ b) (hr : 0 ≤ r) :
    IntervalIntegrable (fun u => k / (u + r) ^ 2) volume a b ∧
      (∫ u in a..b, k / (u + r) ^ 2) = k / (a + r) - k / (b + r) := by
  have hpos (x : ℝ) (hx : x ∈ uIcc a b) : 0 < x + r := by
    rw [uIcc_of_le hab] at hx
    linarith [hx.1]
  have hi : IntervalIntegrable (fun u => k / (u + r) ^ 2) volume a b :=
    (continuousOn_const.div ((continuous_id.add continuous_const).pow 2).continuousOn
      (fun x hx => pow_ne_zero _ (hpos x hx).ne')).intervalIntegrable
  refine ⟨hi, ?_⟩
  have hderiv (x : ℝ) (hx : x ∈ uIcc a b) :
      HasDerivAt (fun x => -(k / (x + r))) (k / (x + r) ^ 2) x := by
    have h := ((hasDerivAt_id x).add_const r).inv (hpos x hx).ne'
    convert h.const_mul (-k) using 1 <;> simp [div_eq_mul_inv]
  rw [integral_eq_sub_of_hasDerivAt hderiv hi]
  ring

private theorem reciprocal_square_small {u r : ℝ} (hu : 0 < u) (hr : 0 ≤ r) (hru : r ≤ u) :
    1 / u ^ 2 ≤ 4 / (u + r) ^ 2 := by
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have hsq := pow_le_pow_left₀ (show 0 ≤ u + r by positivity) (show u + r ≤ 2 * u by linarith) 2
  nlinarith

private theorem reciprocal_square_min {u B : ℝ} (hu : 0 < u) (hB : 0 < B) :
    min 1 ((B * u) ^ 2) / u ^ 2 ≤ 4 / (u + 1 / B) ^ 2 := by
  have hr : 0 < 1 / B := one_div_pos.mpr hB
  by_cases h : 1 / B ≤ u
  · exact (div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)).trans
      (reciprocal_square_small hu hr.le h)
  · have hs := reciprocal_square_small hr hu.le (le_of_not_ge h)
    rw [show u + 1 / B = 1 / B + u by ring]
    have hm : (B * u) ^ 2 / u ^ 2 = 1 / (1 / B) ^ 2 := by field_simp
    exact (div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)).trans (hm ▸ hs)

private theorem integral_envelope {M T R δ B C D : ℝ} (hM : 1 ≤ M) (hT : 0 < T)
    (hR : 0 < Real.log R) (hδ : 0 ≤ δ) (hB : 0 < B) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (g : ℝ → ℝ) (h0 : ∀ u ∈ Icc (1 / M) 1, 0 ≤ g u)
    (hg : ∀ u ∈ Icc (1 / M) 1,
      g u ≤ (C / T) / (u + 0) ^ 2 +
        (4 * C) / (u + 1 / Real.log R) ^ 2 +
        (4 * D * δ) / (u + 1 / B) ^ 2) :
    (∫ u in (1 / M)..1, g u) ≤ C * M / T + 4 * C * Real.log R + 4 * D * δ * B := by
  have hM' : 0 < M := by linarith
  have ha : 0 < 1 / M := one_div_pos.mpr hM'
  have hab : 1 / M ≤ 1 := (div_le_one hM').mpr hM
  let f₁ (u : ℝ) := (C / T) / (u + 0) ^ 2
  let f₂ (u : ℝ) := (4 * C) / (u + 1 / Real.log R) ^ 2
  let f₃ (u : ℝ) := (4 * D * δ) / (u + 1 / B) ^ 2
  obtain ⟨h₁, v₁⟩ := inv_square_integral (k := C / T) ha hab (show 0 ≤ 0 by rfl)
  obtain ⟨h₂, v₂⟩ := inv_square_integral (k := 4 * C) ha hab (one_div_nonneg.mpr hR.le)
  obtain ⟨h₃, v₃⟩ := inv_square_integral (k := 4 * D * δ) ha hab (one_div_nonneg.mpr hB.le)
  have hcomp : (∫ u in (1 / M)..1, g u) ≤ ∫ u in (1 / M)..1, f₁ u + f₂ u + f₃ u := by
    rw [integral_of_le hab, integral_of_le hab]
    refine integral_mono_of_nonneg ?_ ((h₁.add h₂).add h₃).1 ?_
    · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc : MeasurableSet (Ioc (1 / M) 1))]
        with u hu
      exact h0 u (Ioc_subset_Icc_self hu)
    · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc : MeasurableSet (Ioc (1 / M) 1))]
        with u hu
      exact hg u (Ioc_subset_Icc_self hu)
  refine hcomp.trans ?_
  rw [integral_add (h₁.add h₂) h₃, integral_add h₁ h₂]
  have hsimple : (∫ u in (1 / M)..1, f₁ u) ≤ C * M / T := by
    change (∫ u in (1 / M)..1, (C / T) / (u + 0) ^ 2) ≤ _
    rw [v₁, add_zero, add_zero, div_one, div_div_eq_mul_div, div_one]
    linarith [show C / T * M = C * M / T by ring, show 0 ≤ C / T by positivity]
  have htwo : (∫ u in (1 / M)..1, f₂ u) ≤ 4 * C * Real.log R := by
    change (∫ u in (1 / M)..1, (4 * C) / (u + 1 / Real.log R) ^ 2) ≤ _
    rw [v₂]
    refine (sub_le_self _ (by positivity)).trans ?_
    calc
      _ ≤ (4 * C) / (1 / Real.log R) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      _ = _ := by rw [div_div_eq_mul_div, div_one]
  have hthree : (∫ u in (1 / M)..1, f₃ u) ≤ 4 * D * δ * B := by
    change (∫ u in (1 / M)..1, (4 * D * δ) / (u + 1 / B) ^ 2) ≤ _
    rw [v₃]
    refine (sub_le_self _ (by positivity)).trans ?_
    calc
      _ ≤ (4 * D * δ) / (1 / B) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      _ = _ := by rw [div_div_eq_mul_div, div_one]
  linarith


private theorem height_ratio_bounds {c t : ℝ} (hc : 1 ≤ c) (F : ℂ) :
    ‖F / vertical c t‖ ≤ ‖F‖ ∧
      ∀ T : ℝ, 0 < T → T ≤ |t| → ‖F / vertical c t‖ ≤ ‖F‖ / T := by
  have hc' : 1 ≤ ‖vertical c t‖ := hc.trans (by simpa only [vertical_re] using Complex.re_le_norm (vertical c t))
  have ht' : |t| ≤ ‖vertical c t‖ := by
    simpa [vertical, Complex.mul_im] using Complex.abs_im_le_norm (vertical c t)
  rw [norm_div]
  exact ⟨div_le_self (norm_nonneg _) hc', fun T hT h => div_le_div_of_nonneg_left
    (norm_nonneg _) hT (h.trans ht')⟩

theorem rough_halasz_conditional (hhal : halaszBoundStatement) :
    roughHalaszStatement := by
  obtain ⟨K, Z₀, hK, hZ₀, hhal⟩ := hhal
  obtain ⟨C, hC, htriv⟩ := rough_series_trivial
  obtain ⟨D, hD, hsens⟩ := rough_series_sensitive
  obtain ⟨A, _, hband⟩ := prime_band_approximation
  have hlarge := Real.tendsto_log_atTop.eventually_ge_atTop (2 * max 1 (Real.log Z₀))
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp (model_eventually.and hlarge)
  let P := C + 8 * C + 4 * D + 4
  refine ⟨K * P, max 2 X₀, by dsimp [P]; positivity, le_max_left _ _, ?_⟩
  intro X hX b hb hm hcases q inst ψ _ _ Z v T hZ hT hTall
  have ⟨⟨hX2, hl, h5, _⟩, hlarge⟩ := hX₀ X ((le_max_right _ _).trans hX)
  have hXpos : 0 < X := by linarith
  have hZpos : 0 < Z := (positive_model_lower hXpos).trans_le hZ.1
  have hUpos := positive_model_upper hXpos
  have hlogs := model_logs hXpos
  let L := modelLog X
  let M := Real.log Z
  let R := modelCutoff X
  let δ := roughDensity R
  let a := Real.exp (-minimumDistance X R b ψ v T / 2)
  let B := M * a
  have hL : 0 < L := Real.log_pos (by linarith)
  have hLlarge : 2 * max 1 (Real.log Z₀) ≤ L := hlarge
  have hLtwo : 2 ≤ L := by
    simpa only [mul_one] using
      (mul_le_mul_of_nonneg_left (le_max_left (1 : ℝ) (Real.log Z₀))
        (show 0 ≤ (2 : ℝ) by norm_num)).trans hLlarge
  have hMlow : L - modelLogLog X ^ 5 ≤ M := by
    rw [← hlogs.1]
    exact Real.log_le_log (positive_model_lower hXpos) hZ.1
  have hMhigh : M ≤ L + modelLogLog X ^ 5 := by
    rw [← hlogs.2]
    exact Real.log_le_log hZpos hZ.2
  have hLM : L / 2 ≤ M := by change _ ≤ L / 10 at h5; linarith
  have hML : M ≤ 2 * L := by change _ ≤ L / 10 at h5; linarith
  have hM1 : 1 ≤ M := by linarith
  have hM : 0 < M := by linarith
  have hZZ₀ : Z₀ ≤ Z := (Real.log_le_log_iff (by linarith) hZpos).mp (by
    change Real.log Z₀ ≤ M
    linarith [le_max_right 1 (Real.log Z₀)])
  have ⟨hR, _, hRX⟩ := cutoff_bounds hX2 hl h5
  have hδ : 0 < δ := (hband X R hR hRX).1
  have hRlog : 0 < Real.log R := Real.log_pos (by linarith)
  have ha : 0 < a := Real.exp_pos _
  have hB : 0 < B := mul_pos hM ha
  have hTpos : 0 < T := by linarith
  have hlogM : Real.log M ≤ 2 * modelLogLog X := by
    have h := Real.log_le_log hM hML
    rw [Real.log_mul (by norm_num) hL.ne'] at h
    change Real.log M ≤ Real.log 2 + modelLogLog X at h
    linarith [Real.log_le_sub_one_of_pos (show 0 < (2 : ℝ) by norm_num)]
  have hterms : 0 ≤ δ * a ∧ 0 ≤ 1 / T ∧ 0 ≤ (Real.log R + modelLogLog X) / L :=
    ⟨by positivity, by positivity, by positivity⟩
  rcases hcases with h1 | hzero
  · let f := twisted R b ψ v
    let H (u t : ℝ) := ‖dirichletSeries f (vertical (1 + u) t) / vertical (1 + u) t‖
    let g (u : ℝ) := heightMaximum M (H u) / u
    have hmean : ‖twistedRoughSum R Z b ψ v‖ / Z ≤
        K * ((1 / M) * (∫ u in (1 / M)..1, g u) + Real.log M / M) := by
      exact hhal Z hZZ₀ f (twisted_bounded R hb ψ v) (twisted_mul R hm ψ v) (twisted_one R h1 ψ v)
    have hn : (Icc (-M) M).Nonempty := ⟨0, by simp [hM.le]⟩
    let E (u : ℝ) := C / T / (u + 0) ^ 2 + 4 * C / (u + 1 / Real.log R) ^ 2 +
      4 * D * δ / (u + 1 / B) ^ 2
    have hpoint (u : ℝ) (hu : u ∈ Icc (1 / M) 1) (t : ℝ) : H u t / u ≤ E u := by
      have hu₀ : 0 < u := (one_div_pos.mpr hM).trans_le hu.1
      have hor := height_ratio_bounds (c := 1 + u) (t := t) (by linarith : 1 ≤ 1 + u)
        (dirichletSeries f (vertical (1 + u) t))
      have ht₀ := htriv R b hb hm h1 ψ v u t hu₀ hu.2
      have ht₁ : H u t ≤ C / u := hor.1.trans ht₀
      have h₁ : 0 ≤ C / T / (u + 0) ^ 2 := by positivity
      have h₂ : 0 ≤ 4 * C / (u + 1 / Real.log R) ^ 2 := by positivity
      have h₃ : 0 ≤ 4 * D * δ / (u + 1 / B) ^ 2 := by positivity
      by_cases ht : |t| ≤ T
      · by_cases huR : u * Real.log R ≤ 1
        · have hbnd := hsens X R M T hX2 hR hM (show L ≤ 2 * M by linarith) b hb hm h1 ψ v u t
            hu₀ hu.2 hu.1 huR ht
          have h := hor.1.trans hbnd
          have hr := reciprocal_square_min hu₀ hB
          calc
            H u t / u ≤ (D * (δ / u) * min 1 ((B * u) ^ 2)) / u :=
              div_le_div_of_nonneg_right h hu₀.le
            _ = (D * δ) * (min 1 ((B * u) ^ 2) / u ^ 2) := by ring
            _ ≤ _ := by
              have hh := mul_le_mul_of_nonneg_left hr (show 0 ≤ D * δ by positivity)
              dsimp [E]
              rw [show 4 * D * δ / (u + 1 / B) ^ 2 = D * δ * (4 / (u + 1 / B) ^ 2) by ring]
              linarith
        · have huR' : 1 / Real.log R ≤ u := (div_le_iff₀ hRlog).mpr (le_of_not_ge huR)
          have hr := reciprocal_square_small hu₀ (one_div_nonneg.mpr hRlog.le) huR'
          calc
            H u t / u ≤ (C / u) / u := div_le_div_of_nonneg_right ht₁ hu₀.le
            _ = C * (1 / u ^ 2) := by ring
            _ ≤ _ := by
              have hh := mul_le_mul_of_nonneg_left hr hC.le
              dsimp [E]
              rw [show 4 * C / (u + 1 / Real.log R) ^ 2 = C * (4 / (u + 1 / Real.log R) ^ 2) by ring]
              linarith
      · have h := (hor.2 T hTpos (le_of_not_ge ht)).trans
          (div_le_div_of_nonneg_right ht₀ hTpos.le)
        calc
          H u t / u ≤ ((C / u) / T) / u := div_le_div_of_nonneg_right h hu₀.le
          _ = C / T / (u + 0) ^ 2 := by ring
          _ ≤ E u := by dsimp [E]; linarith
    have htop (u : ℝ) (hu : u ∈ Icc (1 / M) 1) : heightMaximum M (H u) ≤ E u * u := by
      have hu₀ := (one_div_pos.mpr hM).trans_le hu.1
      apply csSup_le (hn.image (H u))
      rintro _ ⟨t, ht, rfl⟩
      exact (div_le_iff₀ hu₀).mp (hpoint u hu t)
    have hg (u : ℝ) (hu : u ∈ Icc (1 / M) 1) : g u ≤ E u := by
      exact (div_le_iff₀ ((one_div_pos.mpr hM).trans_le hu.1)).mpr (htop u hu)
    have hg0 (u : ℝ) (hu : u ∈ Icc (1 / M) 1) : 0 ≤ g u := by
      apply div_nonneg _ ((one_div_pos.mpr hM).trans_le hu.1).le
      have hBd : BddAbove (H u '' Icc (-M) M) := ⟨E u * u, by
        rintro _ ⟨t, ht, rfl⟩
        exact (div_le_iff₀ ((one_div_pos.mpr hM).trans_le hu.1)).mp (hpoint u hu t)⟩
      exact (norm_nonneg _).trans (le_csSup hBd
        (mem_image_of_mem (H u) (show 0 ∈ Icc (-M) M by simp [hM.le])))
    have hi := integral_envelope hM1 hTpos hRlog hδ.le hB hC.le hD.le g hg0 hg
    have hmain : (1 / M) * (∫ u in (1 / M)..1, g u) ≤
        C / T + 8 * C * (Real.log R / L) + 4 * D * (δ * a) := by
      refine (mul_le_mul_of_nonneg_left hi (by positivity)).trans ?_
      have hrel : Real.log R / M ≤ 2 * (Real.log R / L) := by
        rw [show 2 * (Real.log R / L) = Real.log R / (L / 2) by ring]
        exact div_le_div_of_nonneg_left hRlog.le (by positivity) hLM
      calc
        _ = C / T + 4 * C * (Real.log R / M) + 4 * D * (δ * a) := by
          dsimp [B]
          field_simp
        _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left hrel (show 0 ≤ 4 * C by positivity)]
    have herr : Real.log M / M ≤ 4 * (modelLogLog X / L) := by
      calc
        _ ≤ 2 * modelLogLog X / M := div_le_div_of_nonneg_right hlogM hM.le
        _ ≤ 2 * modelLogLog X / (L / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hLM
        _ = _ := by ring
    change ‖twistedRoughSum R Z b ψ v‖ / Z ≤
      K * P * (δ * a + 1 / T + (Real.log R + modelLogLog X) / L)
    rw [mul_assoc]
    refine hmean.trans (mul_le_mul_of_nonneg_left ?_ hK.le)
    change _ ≤ P * (δ * a + 1 / T + (Real.log R + modelLogLog X) / L)
    have hRsmall : Real.log R / L ≤ (Real.log R + modelLogLog X) / L :=
      div_le_div_of_nonneg_right (by linarith) hL.le
    have hlsmall : modelLogLog X / L ≤ (Real.log R + modelLogLog X) / L :=
      div_le_div_of_nonneg_right (by linarith) hL.le
    calc
      _ ≤ C * (1 / T) + 8 * C * (Real.log R / L) + 4 * D * (δ * a) +
          4 * (modelLogLog X / L) := by rw [mul_one_div]; linarith
      _ ≤ P * (δ * a) + P * (1 / T) + P * ((Real.log R + modelLogLog X) / L) := by
        have hP₁ : 4 * D ≤ P := by dsimp [P]; linarith
        have hP₂ : C ≤ P := by dsimp [P]; linarith
        have hP₃ : 8 * C + 4 ≤ P := by dsimp [P]; linarith
        have h₁ := mul_le_mul_of_nonneg_right hP₁ hterms.1
        have h₂ := mul_le_mul_of_nonneg_right hP₂ hterms.2.1
        have h₃ := mul_le_mul_of_nonneg_right hP₃ hterms.2.2
        linarith [mul_le_mul_of_nonneg_left hRsmall (show 0 ≤ 8 * C by positivity),
          mul_le_mul_of_nonneg_left hlsmall (show 0 ≤ (4 : ℝ) by norm_num),
          add_mul (8 * C) 4 ((Real.log R + modelLogLog X) / L)]
      _ = _ := by ring
  · have hz : twistedRoughSum R Z b ψ v = 0 := by
      classical
      unfold twistedRoughSum
      apply Finset.sum_eq_zero
      intro n hn
      simp [roughCoefficients, hzero n (Finset.mem_Icc.mp hn).1]
    change ‖twistedRoughSum R Z b ψ v‖ / Z ≤
      K * P * (δ * a + 1 / T + (Real.log R + modelLogLog X) / L)
    rw [hz, norm_zero, zero_div]
    exact mul_nonneg (by dsimp [P]; positivity)
      (add_nonneg (add_nonneg hterms.1 hterms.2.1) hterms.2.2)

end

end LocalUniformity.Rough

theorem _root_.«LocalUniformity».«Rough».«rough_halasz» : _root_.«LocalUniformity».«RoughSpec».«roughHalaszStatement» :=
  @_root_.«LocalUniformity».«Rough».«rough_halasz_conditional» (@_root_.«LocalUniformity».«Ghal».«halasz_bound»)
theorem _root_.«LocalUniformity».«Rough».«rough_log» : _root_.«LocalUniformity».«RoughSpec».«roughLogStatement» :=
  @_root_.«LocalUniformity».«Rough».«rough_log_conditional»
theorem _root_.«LocalUniformity».«Rough».«rough_stability» : _root_.«LocalUniformity».«RoughSpec».«roughStabilityStatement» :=
  @_root_.«LocalUniformity».«Rough».«rough_stability_conditional» (@_root_.«LocalUniformity».«Gstable».«stability»)
