import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Mass
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.TerminalData
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Bands
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Gram
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open Filter MeasureTheory Set Function
open scoped BigOperators ContDiff Topology

namespace LocalUniformity.Mass

open TerminalDataSpec MassSpec
open private band_coefficients polynomial_error twist_exp from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Gram

noncomputable section

private theorem cutoff_exists : ∃ Φ, GramSpec.Cutoff Φ := by
  let f : ContDiffBump (3 / 2 : ℝ) := ⟨1 / 2, 3 / 4, by norm_num, by norm_num⟩
  refine ⟨f, f.contDiff, f.hasCompactSupport, ?_, (fun _ => f.nonneg), ?_⟩
  · rw [f.tsupport_eq]
    intro x hx
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hx
    change -(3 / 4 : ℝ) ≤ x - 3 / 2 ∧ x - 3 / 2 ≤ 3 / 4 at hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · intro x hx
    rw [f.one_of_mem_closedBall]
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    exact ⟨by change -(1 / 2 : ℝ) ≤ x - 3 / 2; linarith [hx.1],
      by change x - 3 / 2 ≤ (1 / 2 : ℝ); linarith [hx.2]⟩

private theorem rho_eq : rho = 1 / 96 := by
  norm_num [rho, WidthSpec.rho0, WidthSpec.delta, min_def]

private theorem exponents {t : TerminalParameters} (ht : IsBandParameters t) :
    1 ≤ t.b₁ ∧ 0 < t.B ∧ 0 ≤ t.C ∧ 0 ≤ t.C₁ + 3 ∧
      1 < t.b₁ * (rho / 2) := by
  obtain ⟨hg, hc, hc₁, hb, h01, h12, h2B⟩ := ht
  rw [rho_eq] at hb ⊢
  unfold G₀ at hb
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

private theorem band_bounds {t : TerminalParameters} (ht : IsBandParameters t) {X : ℝ}
    (hL : 1 ≤ SpScaleSpec.L X) {j : Fin 2} {p : ℕ} (hp : p ∈ band t X j) :
    p.Prime ∧ primeMin t X < (p : ℝ) ∧ (p : ℝ) ≤ SpScaleSpec.L X ^ t.B := by
  obtain ⟨_, _, _, _, h01, h12, h2B⟩ := ht
  by_cases hj : j = 0
  · rw [band, ite_eq_left hj, SpecdefSpec.logPrimeBand, mem_completePrimeBand] at hp
    exact ⟨hp.1, hp.2.1, hp.2.2.trans (Real.rpow_le_rpow_of_exponent_le hL (by linarith))⟩
  · rw [band, ite_eq_right hj, SpecdefSpec.logPrimeBand, mem_completePrimeBand] at hp
    exact ⟨hp.1, (Real.rpow_le_rpow_of_exponent_le hL (by linarith)).trans_lt hp.2.1, hp.2.2⟩

private theorem block_bounds {t : TerminalParameters} (ht : IsBandParameters t) {X : ℝ}
    (hL : 1 ≤ SpScaleSpec.L X) {j : Fin 2} {k : ℕ} (hk : k ∈ dyadicBlocks t X j) :
    primeMin t X / 2 ≤ (2 : ℝ) ^ k ∧ (2 : ℝ) ^ k ≤ SpScaleSpec.L X ^ t.B := by
  obtain ⟨p, hp⟩ := (TerminalData.mem_dyadicBlocks t X j k).mp hk
  obtain ⟨hp, hl, hu⟩ := Finset.mem_filter.mp hp
  obtain ⟨_, hl', hu'⟩ := band_bounds ht hL hp
  constructor <;> linarith

private theorem reciprocal_logs {t : TerminalParameters} (ht : IsBandParameters t) {X : ℝ}
    (hL : 4 ≤ SpScaleSpec.L X) (j : Fin 2) :
    (∑ k ∈ dyadicBlocks t X j, (Real.log ((2 : ℝ) ^ k))⁻¹) ≤
      2 * (t.B + 1) / Real.log 2 := by
  let L := SpScaleSpec.L X
  have hL1 : 1 ≤ L := by linarith
  have hlog : 0 < Real.log L := Real.log_pos (by linarith)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogL2 : 2 * Real.log 2 ≤ Real.log L := by
    have h := Real.log_le_log (show (0 : ℝ) < 2 ^ (2 : ℕ) by norm_num)
      (show (2 : ℝ) ^ (2 : ℕ) ≤ L by norm_num; exact hL)
    simpa [Real.log_pow] using h
  have hbounds (k) (hk : k ∈ dyadicBlocks t X j) :
      Real.log L / 2 ≤ Real.log ((2 : ℝ) ^ k) ∧
        (k : ℝ) ≤ t.B * Real.log L / Real.log 2 := by
    obtain ⟨hl, hu⟩ := block_bounds ht hL1 hk
    have hp : L ≤ primeMin t X := by
      rw [primeMin, ← Real.rpow_one L]
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hL1 (exponents ht).1
    have hl' := Real.log_le_log (show 0 < L / 2 by positivity) (show L / 2 ≤ (2 : ℝ) ^ k by linarith)
    have hu' := Real.log_le_log (show 0 < (2 : ℝ) ^ k by positivity) hu
    rw [Real.log_div (by positivity) (by norm_num)] at hl'
    rw [Real.log_pow, Real.log_rpow (show 0 < L by positivity)] at hu'
    exact ⟨by linarith, (le_div_iff₀ hlog2).mpr hu'⟩
  let R := t.B * Real.log L / Real.log 2
  have hcard : ((dyadicBlocks t X j).card : ℝ) ≤ R + 1 := by
    have hsub : dyadicBlocks t X j ⊆ Finset.range (⌊R⌋₊ + 1) := by
      intro k hk
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (hbounds k hk).2))
    have hc := Finset.card_le_card hsub
    rw [Finset.card_range] at hc
    have hc' : ((dyadicBlocks t X j).card : ℝ) ≤ (⌊R⌋₊ : ℝ) + 1 := by exact_mod_cast hc
    have hR : 0 ≤ R := by dsimp [R]; have := (exponents ht).2.1; positivity
    linarith [Nat.floor_le hR]
  calc
    _ ≤ ∑ _k ∈ dyadicBlocks t X j, (Real.log L / 2)⁻¹ := by
      apply Finset.sum_le_sum
      intro k hk
      exact inv_anti₀ (by positivity) (hbounds k hk).1
    _ = ((dyadicBlocks t X j).card : ℝ) * (Real.log L / 2)⁻¹ := by simp
    _ ≤ (R + 1) * (Real.log L / 2)⁻¹ :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ ≤ _ := by
      dsimp [R]
      rw [inv_div, ← mul_div_assoc, div_le_div_iff₀ hlog hlog2]
      field_simp [hlog2.ne']
      linarith

private theorem block_polynomial {t : TerminalParameters} (ht : IsBandParameters t) {X U : ℝ}
    (hL : 1 ≤ SpScaleSpec.L X) (hU : 2 ≤ U) (j : Fin 2)
    (a : ArithmeticSequence) (ha : PrimeCoefficientsBounded a) :
    ∃ c : ℕ → ℂ, (∀ p ∈ GramSpec.primeBand U false true, ‖c p‖ ≤ 1) ∧
      ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (v : ℝ),
        GramSpec.bandSum U false true c χ (-v) =
          (U : ℂ) * primePolynomial t X j U a χ v := by
  classical
  let c (p : ℕ) : ℂ := if p ∈ band t X j then (U : ℂ) / (p : ℂ) * a p else 0
  have hsub : blockBand t X j U ⊆ GramSpec.primeBand U false true := by
    intro p hp
    obtain ⟨hp, hl, hu⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨(mem_primesUpTo _ _).mpr ⟨(band_bounds ht hL hp).1, hu⟩, hl, hu⟩
  refine ⟨c, ?_, ?_⟩
  · intro p hp
    obtain ⟨hp, hl, _⟩ := Finset.mem_filter.mp hp
    by_cases hb : p ∈ band t X j
    · have hpos : (0 : ℝ) < p := by change U < (p : ℝ) at hl; linarith
      simp only [c, ite_eq_left hb, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (show 0 ≤ U by linarith), Complex.norm_natCast]
      calc
        _ ≤ 1 * ‖a p‖ := mul_le_mul_of_nonneg_right ((div_le_one hpos).mpr hl.le) (norm_nonneg _)
        _ ≤ 1 := by simpa using ha p ((mem_primesUpTo _ _).mp hp).1
    · simp [c, hb]
  · intro Q _ χ v
    unfold GramSpec.bandSum primePolynomial
    rw [← Finset.sum_subset hsub (fun p hp hnp => by
      have hn : p ∉ band t X j := fun hb => hnp
        (Finset.mem_filter.mpr ⟨hb, (Finset.mem_filter.mp hp).2⟩)
      simp [c, hn]), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    have hb := (Finset.mem_filter.mp hp).1
    rw [show c p = _ from ite_eq_left hb, twist_exp (band_bounds ht hL hb).1.ne_zero]
    simp only [characterTwist, characterSequence, archimedeanTwist]
    ring


private theorem pointwise_error {t : TerminalParameters}
    {X U : ℝ} (hL : 4 ≤ SpScaleSpec.L X) (hU : 2 ≤ U)
    (hmin : primeMin t X / 2 ≤ U) {Q : ℕ} [NeZero Q] {V B : ℝ}
    (hX : 1 ≤ X) (hV : 0 ≤ V) (hB : 0 ≤ B) (hQ : (Q : ℝ) ≤ X ^ B) (hVB : V ≤ X ^ B) :
    GramSpec.kernelError WidthSpec.delta U Q V / U ≤
      (1 + Real.log 10 + 2 * B) * 258 *
        (SpScaleSpec.L X * primeMin t X ^ (-rho)) := by
  let L := SpScaleSpec.L X
  have hUpos : 0 < U := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hR : 0 < rho := by rw [rho_eq]; norm_num
  have hcoef : 0 ≤ 1 + Real.log 10 + 2 * B := by
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ 10 by norm_num)]
  have hlog : Real.log (2 * U) ≤ (2 * U) ^ (1 / 8 : ℝ) / (1 / 8 : ℝ) :=
    Real.log_le_rpow_div (by linarith) (by norm_num)
  have hlogs : Real.log (2 * U) ^ 2 ≤ 128 * U ^ (1 / 4 : ℝ) := by
    have hsq := pow_le_pow_left₀ (Real.log_nonneg (show 1 ≤ 2 * U by linarith)) hlog 2
    rw [div_pow, ← Real.rpow_mul_natCast (by positivity : 0 ≤ 2 * U)] at hsq
    norm_num at hsq
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hUpos.le] at hsq
    have htwo : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (show (1 / 4 : ℝ) ≤ 1 by norm_num)
    exact hsq.trans (by
      have hh := mul_le_mul_of_nonneg_right htwo (show 0 ≤ U ^ (1 / 4 : ℝ) by positivity)
      linarith)
  have hk : GramSpec.kappa WidthSpec.delta X U ≤ 129 * (L * U ^ (-rho)) := by
    unfold GramSpec.kappa
    change L * U ^ (-rho) + U ^ (-(1 / 2 : ℝ)) * _ ≤ _
    calc
      _ ≤ L * U ^ (-rho) + U ^ (-(1 / 2 : ℝ)) * (128 * U ^ (1 / 4 : ℝ)) := by gcongr
      _ = L * U ^ (-rho) + 128 * U ^ (-(1 / 4 : ℝ)) := by
        rw [show (-(1 / 4 : ℝ)) = -(1 / 2 : ℝ) + 1 / 4 by ring, Real.rpow_add hUpos]
        ring
      _ ≤ L * U ^ (-rho) + 128 * (L * U ^ (-rho)) := by
        have hpow := Real.rpow_le_rpow_of_exponent_le (show 1 ≤ U by linarith)
          (show -(1 / 4 : ℝ) ≤ -rho by rw [rho_eq]; norm_num)
        exact add_le_add_right (mul_le_mul_of_nonneg_left
          (hpow.trans (le_mul_of_one_le_left (by positivity) hL1)) (show 0 ≤ (128 : ℝ) by norm_num)) _
      _ = _ := by ring
  have hp : 0 < primeMin t X := by unfold primeMin; positivity
  have hpu : U ^ (-rho) ≤ 2 * primeMin t X ^ (-rho) := by
    have hm := Real.rpow_le_rpow_of_nonpos (show 0 < primeMin t X / 2 by positivity) hmin
      (show -rho ≤ 0 by linarith)
    rw [Real.div_rpow hp.le (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      div_inv_eq_mul] at hm
    have htwo : (2 : ℝ) ^ rho ≤ 2 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (show rho ≤ 1 by rw [rho_eq]; norm_num)
    exact hm.trans (by rw [mul_comm 2]; gcongr)
  have hE := polynomial_error (Δ := WidthSpec.delta) hX (show 1 ≤ Real.log X from hL1)
    hU hV hB hQ hVB
  calc
    _ ≤ (1 + Real.log 10 + 2 * B) * GramSpec.kappa WidthSpec.delta X U := by
      apply (div_le_iff₀ hUpos).mpr
      exact hE.trans_eq (by ring)
    _ ≤ _ := by
      calc
        _ ≤ (1 + Real.log 10 + 2 * B) * (129 * (L * U ^ (-rho))) := by gcongr
        _ ≤ (1 + Real.log 10 + 2 * B) * (129 * (L * (2 * primeMin t X ^ (-rho)))) := by
          gcongr
        _ = _ := by ring

/-- The Gram bound applied after rescaling the polynomial coefficients by the block size. -/
private theorem block_gram {t : TerminalParameters} (ht : IsBandParameters t)
    {X U V G H : ℝ} (hL : 1 ≤ SpScaleSpec.L X) (hU : 2 ≤ U) (hV : 0 ≤ V)
    (hG : 0 < G) (hH : 0 < H) (Φ : ℝ → ℝ) (hΦ : GramSpec.Cutoff Φ)
    (j : Fin 2) {Q : ℕ} [NeZero Q] (a : ArithmeticSequence) (ha : PrimeCoefficientsBounded a)
    {J : ℕ} (χ : Fin J → DirichletCharacter ℂ Q) (v : Fin J → ℝ)
    (hcnt : ((GramSpec.primeBand U false true).card : ℝ) ≤ H * (U / Real.log U))
    (hgram : ∀ c : ℕ → ℂ,
      (∑ i, ‖∑ p ∈ primesUpTo (3 * U), c p * star (GramSpec.primeVector Φ U (χ i) (-v i) p)‖ ^ 2) ≤
        G * (U + (J : ℝ) * GramSpec.kernelError WidthSpec.delta U Q V) *
          (∑ p ∈ primesUpTo (3 * U), ‖c p‖ ^ 2)) :
    Real.log U * (∑ i, ‖primePolynomial t X j U a (χ i) (v i)‖ ^ 2) ≤
      G * H * (1 + (J : ℝ) * (GramSpec.kernelError WidthSpec.delta U Q V / U)) / Real.log U := by
  have hUpos : 0 < U := by linarith
  have hlog : 0 < Real.log U := Real.log_pos (by linarith)
  obtain ⟨c, hc, hpoly⟩ := block_polynomial ht hL hU j a ha
  obtain ⟨d, hd, hrep⟩ := band_coefficients Φ hΦ U hU false true c hc
  have hg := hgram d
  simp only [hrep, hpoly, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hUpos,
    mul_pow, ← Finset.mul_sum] at hg
  have hnon : 0 ≤ G * (U + (J : ℝ) * GramSpec.kernelError WidthSpec.delta U Q V) := by
    unfold GramSpec.kernelError
    have hQ : (1 : ℝ) ≤ Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
    have hl : 0 ≤ Real.log (2 * (Q : ℝ) * (3 + 2 * V)) := Real.log_nonneg (by nlinarith)
    positivity
  have hd' : (∑ p ∈ primesUpTo (3 * U), ‖d p‖ ^ 2) ≤ H * U / Real.log U ^ 2 := by
    calc
      _ ≤ H * (U / Real.log U) / Real.log U := hd.trans (div_le_div_of_nonneg_right hcnt hlog.le)
      _ = _ := by ring
  have hg' := hg.trans (mul_le_mul_of_nonneg_left hd' hnon)
  apply (mul_le_mul_iff_right₀ (show 0 < U ^ 2 / Real.log U by positivity)).mp
  convert hg' using 1 <;> field_simp

/-- Each sample contributes at least the squared exceptional threshold on one block. -/
private theorem threshold_lower {t : TerminalParameters} {X Y : ℝ}
    {Q : ℕ} [NeZero Q] {a : ArithmeticSequence} {J : ℕ} (χ : Fin J → DirichletCharacter ℂ Q)
    (v : Fin J → ℝ) (hv : ∀ i, v i ∈ exceptionalFrequencies t X Y a (χ i))
    (hL : 1 ≤ SpScaleSpec.L X)
    (hblock : ∀ k ∈ dyadicBlocks t X 0, 1 ≤ Real.log ((2 : ℝ) ^ k)) :
    (J : ℝ) * (primeMin t X ^ (-ν₀)) ^ 2 ≤ separatedMass t X a χ v 0 := by
  classical
  have hp : 0 < primeMin t X := Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one hL) _
  unfold MassSpec.separatedMass
  simp_rw [Finset.mul_sum, Finset.sum_comm (s := dyadicBlocks t X 0)]
  calc
    _ = ∑ _i : Fin J, (primeMin t X ^ (-ν₀)) ^ 2 := by simp
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      obtain ⟨k, hk, hki⟩ := (hv i).2
      exact (pow_le_pow_left₀ (by positivity) hki 2).trans
        ((le_mul_of_one_le_left (sq_nonneg _) (hblock k hk)).trans
          (Finset.single_le_sum
            (f := fun l => Real.log ((2 : ℝ) ^ l) * ‖primePolynomial t X 0 ((2 : ℝ) ^ l) a (χ i) (v i)‖ ^ 2)
            (fun l hl => mul_nonneg (zero_le_one.trans (hblock l hl)) (sq_nonneg _)) hk))

private theorem large_scale {t : TerminalParameters} (ht : IsBandParameters t) {E P : ℝ}
    (hE : 0 < E) :
    ∀ᶠ X : ℝ in atTop, 1 ≤ X ∧ 4 ≤ SpScaleSpec.L X ∧
      max P (Real.exp 1) ≤ primeMin t X / 2 ∧
      E * (SpScaleSpec.L X * primeMin t X ^ (-rho)) ≤
        (primeMin t X ^ (-ν₀)) ^ 2 / 2 := by
  have hex := exponents ht
  have hL := Real.tendsto_log_atTop
  have hpow := (tendsto_rpow_atTop (show 0 < t.b₁ by linarith [hex.1])).comp hL
  have hsmall : 0 < t.b₁ * (rho - 2 * ν₀) - 1 := by
    unfold ν₀
    have hr : 0 < rho := by rw [rho_eq]; norm_num
    nlinarith [hex.2.2.2.2, mul_pos (show 0 < t.b₁ by linarith [hex.1]) hr]
  have hlim := (tendsto_rpow_neg_atTop hsmall).comp hL
  filter_upwards [eventually_ge_atTop (1 : ℝ), hL.eventually_ge_atTop 4,
    hpow.eventually_ge_atTop (2 * max P (Real.exp 1)),
    hlim.eventually_le_const (show 0 < (2 * E)⁻¹ by positivity)] with X hX hLX hPX hsmallX
  refine ⟨hX, hLX, by change 2 * max P (Real.exp 1) ≤ primeMin t X at hPX; linarith, ?_⟩
  let L := SpScaleSpec.L X
  have hLp : 0 < L := by change 0 < Real.log X; linarith
  have heq : L ^ (-(t.b₁ * (rho - 2 * ν₀) - 1)) * ((L ^ t.b₁) ^ (-ν₀)) ^ 2 =
      L * (L ^ t.b₁) ^ (-rho) := by
    have hc : 0 ≤ L ^ t.b₁ := Real.rpow_nonneg hLp.le _
    rw [← Real.rpow_mul_natCast hc, ← Real.rpow_mul hLp.le, ← Real.rpow_add hLp,
      ← Real.rpow_mul hLp.le]
    conv_rhs =>
      lhs
      rw [← Real.rpow_one L]
    rw [← Real.rpow_add hLp]
    congr 1
    push_cast
    ring
  change L ^ (-(t.b₁ * (rho - 2 * ν₀) - 1)) ≤ (2 * E)⁻¹ at hsmallX
  change E * (L * (L ^ t.b₁) ^ (-rho)) ≤ ((L ^ t.b₁) ^ (-ν₀)) ^ 2 / 2
  rw [← heq]
  have hh : L ^ (-(t.b₁ * (rho - 2 * ν₀) - 1)) * (2 * E) ≤ 1 :=
    (le_div_iff₀ (by positivity : 0 < 2 * E)).mp (by simpa only [one_div] using hsmallX)
  nlinarith [mul_le_mul_of_nonneg_right hh (sq_nonneg ((L ^ t.b₁) ^ (-ν₀)))]


theorem separatedMass : separatedMassStatement := by
  classical
  intro t ht D hD
  obtain ⟨_, hBp, hC, hC₁, _⟩ := exponents ht
  let B := t.C + (1 + D) * (t.C₁ + 3)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let R := 2 * (t.B + 1) / Real.log 2
  have hR : 0 < R := div_pos (by linarith) (Real.log_pos (by norm_num))
  obtain ⟨Φ, hΦ⟩ := cutoff_exists
  obtain ⟨G, hG, hg⟩ := Gram.primeGram WidthSpec.delta (by norm_num [WidthSpec.delta]) le_rfl Φ hΦ
  obtain ⟨_, H, P, _, hH, hP, hcnt⟩ := PrimeEstimates.dyadicPrimes
  let A := G * H * R
  let K := (1 + Real.log 10 + 2 * B) * 258
  have hA : 0 < A := by dsimp [A]; positivity
  have hK : 0 < K := by
    dsimp [K]
    have := Real.log_nonneg (show (1 : ℝ) ≤ 10 by norm_num)
    positivity
  refine ⟨2 * A, by positivity, ?_⟩
  filter_upwards [large_scale ht (E := A * K) (P := P) (by positivity)] with X hXall
  obtain ⟨hX, hL, hmin, herr⟩ := hXall
  intro Y hY₀ hY₁ Q _ hQ a ha J χ v hv hs
  let L := SpScaleSpec.L X
  let V := Y ^ (t.C₁ + 3)
  have hL1 : 1 ≤ L := by linarith
  have hXp : 0 < X := by linarith
  have hYp : 0 < Y := (show 0 < X * L ^ (-D) by positivity).trans_le hY₀
  have hV : 0 ≤ V := Real.rpow_nonneg hYp.le _
  have hLX : L ≤ X := (Real.log_le_sub_one_of_pos hXp).trans (by linarith)
  have hqpow : (Q : ℝ) ≤ X ^ B :=
    hQ.2.trans ((Real.rpow_le_rpow (by positivity) hLX hC).trans
      (Real.rpow_le_rpow_of_exponent_le hX (by dsimp [B]; nlinarith)))
  have hVpow : V ≤ X ^ B := by
    have hYpow : Y ≤ X ^ (1 + D) := by
      rw [Real.rpow_add hXp, Real.rpow_one]
      exact hY₁.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hLX hD) hXp.le)
    calc
      _ ≤ (X ^ (1 + D)) ^ (t.C₁ + 3) := Real.rpow_le_rpow hYp.le hYpow hC₁
      _ ≤ X ^ B := by rw [← Real.rpow_mul hXp.le]; apply Real.rpow_le_rpow_of_exponent_le hX
                      dsimp [B]; linarith
  have hmin' (j : Fin 2) (k : ℕ) (hk : k ∈ dyadicBlocks t X j) :
      max P (Real.exp 1) ≤ (2 : ℝ) ^ k := hmin.trans (block_bounds ht hL1 hk).1
  have hblock (j : Fin 2) (k : ℕ) (hk : k ∈ dyadicBlocks t X j) :
      1 ≤ Real.log ((2 : ℝ) ^ k) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans (hmin' j k hk))
  let e := K * (L * primeMin t X ^ (-rho))
  have hp : 0 < primeMin t X := Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one hL1) _
  have he : 0 ≤ e := by dsimp [e]; positivity
  have hbig (j : Fin 2) :
      MassSpec.separatedMass t X a χ v j ≤ A * (1 + (J : ℝ) * e) := by
    unfold MassSpec.separatedMass
    calc
      _ ≤ ∑ k ∈ dyadicBlocks t X j,
          G * H * (1 + (J : ℝ) * e) * (Real.log ((2 : ℝ) ^ k))⁻¹ := by
        apply Finset.sum_le_sum
        intro k hk
        let U := (2 : ℝ) ^ k
        have hPU : P ≤ U := (le_max_left _ _).trans (hmin' j k hk)
        have hU : 2 ≤ U := hP.trans hPU
        have hcount : ((GramSpec.primeBand U false true).card : ℝ) ≤ H * (U / Real.log U) :=
          (show ((GramSpec.primeBand U false true).card : ℝ) ≤
            (((primesUpTo (2 * U)).filter fun p : ℕ => U ≤ (p : ℝ)).card : ℝ) by
              exact_mod_cast Finset.card_le_card (fun p hp => by
                obtain ⟨hp, hl, _⟩ := Finset.mem_filter.mp hp
                exact Finset.mem_filter.mpr ⟨hp, le_of_lt hl⟩)).trans (hcnt U hPU).2
        have hg' c := hg Q U V J χ (fun i => -v i) c hU hV
          (fun i => by simpa only [abs_neg] using (hv i).1)
          (fun i i' hi hh => by simpa only [neg_sub_neg, abs_sub_comm] using hs i i' hi hh)
        have hh := block_gram ht hL1 hU hV hG hH Φ hΦ j a ha χ v
          hcount hg'
        rw [div_eq_mul_inv] at hh
        refine hh.trans ?_
        have herr' := pointwise_error (t := t) hL hU (block_bounds ht hL1 hk).1 hX hV hB hqpow hVpow
        change GramSpec.kernelError WidthSpec.delta U Q V / U ≤ e at herr'
        have hl := hblock j k hk
        change G * H * (1 + (J : ℝ) * _) * (Real.log U)⁻¹ ≤ _
        gcongr
      _ = G * H * (1 + (J : ℝ) * e) *
          (∑ k ∈ dyadicBlocks t X j, (Real.log ((2 : ℝ) ^ k))⁻¹) := by rw [Finset.mul_sum]
      _ ≤ _ := by
        dsimp only [A]
        calc
          _ ≤ G * H * (1 + (J : ℝ) * e) * R :=
            mul_le_mul_of_nonneg_left (reciprocal_logs ht hL j) (by positivity)
          _ = _ := by ring
  have hlow := (threshold_lower χ v hv hL1 (hblock 0)).trans (hbig 0)
  have herr' : A * e ≤ (primeMin t X ^ (-ν₀)) ^ 2 / 2 := by
    convert herr using 1
    dsimp [e]
    ring
  have hJ := mul_le_mul_of_nonneg_left herr' (Nat.cast_nonneg J)
  intro j
  exact (hbig j).trans (by nlinarith only [hlow, hJ])


private theorem band_mass_lower {b B : ℝ} (hb : 0 < b) (hbB : b < B) :
    ∀ᶠ X : ℝ in atTop, (Real.log B - Real.log b) / 2 ≤
      harmonicMass (SpecdefSpec.logPrimeBand X b B) := by
  classical
  obtain ⟨c, C, hC, hm⟩ := PrimeEstimates.reciprocalMertens
  let d := Real.log B - Real.log b
  have hd : 0 < d := sub_pos.mpr (Real.log_lt_log hb hbB)
  have hL := Real.tendsto_log_atTop
  have hlogL := hL.comp hL
  have hpow := (tendsto_rpow_atTop hb).comp hL
  filter_upwards [hL.eventually_ge_atTop 2, hpow.eventually_ge_atTop 2,
    hlogL.eventually_ge_atTop (4 * C / (b * d))] with X hL₂ hb₂ hh
  let L := SpScaleSpec.L X
  have hLpos : 0 < L := by change 0 < Real.log X; linarith
  have hL1 : 1 ≤ L := by change 1 ≤ Real.log X; linarith
  have hlogLpos : 0 < Real.log L := Real.log_pos (by change 1 < Real.log X; linarith)
  change 2 ≤ L ^ b at hb₂
  have hB₂ : 2 ≤ L ^ B := hb₂.trans (Real.rpow_le_rpow_of_exponent_le hL1 hbB.le)
  have hs : primesUpTo (L ^ b) ⊆ primesUpTo (L ^ B) := by
    intro p hp
    obtain ⟨hp, hpb⟩ := (mem_primesUpTo _ _).mp hp
    exact (mem_primesUpTo _ _).mpr ⟨hp, hpb.trans (Real.rpow_le_rpow_of_exponent_le hL1 hbB.le)⟩
  have hdiff : SpecdefSpec.logPrimeBand X b B = primesUpTo (L ^ B) \ primesUpTo (L ^ b) := by
    ext p
    simp only [SpecdefSpec.logPrimeBand, completePrimeBand, Finset.mem_filter, Finset.mem_sdiff,
      (mem_primesUpTo _ _)]
    constructor
    · rintro ⟨h, hp⟩
      exact ⟨h, fun h' => (not_le_of_gt hp) h'.2⟩
    · rintro ⟨h, hn⟩
      exact ⟨h, lt_of_not_ge fun hh => hn ⟨h.1, hh⟩⟩
  have hbErr : C / Real.log (L ^ b) ≤ d / 4 := by
    rw [Real.log_rpow hLpos]
    apply (div_le_iff₀ (mul_pos hb hlogLpos)).mpr
    have hh' := (div_le_iff₀ (mul_pos hb hd)).mp hh
    change 4 * C ≤ Real.log L * (b * d) at hh'
    nlinarith
  have hBErr : C / Real.log (L ^ B) ≤ d / 4 :=
    (div_le_div_of_nonneg_left hC (Real.log_pos (by linarith))
      (Real.log_le_log (by positivity)
        (Real.rpow_le_rpow_of_exponent_le hL1 hbB.le))).trans hbErr
  have hlogs : Real.log (Real.log (L ^ B)) - Real.log (Real.log (L ^ b)) = d := by
    rw [Real.log_rpow hLpos, Real.log_rpow hLpos, Real.log_mul (by linarith : B ≠ 0) hlogLpos.ne',
      Real.log_mul hb.ne' hlogLpos.ne']
    dsimp [d]
    ring
  rw [hdiff, harmonicMass]
  simp_rw [one_div]
  have hsums := Finset.sum_sdiff (f := fun p : ℕ => (p : ℝ)⁻¹) hs
  have h₁ := (abs_le.mp (hm _ hb₂)).2.trans hbErr
  have h₂ := (abs_le.mp (hm _ hB₂)).1
  change d / 2 ≤ _
  linarith

private theorem continuous_primePolynomial (t : TerminalParameters) (X U : ℝ) (j : Fin 2)
    (a : ArithmeticSequence) {Q : ℕ} [NeZero Q] (χ : DirichletCharacter ℂ Q) :
    Continuous (primePolynomial t X j U a χ) := by
  unfold primePolynomial
  simp only [characterTwist, archimedeanTwist]
  fun_prop

private theorem measurable_exceptional (t : TerminalParameters) (X Y : ℝ)
    (a : ArithmeticSequence) {Q : ℕ} [NeZero Q] (χ : DirichletCharacter ℂ Q) :
    MeasurableSet (exceptionalFrequencies t X Y a χ) := by
  have h : exceptionalFrequencies t X Y a χ =
    {v | |v| ≤ Y ^ (t.C₁ + 3)} ∩
      ⋃ k ∈ (dyadicBlocks t X 0 : Set ℕ),
        {v | primeMin t X ^ (-ν₀) ≤ ‖primePolynomial t X 0 ((2 : ℝ) ^ k) a χ v‖} := by
    ext v
    simp [exceptionalFrequencies]
  rw [h]
  exact (isClosed_le continuous_abs continuous_const).measurableSet.inter
    (MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ =>
      (isClosed_le continuous_const (continuous_primePolynomial t X _ 0 a χ).norm).measurableSet)

/-- Integrate each lattice cell by translating it to the same unit interval. -/
private theorem mesh_integral (f : ℝ → ℝ) (hf : Integrable f) (V : ℝ)
    (hs : ∀ x ∉ Icc (-V) V, f x = 0) :
    (∫ x, f x) = ∫ u in Ico (0 : ℝ) 1, ∑ z ∈ Finset.Icc ⌊-V⌋ ⌊V⌋, f (u + (z : ℝ)) := by
  classical
  let C (z : ℤ) := Ico (z : ℝ) ((z : ℝ) + 1)
  have hu : ⋃ z, C z = univ := by
    ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    exact ⟨⌊x⌋, Int.floor_le x, Int.lt_floor_add_one x⟩
  have hz (z : ℤ) (x : ℝ) (hx : x ∈ C z) : ⌊x⌋ = z :=
    Int.floor_eq_iff.mpr hx
  have hd : Pairwise (Disjoint on C) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun x hi hj => hij ((hz i x hi).symm.trans (hz j x hj))
  have hsum : (∫ x, f x) = ∑' z : ℤ, ∫ x in C z, f x := by
    have h := integral_iUnion (s := C) (fun _ => measurableSet_Ico) hd hf.integrableOn
    simpa only [hu, Measure.restrict_univ] using h
  rw [hsum, tsum_eq_sum (s := Finset.Icc ⌊-V⌋ ⌊V⌋)]
  · rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro z _
      simp only [C, integral_Ico_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (show (z : ℝ) ≤ (z : ℝ) + 1 by linarith),
        ← intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 by norm_num),
        intervalIntegral.integral_comp_add_right, zero_add, add_comm (1 : ℝ)]
    · intro z _
      exact (hf.comp_add_right (z : ℝ)).integrableOn
  · intro z hz'
    calc
      _ = ∫ x in C z, (0 : ℝ) := setIntegral_congr_fun measurableSet_Ico (fun x hx => by
        apply hs
        intro hx'
        exact hz' (Finset.mem_Icc.mpr ⟨(hz z x hx) ▸ Int.floor_mono hx'.1,
          (hz z x hx) ▸ Int.floor_mono hx'.2⟩))
      _ = 0 := by simp
/-- Weighted Cauchy–Schwarz over the blocks, followed by Cauchy–Schwarz over the sample. -/
private theorem finite_joint_bound {ι : Type*} [Fintype ι] (s₁ s₂ : Finset ℕ)
    (w : ℕ → ℝ) (f g : ι → ℕ → ℝ) {R K : ℝ}
    (hw₁ : ∀ k ∈ s₁, 0 < w k) (hw₂ : ∀ k ∈ s₂, 0 < w k)
    (hR₁ : (∑ k ∈ s₁, (w k)⁻¹) ≤ R) (hR₂ : (∑ k ∈ s₂, (w k)⁻¹) ≤ R)
    (hR : 0 ≤ R) (hK : 0 ≤ K)
    (hf : (∑ k ∈ s₁, w k * ∑ i, (f i k) ^ 2) ≤ K)
    (hg : (∑ k ∈ s₂, w k * ∑ i, (g i k) ^ 2) ≤ K) :
    (∑ i, ∑ k ∈ s₁, ∑ l ∈ s₂, f i k * g i l) ≤ R * K := by
  have he (s : Finset ℕ) (a : ι → ℕ → ℝ)
      (hw : ∀ k ∈ s, 0 < w k) (hr : (∑ k ∈ s, (w k)⁻¹) ≤ R)
      (ha : (∑ k ∈ s, w k * ∑ i, (a i k) ^ 2) ≤ K) :
      (∑ i, (∑ k ∈ s, a i k) ^ 2) ≤ R * K := by
    have hh (i : ι) : (∑ k ∈ s, a i k) ^ 2 ≤ R * ∑ k ∈ s, w k * (a i k) ^ 2 := by
      have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s
        (r := a i) (f := fun k => (w k)⁻¹) (g := fun k => w k * (a i k) ^ 2)
        (fun k hk => inv_nonneg.mpr (hw k hk).le)
        (fun k hk => mul_nonneg (hw k hk).le (sq_nonneg _))
        (fun k hk => by rw [← mul_assoc, inv_mul_cancel₀ (hw k hk).ne', one_mul])
      exact hcs.trans (mul_le_mul_of_nonneg_right hr
        (Finset.sum_nonneg fun k hk => mul_nonneg (hw k hk).le (sq_nonneg _)))
    calc
      _ ≤ ∑ i, R * ∑ k ∈ s, w k * (a i k) ^ 2 := Finset.sum_le_sum fun i _ => hh i
      _ = R * ∑ k ∈ s, w k * ∑ i, (a i k) ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        simp_rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left ha hR
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => ∑ k ∈ s₁, f i k) (fun i => ∑ k ∈ s₂, g i k)
  have hh := hcs.trans (mul_le_mul (he s₁ f hw₁ hR₁ hf) (he s₂ g hw₂ hR₂ hg)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) (mul_nonneg hR hK))
  have hsum :
      (∑ i, (∑ k ∈ s₁, f i k) * (∑ l ∈ s₂, g i l)) =
        ∑ i, ∑ k ∈ s₁, ∑ l ∈ s₂, f i k * g i l := by
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  rw [hsum, ← pow_two] at hh
  exact le_of_sq_le_sq hh (mul_nonneg hR hK)

private theorem mesh_sample {t : TerminalParameters} {X Y : ℝ} {Q : ℕ} [NeZero Q]
    (a : ArithmeticSequence) (V u : ℝ) [Fintype (DirichletCharacter ℂ Q)] {R K : ℝ}
    (hR : 0 ≤ R) (hK : 0 ≤ K)
    (hw : ∀ j k, k ∈ dyadicBlocks t X j → 0 < Real.log ((2 : ℝ) ^ k))
    (hr : ∀ j, (∑ k ∈ dyadicBlocks t X j, (Real.log ((2 : ℝ) ^ k))⁻¹) ≤ R)
    (hsep : ∀ (J : ℕ) (χ : Fin J → DirichletCharacter ℂ Q) (v : Fin J → ℝ),
      (∀ i, v i ∈ exceptionalFrequencies t X Y a (χ i)) →
      (∀ i i', i ≠ i' → χ i = χ i' → 1 ≤ |v i - v i'|) →
      ∀ j, MassSpec.separatedMass t X a χ v j ≤ K) :
    (∑ χ : DirichletCharacter ℂ Q, ∑ z ∈ Finset.Icc ⌊-V⌋ ⌊V⌋,
      (exceptionalFrequencies t X Y a χ).indicator
        (fun v => ∑ k ∈ dyadicBlocks t X 0, ∑ l ∈ dyadicBlocks t X 1,
          ‖primePolynomial t X 0 ((2 : ℝ) ^ k) a χ v *
            primePolynomial t X 1 ((2 : ℝ) ^ l) a χ v‖) (u + (z : ℝ))) ≤ R * K := by
  classical
  let S := (Finset.univ.product (Finset.Icc ⌊-V⌋ ⌊V⌋)).filter
    (fun p : DirichletCharacter ℂ Q × ℤ => u + (p.2 : ℝ) ∈ exceptionalFrequencies t X Y a p.1)
  let I := ↥S
  let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  let χ (i : Fin (Fintype.card I)) := (e i).val.1
  let v (i : Fin (Fintype.card I)) := u + ((e i).val.2 : ℝ)
  have hv (i) : v i ∈ exceptionalFrequencies t X Y a (χ i) :=
    (Finset.mem_filter.mp (e i).property).2
  have hdist (i i' : Fin (Fintype.card I)) (hi : i ≠ i') (hc : χ i = χ i') :
      1 ≤ |v i - v i'| := by
    have hz : (e i).val.2 ≠ (e i').val.2 := by
      intro h
      exact hi (e.injective (Subtype.ext (Prod.ext hc h)))
    have hz' : (1 : ℤ) ≤ |(e i).val.2 - (e i').val.2| :=
      Int.add_one_le_iff.mpr (abs_pos.mpr (sub_ne_zero.mpr hz))
    have hzR : (1 : ℝ) ≤ |((e i).val.2 : ℝ) - ((e i').val.2 : ℝ)| := by exact_mod_cast hz'
    simpa [v, add_sub_add_left_eq_sub] using hzR
  have h := finite_joint_bound (dyadicBlocks t X 0) (dyadicBlocks t X 1)
    (fun k => Real.log ((2 : ℝ) ^ k))
    (fun i k => ‖primePolynomial t X 0 ((2 : ℝ) ^ k) a (χ i) (v i)‖)
    (fun i k => ‖primePolynomial t X 1 ((2 : ℝ) ^ k) a (χ i) (v i)‖)
    (hw 0) (hw 1) (hr 0) (hr 1) hR hK
    (hsep _ χ v hv hdist 0) (hsep _ χ v hv hdist 1)
  let g (p : DirichletCharacter ℂ Q × ℤ) :=
    ∑ k ∈ dyadicBlocks t X 0, ∑ l ∈ dyadicBlocks t X 1,
      ‖primePolynomial t X 0 ((2 : ℝ) ^ k) a p.1 (u + (p.2 : ℝ)) *
        primePolynomial t X 1 ((2 : ℝ) ^ l) a p.1 (u + (p.2 : ℝ))‖
  calc
    _ = ∑ p ∈ S, g p := by
      rw [Finset.sum_filter]
      change _ = ∑ p ∈ Finset.univ ×ˢ Finset.Icc ⌊-V⌋ ⌊V⌋,
        if u + (p.2 : ℝ) ∈ exceptionalFrequencies t X Y a p.1 then g p else 0
      rw [Finset.sum_product]
      simp only [g, Set.indicator_apply]
    _ = ∑ i, g (e i).val := by
      rw [← Finset.sum_attach]
      exact (e.sum_comp (fun i : I => g i.val)).symm
    _ ≤ _ := by simpa only [g, v, χ, norm_mul] using h

theorem jointMass : jointMassStatement := by
  classical
  intro t ht D hD
  obtain ⟨K, hK, hab⟩ := separatedMass t ht D hD
  obtain ⟨hb₁, hB, _, _, _⟩ := exponents ht
  have ⟨_, _, _, _, h01, h12, h2B⟩ := ht
  let d₁ := (Real.log t.B₁ - Real.log t.b₁) / 2
  let d₂ := (Real.log t.B - Real.log t.b₂) / 2
  let R := 2 * (t.B + 1) / Real.log 2
  have hR : 0 < R := div_pos (by linarith) (Real.log_pos (by norm_num))
  have hb₁' : 0 < t.b₁ := by linarith
  have hb₂ : 0 < t.b₂ := by linarith
  have hd₁ : 0 < d₁ := div_pos (sub_pos.mpr (Real.log_lt_log hb₁' h01)) (by norm_num)
  have hd₂ : 0 < d₂ := div_pos (sub_pos.mpr (Real.log_lt_log hb₂ h2B)) (by norm_num)
  refine ⟨R * K / (d₁ * d₂), by positivity, ?_⟩
  filter_upwards [hab, band_mass_lower hb₁' h01, band_mass_lower hb₂ h2B,
    Real.tendsto_log_atTop.eventually_ge_atTop 4] with X hX hM₁ hM₂ hL
  intro Y hY₀ hY₁ Q _ hQ a ha
  let := Fintype.ofFinite (DirichletCharacter ℂ Q)
  let V := Y ^ (t.C₁ + 3)
  change 4 ≤ SpScaleSpec.L X at hL
  let E := fun χ : DirichletCharacter ℂ Q => exceptionalFrequencies t X Y a χ
  let F := fun (χ : DirichletCharacter ℂ Q) (k l : ℕ) (v : ℝ) =>
    ‖primePolynomial t X 0 ((2 : ℝ) ^ k) a χ v *
      primePolynomial t X 1 ((2 : ℝ) ^ l) a χ v‖
  let f := fun χ => (E χ).indicator (fun v =>
    ∑ k ∈ dyadicBlocks t X 0, ∑ l ∈ dyadicBlocks t X 1, F χ k l v)
  have hEm (χ) : MeasurableSet (E χ) := measurable_exceptional t X Y a χ
  have hsub (χ) : E χ ⊆ Icc (-V) V := fun v hv => abs_le.mp hv.1
  have hF (χ) (k l) : Continuous (F χ k l) :=
    ((continuous_primePolynomial t X _ 0 a χ).mul (continuous_primePolynomial t X _ 1 a χ)).norm
  have hFi (χ) (k l) : IntegrableOn (F χ k l) (E χ) :=
    (hF χ k l).integrableOn_Icc.mono_set (hsub χ)
  have hf (χ) : Integrable (f χ) := by
    apply (integrable_indicator_iff (hEm χ)).mpr
    exact integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hFi χ k l
  have hw (j k) (hk : k ∈ dyadicBlocks t X j) : 0 < Real.log ((2 : ℝ) ^ k) := by
    apply Real.log_pos
    have hL1 : 1 ≤ SpScaleSpec.L X := by linarith
    have h := (block_bounds ht hL1 hk).1
    have hp : SpScaleSpec.L X ≤ primeMin t X := by
      simpa only [primeMin, Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hL1 hb₁
    linarith
  have hmesh (u : ℝ) : (∑ χ : DirichletCharacter ℂ Q,
      ∑ z ∈ Finset.Icc ⌊-V⌋ ⌊V⌋, f χ (u + (z : ℝ))) ≤ R * K :=
    mesh_sample a V u hR.le hK.le hw (reciprocal_logs ht hL) (hX Y hY₀ hY₁ Q hQ a ha)
  have hInt : MassSpec.jointMass t X Y a Q ≤ R * K := by
    change (∑ χ : DirichletCharacter ℂ Q, ∑ k ∈ dyadicBlocks t X 0,
      ∑ l ∈ dyadicBlocks t X 1, ∫ v in E χ, F χ k l v) ≤ _
    calc
      _ = ∑ χ : DirichletCharacter ℂ Q, ∫ v, f χ v := by
        apply Finset.sum_congr rfl
        intro χ _
        rw [show f χ = _ from rfl, integral_indicator (hEm χ),
          integral_finsetSum _ (fun k _ => integrable_finsetSum _ (fun l _ => hFi χ k l))]
        exact Finset.sum_congr rfl (fun k _ => (integral_finsetSum _ (fun l _ => hFi χ k l)).symm)
      _ = ∫ u in Ico (0 : ℝ) 1,
          ∑ χ : DirichletCharacter ℂ Q, ∑ z ∈ Finset.Icc ⌊-V⌋ ⌊V⌋, f χ (u + (z : ℝ)) := by
        rw [integral_finsetSum _ (f := fun χ u =>
          ∑ z ∈ Finset.Icc ⌊-V⌋ ⌊V⌋, f χ (u + (z : ℝ)))
          (fun χ _ => integrable_finsetSum _ (fun z _ =>
            ((hf χ).comp_add_right (z : ℝ)).integrableOn))]
        exact Finset.sum_congr rfl fun χ _ => mesh_integral (f χ) (hf χ) V fun x hx =>
          Set.indicator_of_notMem (fun hx' => hx (hsub χ hx')) _
      _ ≤ ∫ _u in Ico (0 : ℝ) 1, R * K := by
        apply integral_mono_ae
        · exact integrable_finsetSum _ fun χ _ => integrable_finsetSum _ fun z _ =>
            ((hf χ).comp_add_right (z : ℝ)).integrableOn
        · exact integrableOn_const (by simp)
        · exact Eventually.of_forall hmesh
      _ = _ := by simp [Real.volume_Ico, measureReal_def]
  have hdM₁ : d₁ ≤ mass t X 0 := by simpa [mass, band, d₁] using hM₁
  have hdM₂ : d₂ ≤ mass t X 1 := by simpa [mass, band, d₂] using hM₂
  refine hInt.trans ?_
  calc
    R * K = R * K / (d₁ * d₂) * (d₁ * d₂) := by
      rw [div_mul_cancel₀ _ (mul_pos hd₁ hd₂).ne']
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul hdM₁ hdM₂ hd₂.le (hd₁.trans_le hdM₁).le)
        (by positivity)

end
end LocalUniformity.Mass
