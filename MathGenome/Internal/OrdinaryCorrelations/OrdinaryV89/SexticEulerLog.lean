import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticEulerLog
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticAbsolute
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticLogBridge
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries

open scoped ArithmeticFunction.Moebius Topology NNReal ENNReal
open Filter

namespace OrdinaryV89.SexticEulerLog

open SexticEulerLogSpec

noncomputable section

private def point (v : ℝ) (z : ℂ) : ℂ := 2 - (v : ℂ) * Complex.I - z

private theorem point_re (v : ℝ) (z : ℂ) : (point v z).re = 2 - z.re := by
  simp [point, Complex.mul_re]

private theorem one_lt_point_re (v : ℝ) {z : ℂ} (hz : ‖z‖ < 1) :
    1 < (point v z).re := by
  rw [point_re]
  linarith [Complex.re_le_norm z]

private def centerTerm (w : ℕ → ℂ) (v : ℝ) (n : ℕ) : ℂ :=
  w n * LocalUniformity.archimedeanTwist v n / (n : ℂ) ^ 2

private def taylorTerm (w : ℕ → ℂ) (v : ℝ) (n k : ℕ) : ℂ :=
  centerTerm w v n * (Real.log (n : ℝ) : ℂ) ^ k / (k.factorial : ℂ)

private def expandedCoeff (w : ℕ → ℂ) (v : ℝ) (k : ℕ) : ℂ :=
  ∑' n : ℕ, taylorTerm w v (n + 1) k

private theorem norm_centerTerm (w : ℕ → ℂ) (v : ℝ) (n : ℕ) :
    ‖centerTerm w v n‖ = ‖w n‖ / (n : ℝ) ^ 2 := by
  have h : ‖LocalUniformity.archimedeanTwist v n‖ = 1 := by
    rw [LocalUniformity.archimedeanTwist, Complex.norm_exp]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_self, Real.exp_zero]
  simp [centerTerm, h, norm_pow]

private theorem log_nonneg_nat {n : ℕ} (hn : 0 < n) : 0 ≤ Real.log (n : ℝ) :=
  Real.log_nonneg (by exact_mod_cast hn)

private def majorant (r : ℝ) (n k : ℕ) : ℝ :=
  (r * Real.log ((n + 1 : ℕ) : ℝ)) ^ k / (k.factorial : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2

private theorem summable_majorant {r : ℝ} (hr : 0 ≤ r) (hr₁ : r < 1) :
    Summable (fun i : ℕ × ℕ => majorant r i.1 i.2) := by
  refine (summable_prod_of_nonneg (fun i => ?_)).2 ⟨fun n => ?_, ?_⟩
  · exact div_nonneg (div_nonneg (pow_nonneg
      (mul_nonneg hr (log_nonneg_nat (Nat.succ_pos _))) _) (Nat.cast_nonneg _)) (sq_nonneg _)
  · change Summable (fun k : ℕ => (r * Real.log ((n + 1 : ℕ) : ℝ)) ^ k /
        (k.factorial : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2)
    exact (Real.summable_pow_div_factorial (r * Real.log ((n + 1 : ℕ) : ℝ))).div_const
      (((n + 1 : ℕ) : ℝ) ^ 2)
  · have hs := (summable_nat_add_iff 1).2
      ((Real.summable_nat_rpow (p := r - 2)).2 (by linarith))
    refine hs.congr fun n => ?_
    have hn : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
    simp_rw [majorant]
    rw [tsum_div_const, Real.rpow_sub hn, Real.rpow_ofNat, Real.rpow_def_of_pos hn,
      mul_comm (Real.log ((n + 1 : ℕ) : ℝ)) r, Real.exp_eq_exp_ℝ,
      NormedSpace.exp_eq_tsum_div]

private theorem norm_taylorTerm_mul_pow (w : ℕ → ℂ) (v : ℝ) (z : ℂ) (n k : ℕ)
    (hw : ‖w (n + 1)‖ ≤ 1) :
    ‖taylorTerm w v (n + 1) k * z ^ k‖ ≤ majorant ‖z‖ n k := by
  rw [norm_mul, taylorTerm, norm_div, norm_mul, norm_centerTerm, norm_pow, norm_pow,
    Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg (log_nonneg_nat (Nat.succ_pos n))]
  calc
    _ ≤ (1 / ((n + 1 : ℕ) : ℝ) ^ 2 * Real.log ((n + 1 : ℕ) : ℝ) ^ k /
        (k.factorial : ℝ)) * ‖z‖ ^ k := by gcongr
    _ = _ := by unfold majorant; rw [mul_pow]; ring

private theorem term_eq_center_mul_exp (w : ℕ → ℂ) (v : ℝ) (z : ℂ) {n : ℕ}
    (hn : n ≠ 0) :
    LSeries.term w (point v z) n =
      centerTerm w v n * Complex.exp (z * (Real.log (n : ℝ) : ℂ)) := by
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  rw [LSeries.term_of_ne_zero hn, div_eq_mul_inv, ← Complex.cpow_neg,
    show -point v z = -(2 : ℂ) + ((v : ℂ) * Complex.I + z) by unfold point; ring,
    Complex.cpow_add _ _ hnC, Complex.cpow_neg,
    show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast,
    Complex.cpow_def_of_ne_zero hnC, mul_add, Complex.exp_add, ← Complex.natCast_log]
  unfold centerTerm LocalUniformity.archimedeanTwist
  ring_nf

/-- Expand the Dirichlet series of any coefficient sequence bounded by one. -/
private theorem expand (w : ℕ → ℂ) (hw : ∀ n ≠ 0, ‖w n‖ ≤ 1) (v : ℝ)
    (z : ℂ) (hz : ‖z‖ < 1) :
    Summable (fun k : ℕ => ‖expandedCoeff w v k * z ^ k‖) ∧
    (∑' k : ℕ, expandedCoeff w v k * z ^ k) = LSeries w (point v z) := by
  let f : ℕ × ℕ → ℂ := fun i => taylorTerm w v (i.1 + 1) i.2 * z ^ i.2
  have hj : Summable (fun i => ‖f i‖) :=
    (summable_majorant (norm_nonneg z) hz).of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun i => norm_taylorTerm_mul_pow w v z i.1 i.2 (hw _ (Nat.succ_ne_zero _)))
  have hcol := hj.comp_injective (i := Prod.swap) Prod.swap_injective
  have hc k : (∑' n : ℕ, f (n,k)) = expandedCoeff w v k * z ^ k := by
    simp only [f, expandedCoeff, tsum_mul_right]
  constructor
  · obtain ⟨hRows, hSum⟩ := (summable_prod_of_nonneg (fun _ => norm_nonneg _)).1 hcol
    exact hSum.of_nonneg_of_le (fun _ => norm_nonneg _) fun k => by
      rw [← hc]
      exact norm_tsum_le_tsum_norm (hRows k)
  · have hs := LSeriesSummable_of_bounded_of_one_lt_re hw (one_lt_point_re v hz)
    calc
      (∑' k, expandedCoeff w v k * z ^ k) = ∑' k, ∑' n, f (n,k) := tsum_congr fun k => (hc k).symm
      _ = ∑' i : ℕ × ℕ, f i.swap := hcol.of_norm.tsum_prod.symm
      _ = ∑' i : ℕ × ℕ, f i := (Equiv.prodComm ℕ ℕ).tsum_eq f
      _ = ∑' n, ∑' k, f (n,k) := hj.of_norm.tsum_prod
      _ = ∑' n : ℕ, LSeries.term w (point v z) (n + 1) := by
        apply tsum_congr
        intro n
        rw [term_eq_center_mul_exp w v z (Nat.succ_ne_zero n), Complex.exp_eq_exp_ℂ,
          NormedSpace.exp_eq_tsum_div, ← tsum_mul_left]
        apply tsum_congr
        intro k
        dsimp [f, taylorTerm]
        rw [mul_pow]
        ring
      _ = _ := by
        unfold LSeries
        rw [hs.tsum_eq_zero_add, LSeries.term_zero, zero_add]

private theorem character_coeff {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q)
    (v : ℝ) (k : ℕ) :
    PowerSeries.coeff k (SexticSeriesSpec.characterSeries ψ v) =
      expandedCoeff (fun n => ψ (n : ZMod q)) v k := by
  simp only [SexticSeriesSpec.characterSeries, PowerSeries.coeff_mk, expandedCoeff,
    taylorTerm, centerTerm, LocalUniformity.archimedeanTwist, tsum_div_const]
  apply congrArg (fun x : ℂ => x / (k.factorial : ℂ))
  apply tsum_congr
  intro n
  ring

private theorem character_expand {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q)
    (v : ℝ) (z : ℂ) (hz : ‖z‖ < 1) :
    Summable (fun k : ℕ => ‖PowerSeries.coeff k (SexticSeriesSpec.characterSeries ψ v) * z ^ k‖) ∧
    characterSeriesValue ψ v z = ψ.LFunction (point v z) := by
  simp only [characterSeriesValue, character_coeff, ψ.LFunction_eq_LSeries (one_lt_point_re v hz)]
  exact expand (fun n => ψ (n : ZMod q)) (fun n _ => ψ.norm_le_one _) v z hz

private def logWeight {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  ψ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ) / (Real.log (n : ℝ) : ℂ)

private theorem norm_logWeight_le {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q)
    (n : ℕ) (hn : n ≠ 0) : ‖logWeight ψ n‖ ≤ 1 := by
  by_cases hn₁ : n = 1
  · subst n
    simp [logWeight]
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  rw [logWeight, norm_div, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, Real.norm_of_nonneg hlog.le,
    div_le_iff₀ hlog, one_mul]
  exact (mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (ψ.norm_le_one _)).trans
    ArithmeticFunction.vonMangoldt_le_log

private theorem logCoeff_eq {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q)
    (v : ℝ) (m : ℕ) (hm : 1 ≤ m) :
    expandedCoeff (logWeight ψ) v m = sexticCoefficient ψ v m := by
  obtain ⟨hSum, hCoeff⟩ := sexticCoefficient_vonMangoldt ψ v m hm
  let f := sexticVonMangoldtTerm ψ v m
  have hSupport : Function.support f ⊆ {n : ℕ | 2 ≤ n} := by
    intro n hn
    by_contra h
    have h' : n = 0 ∨ n = 1 := by
      change ¬ 2 ≤ n at h
      omega
    rcases h' with rfl | rfl <;> simp [f, sexticVonMangoldtTerm] at hn
  have htail : (∑' n : ℕ, f (n+1)) = ∑' n : ℕ, f n := by
    have hf : Summable f := hSum.of_norm
    rw [hf.tsum_eq_zero_add]
    have : f 0 = 0 := by simp [f, sexticVonMangoldtTerm]
    rw [this, zero_add]
  rw [hCoeff]
  change expandedCoeff (logWeight ψ) v m = ∑' n : (↑({n : ℕ | 2 ≤ n} : Set ℕ)), f n
  rw [tsum_subtype_eq_of_support_subset hSupport, ← htail]
  apply tsum_congr
  intro n
  by_cases hn : n = 0
  · subst n
    simp [taylorTerm, centerTerm, logWeight, f, sexticVonMangoldtTerm]
  have hlog : (Real.log ((n + 1 : ℕ) : ℝ) : ℂ) ≠ 0 := by
    exact Complex.ofReal_ne_zero.mpr (Real.log_pos
      (by exact_mod_cast (show 1 < n + 1 by omega))).ne'
  have hpow : (Real.log ((n + 1 : ℕ) : ℝ) : ℂ) ^ m =
      (Real.log ((n + 1 : ℕ) : ℝ) : ℂ) ^ (m - 1) *
        (Real.log ((n + 1 : ℕ) : ℝ) : ℂ) := by
    conv_lhs => rw [← Nat.sub_add_cancel hm]
    rw [pow_succ]
  change taylorTerm (logWeight ψ) v (n+1) m = f (n+1)
  unfold taylorTerm centerTerm logWeight f sexticVonMangoldtTerm
  change _ = ψ ((n + 1 : ℕ) : ZMod q) * LocalUniformity.archimedeanTwist v (n+1) *
    (ArithmeticFunction.vonMangoldt (n+1) : ℂ) * (Real.log ((n+1 : ℕ) : ℝ) : ℂ) ^ (m-1) /
    ((m.factorial : ℂ) * ((n+1 : ℕ) : ℂ) ^ 2)
  rw [hpow]
  field_simp

private theorem log_expand {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q)
    (v : ℝ) (z : ℂ) (hz : ‖z‖ < 1) :
    LSeries (logWeight ψ) (point v z) =
      LSeries (logWeight ψ) (point v 0) + ∑' m : ℕ+, sexticCoefficient ψ v m * z ^ (m : ℕ) := by
  obtain ⟨hs, he⟩ := expand (logWeight ψ) (norm_logWeight_le ψ) v z hz
  have h0 := (expand (logWeight ψ) (norm_logWeight_le ψ) v 0 (by simp)).2
  have hconst : LSeries (logWeight ψ) (point v 0) = expandedCoeff (logWeight ψ) v 0 := by
    rw [← h0, tsum_eq_single 0]
    · simp
    · intro k hk
      simp [zero_pow hk]
  rw [← he, hs.of_norm.tsum_eq_zero_add, pow_zero, mul_one, hconst,
    tsum_pnat_eq_tsum_succ (f := fun n : ℕ => sexticCoefficient ψ v n * z ^ n)]
  congr 1
  exact tsum_congr fun m => by rw [logCoeff_eq ψ v _ (Nat.succ_pos m)]

private theorem character_exp {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q)
    (v : ℝ) (z : ℂ) (hz : ‖z‖ < 1) :
    Complex.exp (LSeries (logWeight ψ) (point v z)) = ψ.LFunction (point v z) := by
  rw [ψ.LFunction_eq_LSeries (one_lt_point_re v hz)]
  exact ψ.LSeries_eq_exp_LSeries (one_lt_point_re v hz)

theorem diskIdentity : diskIdentityStatement := by
  intro q _ ψ v z hz
  obtain ⟨hs, hA⟩ := character_expand ψ v z hz
  refine ⟨hs, summable_sexticCoefficient_power ψ v z hz, hA, ?_⟩
  rw [hA, ← character_exp ψ v z hz, log_expand ψ v z hz, Complex.exp_add,
    character_exp ψ v 0 (by simp), (character_expand ψ v 0 (by simp)).2]

theorem centerBound : centerBoundStatement := by
  intro q _ ψ v
  let s := point v 0
  have hRe : s.re = 2 := by simp [s, point_re]
  have hs : 1 < s.re := by rw [hRe]; norm_num
  have hA : characterSeriesValue ψ v 0 = LSeries (fun n => ψ (n : ZMod q)) s :=
    (character_expand ψ v 0 (by simp)).2.trans (ψ.LFunction_eq_LSeries hs)
  have hinv := DirichletCharacter.LSeries.mul_mu_eq_one ψ hs
  let w : ℕ → ℂ := fun n => ψ (n : ZMod q) * (ArithmeticFunction.moebius n : ℂ)
  have hnz : characterSeriesValue ψ v 0 ≠ 0 := by
    rw [hA]
    exact DirichletCharacter.LSeries_ne_zero_of_one_lt_re ψ hs
  have hinv' : (characterSeriesValue ψ v 0)⁻¹ = LSeries w s := by
    apply (eq_inv_of_mul_eq_one_left ?_).symm
    rw [mul_comm, hA]
    exact hinv
  have hw (n : ℕ) : ‖w n‖ ≤ 1 := by
    rw [show w n = _ from rfl, norm_mul, Complex.norm_intCast]
    have hm : |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
    exact (mul_le_of_le_one_left (abs_nonneg _) (ψ.norm_le_one _)).trans hm
  have hws := LSeriesSummable_of_bounded_of_one_lt_re (fun n _ => hw n) hs
  have hshift := hws.norm.comp_injective (i := fun n : ℕ => n + 1) (by
    intro a b h
    exact Nat.add_right_cancel h)
  have hmajor := (summable_nat_add_iff 1).2
    ((Real.summable_one_div_nat_pow (p := 2)).2 (by decide))
  refine ⟨hnz, ?_⟩
  rw [hinv', LSeries, hws.tsum_eq_zero_add, LSeries.term_zero, zero_add]
  apply (norm_tsum_le_tsum_norm hshift).trans
  refine hshift.tsum_le_tsum (fun n => ?_) hmajor
  rw [LSeries.norm_term_eq, ite_eq_right (Nat.succ_ne_zero n), hRe, Real.rpow_two]
  exact div_le_div_of_nonneg_right (hw _) (sq_nonneg _)

private theorem scalar_series_at_zero (c : ℕ → ℂ)
    (hc : Summable (fun n : ℕ => ‖c n‖ * (1 / 2 : ℝ) ^ n)) :
    HasFPowerSeriesAt (fun z => ∑' n : ℕ, c n * z ^ n)
      (FormalMultilinearSeries.ofScalars ℂ c) 0 := by
  let p := FormalMultilinearSeries.ofScalars ℂ c
  let r : ℝ≥0 := ⟨1 / 2, by norm_num⟩
  have hrval : (r : ℝ) = 1 / 2 := rfl
  have h : (r : ℝ≥0∞) ≤ p.radius := p.le_radius_of_summable (by
    simpa only [p, FormalMultilinearSeries.ofScalars_norm, hrval] using hc)
  have hr : 0 < (r : ℝ≥0∞) := by
    rw [ENNReal.coe_pos]
    change (0 : ℝ) < 1 / 2
    norm_num
  have hp : 0 < p.radius := hr.trans_le h
  apply (p.hasFPowerSeriesOnBall hp).hasFPowerSeriesAt.congr
  exact Filter.Eventually.of_forall (fun z => FormalMultilinearSeries.ofScalars_sum_eq c z)

private theorem norm_half : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.norm_real]
  norm_num

private def positiveLogCoeff {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q)
    (v : ℝ) (n : ℕ) : ℂ := if n = 0 then 0 else sexticCoefficient ψ v n

private theorem tsum_positiveLogCoeff {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q)
    (v : ℝ) (z : ℂ) (hz : ‖z‖ < 1) :
    (∑' n : ℕ, positiveLogCoeff ψ v n * z ^ n) =
      ∑' m : ℕ+, sexticCoefficient ψ v m * z ^ (m : ℕ) := by
  have h := (expand (logWeight ψ) (norm_logWeight_le ψ) v z hz).1
  have hs : Summable (fun n => ‖positiveLogCoeff ψ v n * z ^ n‖) :=
    h.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => by
      by_cases hn : n = 0
      · simp [positiveLogCoeff, hn]
      · simp [positiveLogCoeff, hn, logCoeff_eq ψ v n (Nat.pos_of_ne_zero hn)]
  rw [hs.of_norm.tsum_eq_zero_add, tsum_pnat_eq_tsum_succ
    (f := fun n : ℕ => sexticCoefficient ψ v n * z ^ n)]
  simp [positiveLogCoeff]

private theorem series_at_center {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q)
    (v : ℝ) :
    characterSeriesValue ψ v 0 =
      PowerSeries.constantCoeff (SexticSeriesSpec.characterSeries ψ v) := by
  rw [characterSeriesValue, tsum_eq_single 0]
  · simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  · intro n hn
    simp [zero_pow hn]

theorem formalCoefficients : formalCoefficientsStatement := by
  intro q _ ψ v
  let A := normalizedCharacterSeries ψ v
  let a := characterSeriesValue ψ v 0
  let c := positiveLogCoeff ψ v
  let g : ℂ → ℂ := fun z => ∑' n : ℕ, c n * z ^ n
  have ha : a ≠ 0 := (centerBound ψ v).1
  have hcoeff (n : ℕ) :
      PowerSeries.coeff n A = a⁻¹ * PowerSeries.coeff n (SexticSeriesSpec.characterSeries ψ v) := by
    change PowerSeries.coeff n (normalizedCharacterSeries ψ v) = _
    rw [normalizedCharacterSeries, PowerSeries.coeff_C_mul, ← series_at_center]
  have hA : PowerSeries.constantCoeff A = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hcoeff,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, ← series_at_center]
    exact inv_mul_cancel₀ ha
  have hr : ‖(1 / 2 : ℂ)‖ < 1 := by rw [norm_half]; norm_num
  have hF := scalar_series_at_zero (fun n => PowerSeries.coeff n A) (by
    have h := (character_expand ψ v _ hr).1.mul_left ‖a⁻¹‖
    simpa only [hcoeff, norm_mul, norm_pow, norm_half, mul_assoc] using h)
  have hG : HasFPowerSeriesAt g (FormalMultilinearSeries.ofScalars ℂ c) 0 := by
    apply scalar_series_at_zero
    have h := (expand (logWeight ψ) (norm_logWeight_le ψ) v _ hr).1
    apply (show Summable (fun n => ‖expandedCoeff (logWeight ψ) v n‖ * (1/2 : ℝ)^n) by
      simpa only [norm_mul, norm_pow, norm_half] using h).of_nonneg_of_le
    · exact fun n => mul_nonneg (norm_nonneg _) (by positivity)
    · intro n
      by_cases hn : n = 0
      · simp [c, positiveLogCoeff, hn]
      · simp [c, positiveLogCoeff, hn, logCoeff_eq ψ v n (Nat.pos_of_ne_zero hn)]
  have hg0 : g 0 = 0 := by
    unfold g
    rw [tsum_eq_single 0]
    · simp [c, positiveLogCoeff]
    · intro n hn
      simp [zero_pow hn]
  have hexp : (fun z => Complex.exp (g z)) =ᶠ[𝓝 0]
      (fun z => ∑' n : ℕ, PowerSeries.coeff n A * z ^ n) := by
    have hdisk : ∀ᶠ z : ℂ in 𝓝 0, ‖z‖ < 1 := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1)] with z hz
      simpa only [Metric.mem_ball, dist_zero_right] using hz
    filter_upwards [hdisk] with z hz
    change Complex.exp (∑' n : ℕ, positiveLogCoeff ψ v n * z ^ n) = _
    rw [tsum_positiveLogCoeff ψ v z hz]
    simp_rw [hcoeff, mul_assoc]
    rw [tsum_mul_left]
    change _ = a⁻¹ * characterSeriesValue ψ v z
    rw [(diskIdentity ψ v z hz).2.2.2, ← mul_assoc, inv_mul_cancel₀ ha, one_mul]
  have hLog := SexticLogBridge.hasFPowerSeriesAt_formalLog A hA _ g hF hG.analyticAt hg0 hexp
  have hEq := hLog.eq_formalMultilinearSeries hG
  refine ⟨hA, PowerSeries.constantCoeff_logOf hA, fun m hm => ?_⟩
  have h := FormalMultilinearSeries.ofScalars_series_injective ℂ ℂ hEq
  simpa [SexticSeries.formalLog, SexticSeriesSpec.formalLog, c, positiveLogCoeff, Nat.ne_of_gt hm] using congrFun h m

end
end OrdinaryV89.SexticEulerLog
