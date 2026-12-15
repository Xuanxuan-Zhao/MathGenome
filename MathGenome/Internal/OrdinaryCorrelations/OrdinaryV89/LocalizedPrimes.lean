import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.LocalizedPrimes
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.KernelRegular
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.Localization
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.KernelException
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApConductor
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.DirichletCharacter.Bounds

import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.KernelRegular
open scoped BigOperators ContDiff
open Classical Filter MeasureTheory
open ArithmeticFunction

namespace OrdinaryV89.LocalizedPrimes

noncomputable section

private def term (Φ : ℝ → ℂ) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (P w : ℝ) (n : ℕ) : ℂ :=
  Φ ((n : ℝ) / P) * (vonMangoldt n : ℂ) *
    characterSequence χ n * LocalUniformity.archimedeanTwist w n

private def indices (P : ℝ) : Finset ℕ := Finset.Ioc 0 ⌊3 * P⌋₊

private theorem cutoff_vanishes {Φ : ℝ → ℂ} (hΦ : KernelCutoff Φ)
    {P : ℝ} (hP : 0 < P) {n : ℕ} (hn : n ≠ 0) (hout : n ∉ indices P) :
    Φ ((n : ℝ) / P) = 0 := by
  apply image_eq_zero_of_notMem_tsupport
  intro hx
  have hb := (hΦ.2.2 hx).2
  exact hout (Finset.mem_Ioc.mpr ⟨Nat.pos_of_ne_zero hn,
    Nat.le_floor ((div_lt_iff₀ hP).mp hb).le⟩)

private theorem mangoldt_finite {Φ : ℝ → ℂ} (hΦ : KernelCutoff Φ)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {P : ℝ} (hP : 0 < P) (w : ℝ) :
    ∑' n, term Φ χ P w n = ∑ n ∈ indices P, term Φ χ P w n := by
  apply tsum_eq_sum
  intro n hn
  by_cases hz : n = 0
  · simp [hz, term]
  · simp [term, cutoff_vanishes hΦ hP hz hn]

private theorem kernel_finite {Φ : ℝ → ℂ} (hΦ : KernelCutoff Φ)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {P : ℝ} (hP : 0 < P) (w : ℝ) :
    primeKernel Φ χ P w = ∑ n ∈ (indices P).filter Nat.Prime, term Φ χ P w n := by
  classical
  unfold primeKernel LocalUniformity.PrimeKernelSpec.primeSum
  rw [tsum_eq_sum (s := (indices P).filter Nat.Prime)]
  · apply Finset.sum_congr rfl
    intro n hn
    have hp := (Finset.mem_filter.mp hn).2
    rw [ite_eq_left hp, Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hp.ne_zero),
      ← Complex.natCast_log]
    unfold term characterSequence LocalUniformity.characterSequence LocalUniformity.archimedeanTwist
    rw [vonMangoldt_apply_prime hp]
    congr 1
    congr 1
    ring
  · intro n hn
    by_cases hp : n.Prime
    · have hz := cutoff_vanishes hΦ hP hp.ne_zero (fun h => hn (Finset.mem_filter.mpr ⟨h,hp⟩))
      simp [hp, hz]
    · simp [hp]

private theorem term_bound {Φ : ℝ → ℂ} {B : ℝ} (hB : ∀ x, ‖Φ x‖ ≤ B)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (P w : ℝ) (n : ℕ) :
    ‖term Φ χ P w n‖ ≤ B * vonMangoldt n := by
  have ht : ‖LocalUniformity.archimedeanTwist w n‖ = 1 := by
    unfold LocalUniformity.archimedeanTwist
    rw [mul_right_comm, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  have hc : ‖characterSequence χ n‖ ≤ 1 := χ.norm_le_one _
  simp only [term, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (vonMangoldt_nonneg (n := n)), ht, mul_one]
  calc
    _ ≤ (‖Φ ((n : ℝ) / P)‖ * vonMangoldt n) * 1 :=
      mul_le_mul_of_nonneg_left hc (by positivity)
    _ ≤ B * vonMangoldt n := by
      rw [mul_one]
      exact mul_le_mul_of_nonneg_right (hB _) vonMangoldt_nonneg

private theorem cutoff_bound {Φ : ℝ → ℂ} (hΦ : KernelCutoff Φ) :
    ∃ B : ℝ, 0 < B ∧ ∀ x, ‖Φ x‖ ≤ B := by
  obtain ⟨B, hB⟩ := hΦ.2.1.exists_bound_of_continuous hΦ.1.continuous
  exact ⟨max 1 B, zero_lt_one.trans_le (le_max_left ..), fun x => (hB x).trans (le_max_right ..)⟩

private theorem kernel_trivial {Φ : ℝ → ℂ} (hΦ : KernelCutoff Φ)
    {B : ℝ} (hB : ∀ x, ‖Φ x‖ ≤ B) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {P : ℝ} (hP : 0 < P) (w : ℝ) :
    ‖primeKernel Φ χ P w‖ ≤ B * Chebyshev.psi (3 * P) := by
  rw [kernel_finite hΦ χ hP w]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ n ∈ indices P, ‖term Φ χ P w n‖ :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by intros; positivity)
    _ ≤ ∑ n ∈ indices P, B * vonMangoldt n := Finset.sum_le_sum fun n _ => term_bound hB χ P w n
    _ = _ := (Finset.mul_sum _ _ _).symm

private theorem powers_error {Φ : ℝ → ℂ} (hΦ : KernelCutoff Φ) {B : ℝ}
    (hB : ∀ x, ‖Φ x‖ ≤ B)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {P : ℝ} (hP : 0 < P) (w : ℝ) :
    ‖primeKernel Φ χ P w - ∑' n, term Φ χ P w n‖ ≤
      B * ∑ n ∈ (indices P).filter (fun n => ¬ n.Prime), vonMangoldt n := by
  classical
  rw [kernel_finite hΦ χ hP w, mangoldt_finite hΦ χ hP w,
    ← Finset.sum_filter_add_sum_filter_not (indices P) Nat.Prime (term Φ χ P w),
    sub_add_cancel_left, norm_neg]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun n _ => term_bound hB χ P w n

private theorem prime_factor_log_sum (q : ℕ) [NeZero q] :
    ∑ p ∈ q.primeFactors, Real.log (p : ℝ) ≤ Real.log (q : ℝ) := by
  have hpos (p : ℕ) (hp : p ∈ q.primeFactors) : 0 < (p : ℝ) :=
    Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp).pos
  rw [← Real.log_prod (fun p hp => (hpos p hp).ne'), ← Nat.cast_prod]
  apply Real.log_le_log
  · exact_mod_cast Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
  · exact_mod_cast Nat.le_of_dvd (NeZero.pos q) (Nat.prod_primeFactors_dvd q)

private theorem induction_error {Φ : ℝ → ℂ} (hΦ : KernelCutoff Φ) {B : ℝ}
    (hB : ∀ x, ‖Φ x‖ ≤ B) {q d : ℕ} [NeZero q] [NeZero d]
    (ψ : DirichletCharacter ℂ d) (hd : d ∣ q) {P : ℝ} (hP : 0 < P) (w : ℝ) :
    ‖primeKernel Φ (DirichletCharacter.changeLevel hd ψ) P w - primeKernel Φ ψ P w‖ ≤
      B * Real.log (q : ℝ) := by
  classical
  let S := (indices P).filter Nat.Prime
  rw [kernel_finite hΦ _ hP w, kernel_finite hΦ _ hP w, ← Finset.sum_sub_distrib]
  change ‖∑ n ∈ S, (term Φ (DirichletCharacter.changeLevel hd ψ) P w n -
    term Φ ψ P w n)‖ ≤ _
  have hz (p : ℕ) (hp : p.Prime) (h : ¬ p ∣ q) :
      term Φ (DirichletCharacter.changeLevel hd ψ) P w p - term Φ ψ P w p = 0 := by
    have hc := (hp.coprime_iff_not_dvd.mpr h).isCoprime
    have he : (DirichletCharacter.changeLevel hd ψ) (p : ZMod q) = ψ (p : ZMod d) := by
      exact_mod_cast (ApConductor.induction hd ψ (p : ℤ)).2.1 hc
    simp [term, characterSequence, LocalUniformity.characterSequence, he]
  have hfilter : ∑ n ∈ S, (term Φ (DirichletCharacter.changeLevel hd ψ) P w n -
      term Φ ψ P w n) = ∑ n ∈ S.filter (fun p => p ∣ q),
      (term Φ (DirichletCharacter.changeLevel hd ψ) P w n - term Φ ψ P w n) := by
    symm
    apply Finset.sum_filter_of_ne
    intro p hp hn
    by_contra h
    exact hn (hz p (Finset.mem_filter.mp hp).2 h)
  rw [hfilter]
  refine (norm_sum_le _ _).trans ?_
  have hbound : ∀ p ∈ S.filter (fun p => p ∣ q),
      ‖term Φ (DirichletCharacter.changeLevel hd ψ) P w p - term Φ ψ P w p‖ ≤
        B * Real.log (p : ℝ) := by
    intro p hp
    obtain ⟨hpS, hpd⟩ := Finset.mem_filter.mp hp
    have hp' := (Finset.mem_filter.mp hpS).2
    have hc : ¬ IsCoprime (p : ℤ) (q : ℤ) :=
      fun h => hp'.coprime_iff_not_dvd.mp h.natCoprime hpd
    have he : (DirichletCharacter.changeLevel hd ψ) (p : ZMod q) = 0 := by
      exact_mod_cast (ApConductor.induction hd ψ (p : ℤ)).2.2 hc
    have he' : term Φ (DirichletCharacter.changeLevel hd ψ) P w p = 0 := by
      simp [term, characterSequence, LocalUniformity.characterSequence, he]
    rw [he', zero_sub, norm_neg, ← vonMangoldt_apply_prime hp']
    exact term_bound hB ψ P w p
  calc
    _ ≤ ∑ p ∈ S.filter (fun p => p ∣ q), B * Real.log (p : ℝ) := Finset.sum_le_sum hbound
    _ ≤ ∑ p ∈ q.primeFactors, B * Real.log (p : ℝ) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro p hp
        obtain ⟨hpS, hpd⟩ := Finset.mem_filter.mp hp
        exact (Finset.mem_filter.mp hpS).2.mem_primeFactors' hpd
      · intro p _ _
        exact mul_nonneg ((norm_nonneg _).trans (hB 0)) (Real.log_natCast_nonneg p)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (prime_factor_log_sum q) ((norm_nonneg _).trans (hB 0))


local notation "α₀" => (8 * rho0)
local notation "β₀" => (5 / 10 ^ 7 : ℝ)

private theorem exponent_pos : 0 < α₀ := by norm_num [rho0]
private theorem exponent_small : α₀ ≤ 1 / 4 := by norm_num [rho0]

private theorem scale_eq {P : ℝ} (hp : 0 < P) : P * P ^ (-α₀) = P ^ (1 - α₀) := by
  rw [sub_eq_add_neg, Real.rpow_add hp, Real.rpow_one]

private theorem height_lower (q : ℕ) [NeZero q] (w : ℝ) :
    Real.log 6 ≤ Real.log (2 * (q : ℝ) * (3 + |w|)) := by
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  apply Real.log_le_log (by norm_num)
  calc
    (6 : ℝ) = 2 * 1 * (3 + 0) := by norm_num
    _ ≤ _ := by gcongr; exact abs_nonneg _

private theorem conductor_log_le (q : ℕ) [NeZero q] (w : ℝ) :
    Real.log (q : ℝ) ≤ Real.log (2 * (q : ℝ) * (3 + |w|)) := by
  have hq : 0 < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  apply Real.log_le_log hq
  calc
    (q : ℝ) = 2 * q * (1 / 2) := by ring
    _ ≤ _ := by gcongr; linarith [abs_nonneg w]

private theorem power_scale {P : ℝ} (hP : 1 ≤ P) :
    Real.sqrt (3 * P) * Real.log (2 * (3 * P)) ^ 2 ≤
      (Real.sqrt 3 * (8 * (6 : ℝ) ^ (1 / 8 : ℝ)) ^ 2) * (P * P ^ (-α₀)) := by
  have hp : 0 < P := zero_lt_one.trans_le hP
  have hlog : Real.log (2 * (3 * P)) ≤ (8 * (6 : ℝ) ^ (1 / 8 : ℝ)) * P ^ (1 / 8 : ℝ) := by
    rw [show (2 : ℝ) * (3 * P) = 6 * P by ring]
    calc
      _ ≤ (6 * P) ^ (1 / 8 : ℝ) / (1 / 8 : ℝ) :=
        Real.log_le_rpow_div (by positivity) (by norm_num)
      _ = _ := by rw [Real.mul_rpow (by norm_num) hp.le]; ring
  have hlog₀ : 0 ≤ Real.log (2 * (3 * P)) := Real.log_nonneg (by linarith)
  calc
    _ ≤ Real.sqrt (3 * P) * ((8 * (6 : ℝ) ^ (1 / 8 : ℝ)) * P ^ (1 / 8 : ℝ)) ^ 2 := by
      gcongr
    _ = (Real.sqrt 3 * (8 * (6 : ℝ) ^ (1 / 8 : ℝ)) ^ 2) * P ^ (3 / 4 : ℝ) := by
      have hs : (P ^ (1 / 8 : ℝ)) ^ (2 : ℕ) = P ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_mul_natCast hp.le]
        norm_num
      have ha : P ^ (1 / 2 : ℝ) * P ^ (1 / 4 : ℝ) = P ^ (3 / 4 : ℝ) := by
        rw [← Real.rpow_add hp]
        norm_num
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow P, mul_pow, hs, ← ha]
      ring
    _ ≤ _ := by
      rw [scale_eq hp]
      gcongr
      linarith [exponent_small]

private theorem regular_scale :
    ∃ P₁ : ℝ, ∀ P : ℝ, P₁ ≤ P → 2 ≤ P →
      P ^ (-2 : ℤ) + P * (⌊Real.log P⌋₊ : ℝ) ^ (3 / 2 : ℝ) *
          Real.exp (-β₀ * ⌊Real.log P⌋₊) ≤
        (1 + Real.exp α₀) * (P * P ^ (-α₀)) := by
  have hdiff : 0 < β₀ - α₀ := by norm_num [rho0]
  have hT : Tendsto (fun P : ℝ => (⌊Real.log P⌋₊ : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_nat_floor_atTop.comp Real.tendsto_log_atTop)
  have he := hT.eventually ((isLittleO_rpow_exp_pos_mul_atTop (3 / 2) hdiff).bound
    (show (0 : ℝ) < 1 by norm_num))
  obtain ⟨P₁, hP₁⟩ := eventually_atTop.mp he
  refine ⟨P₁, fun P hlarge hP => ?_⟩
  have hp : 0 < P := by linarith
  let m : ℝ := ⌊Real.log P⌋₊
  have hm : m ^ (3 / 2 : ℝ) ≤ Real.exp ((β₀ - α₀) * m) := by
    simpa [m, Real.norm_eq_abs, abs_of_nonneg, Real.rpow_nonneg, Real.exp_nonneg] using hP₁ P hlarge
  have hfloor : Real.log P < m + 1 := by
    simpa [m, Nat.cast_succ] using Nat.lt_succ_floor (Real.log P)
  have htail : P ^ (-2 : ℤ) ≤ P * P ^ (-α₀) := by
    rw [← Real.rpow_intCast, scale_eq hp]
    apply Real.rpow_le_rpow_of_exponent_le (by linarith)
    push_cast
    linarith [exponent_small]
  have hexp : Real.exp (-α₀ * m) ≤ Real.exp α₀ * P ^ (-α₀) := by
    rw [Real.rpow_def_of_pos hp, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hfloor.le exponent_pos.le])
  change P ^ (-2 : ℤ) + P * m ^ (3 / 2 : ℝ) * Real.exp (-β₀ * m) ≤ _
  calc
    _ ≤ P * P ^ (-α₀) + P * Real.exp ((β₀ - α₀) * m) * Real.exp (-β₀ * m) := by
      gcongr
    _ = P * P ^ (-α₀) + P * Real.exp (-α₀ * m) := by
      rw [mul_assoc P, ← Real.exp_add]
      congr 3
      ring
    _ ≤ P * P ^ (-α₀) + P * (Real.exp α₀ * P ^ (-α₀)) := by gcongr
    _ = _ := by ring

open KernelTransformSpec (factor transform)
open KernelRegularSpec (exceptionBump exceptionCutoff)

private theorem bump_valid :
    KernelExceptionSpec.FrequencyCutoff (fun t : ℝ => (exceptionBump t : ℂ)) := by
  refine ⟨Complex.ofRealCLM.contDiff.comp exceptionBump.contDiff, ?_⟩
  have hs : tsupport (fun t : ℝ => (exceptionBump t : ℂ)) = tsupport (fun t => exceptionBump t) := by
    unfold tsupport
    congr 1
    ext t
    simp [Function.mem_support]
  rw [hs, exceptionBump.tsupport_eq]
  intro t ht
  have hb : |t| ≤ 3 := by
    simpa [Metric.mem_closedBall, Real.dist_eq, exceptionBump] using ht
  exact abs_le.mp hb

private theorem localization_bound
    (hregular : KernelRegularSpec.regularBoundStatement) {Φ : ℝ → ℂ} (hΦ : KernelCutoff Φ)
    {J : ℝ} (hJ : 1 ≤ J) :
    ∃ R E P₀ : ℝ, 0 < R ∧ 0 < E ∧ 2 ≤ P₀ ∧
      ∀ P : ℝ, P₀ ≤ P → ∀ {q d : ℕ} [NeZero q] [NeZero d]
        (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ d),
        ψ.IsPrimitive → ∀ hd : d ∣ q, DirichletCharacter.changeLevel hd ψ = χ →
        ∀ w : ℝ, Real.log (2 * (q : ℝ) * (3 + |w|)) ≤ P ^ α₀ →
          ‖∑' n, term Φ ψ P w n‖ ≤ R * (P * P ^ (-α₀)) +
            E * P * ((if (⟨d, ψ⟩ : Σ n : ℕ, DirichletCharacter ℂ n) ∈
                sexticExceptionalCharacters then (1 : ℝ) else 0) / (1 + |w|) ^ J) := by
  classical
  obtain ⟨Cr, Pr, hCr, hPr, hr⟩ := hregular Φ hΦ
  obtain ⟨Ce, Pe, hCe, hPe, he⟩ :=
    KernelException.cutoffContributionBound Φ _ hΦ bump_valid J hJ
  obtain ⟨Pg, hg⟩ := regular_scale
  have hπ : 0 < 2 * Real.pi := by positivity
  refine ⟨Cr * (1 + Real.exp α₀), Ce / (2 * Real.pi), max Pr (max Pe Pg),
    by positivity, by positivity, hPr.trans (le_max_left ..), ?_⟩
  intro P hP q d _ _ χ ψ hψ hd hind w hw
  have hPrP : Pr ≤ P := (le_max_left ..).trans hP
  have hrest : max Pe Pg ≤ P := (le_max_right ..).trans hP
  have hPeP : Pe ≤ P := (le_max_left ..).trans hrest
  have hPgP : Pg ≤ P := (le_max_right ..).trans hrest
  have hp₂ := hPr.trans hPrP
  have hp₄ := hPe.trans hPeP
  let F : ℝ → ℂ := fun t => transform Φ P t *
    Complex.exp (↑(-(t * Real.log P)) * Complex.I) *
    sexticCoefficient ψ (w + t) ⌊Real.log P⌋₊
  let G : ℝ → ℂ := KernelRegularSpec.integrand Φ P ψ w
  let H : ℝ → ℂ := fun t => F t * (exceptionCutoff ψ (w + t) : ℂ)
  let k : ℂ := ((factor P / (2 * Real.pi) : ℝ) : ℂ)
  have hsplit : F = G + H := by
    funext t
    dsimp [F, G, H, KernelRegularSpec.integrand]
    ring
  have hi := (OrdinaryV89.localization_absolute Φ hΦ ψ hψ P w hp₄).1
  have hi' : Integrable F := hi
  obtain ⟨hG, hGbound⟩ := hr P hPrP χ ψ hψ hd hind w hw
  have hH : Integrable H := by
    convert hi'.sub hG using 1
    funext t
    have heq := congrFun hsplit t
    change F t = G t + H t at heq
    change H t = F t - G t
    rw [heq]
    ring
  have hidentity : (∑' n, term Φ ψ P w n) = k * ∫ t, F t :=
    OrdinaryV89.localization_identity Φ hΦ ψ hψ P w hp₄
  have hEbound : ‖k * ∫ t, H t‖ ≤ Ce / (2 * Real.pi) * P *
      ((if (⟨d, ψ⟩ : Σ n : ℕ, DirichletCharacter ℂ n) ∈ sexticExceptionalCharacters
        then (1 : ℝ) else 0) / (1 + |w|) ^ J) := by
    by_cases hexc : (⟨d, ψ⟩ : Σ n : ℕ, DirichletCharacter ℂ n) ∈ sexticExceptionalCharacters
    · have he' := he P hPeP ψ w
      have hEq : (∫ t, H t) = ∫ t : ℝ, transform Φ P t * (exceptionBump (w + t) : ℂ) *
          Complex.exp (↑(-(t * Real.log P)) * Complex.I) *
          sexticCoefficient ψ (w + t) ⌊Real.log P⌋₊ := by
        apply integral_congr_ae
        filter_upwards with t
        dsimp [H, F]
        rw [exceptionCutoff, ite_eq_left hexc]
        ring
      rw [hEq, ite_eq_left hexc, show k = ((factor P : ℝ) : ℂ) * ↑((2 * Real.pi)⁻¹) by
        dsimp [k]; push_cast; rw [div_eq_mul_inv], mul_right_comm, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hπ)]
      calc
        _ ≤ Ce * P / (1 + |w|) ^ J * (2 * Real.pi)⁻¹ :=
          mul_le_mul_of_nonneg_right he' (by positivity)
        _ = _ := by ring
    · have hzero : H = 0 := by
        funext t
        simp [H, exceptionCutoff, hexc]
      simp [hzero, hexc]
  rw [hidentity, hsplit]
  change ‖k * ∫ t, (G t + H t)‖ ≤ _
  rw [integral_add hG hH, mul_add]
  refine (norm_add_le _ _).trans (add_le_add ?_ hEbound)
  exact hGbound.trans (by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hg P hPgP hp₂) hCr.le)


theorem localized_prime_bound_conditional
    (hregular : KernelRegularSpec.regularBoundStatement) :
    LocalizedPrimesSpec.localizedPrimeBoundStatement := by
  classical
  intro Φ hΦ J hJ
  obtain ⟨B, hB, hΦB⟩ := cutoff_bound hΦ
  obtain ⟨Cψ, hCψ, hψbound⟩ := PrimeCounts.psiBound
  obtain ⟨Cp, hCp, hpowers⟩ := PrimeCounts.higherPrimePowers
  obtain ⟨R, E, P₀, hR, hE, hP₀, hloc⟩ := localization_bound hregular hΦ hJ
  let D := Real.sqrt 3 * (8 * (6 : ℝ) ^ (1 / 8 : ℝ)) ^ 2
  let Ctriv := 3 * B * Cψ
  let Cerr := B + (B * Cp * D + R) / Real.log 6
  let C := Ctriv * (1 + P₀ ^ α₀ / Real.log 6) + Cerr + E
  have hD : 0 ≤ D := by unfold D; positivity
  have hlog₆ : 0 < Real.log 6 := Real.log_pos (by norm_num)
  have hP₀pow : 0 ≤ P₀ ^ α₀ := Real.rpow_nonneg (by linarith) _
  have hCtriv : 0 < Ctriv := by unfold Ctriv; positivity
  have hCerr : 0 < Cerr := by unfold Cerr; positivity
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C, hC, ?_⟩
  intro P hP q d _ _ χ ψ hψ hd hind w
  have hp : 0 < P := by linarith
  let L := Real.log (2 * (q : ℝ) * (3 + |w|))
  let I := (if (⟨d, ψ⟩ : Σ n : ℕ, DirichletCharacter ℂ n) ∈
    sexticExceptionalCharacters then (1 : ℝ) else 0) / (1 + |w|) ^ J
  let V := P ^ (-α₀) * L
  have hL : Real.log 6 ≤ L := height_lower q w
  have hLpos : 0 < L := hlog₆.trans_le hL
  have hpow : 0 < P ^ (-α₀) := Real.rpow_pos_of_pos hp _
  have hV : 0 ≤ V := by unfold V; positivity
  have hI : 0 ≤ I := by unfold I; split_ifs <;> positivity
  have htriv : ‖primeKernel Φ χ P w‖ ≤ Ctriv * P := by
    refine (kernel_trivial hΦ hΦB χ hp w).trans ?_
    have hb := mul_le_mul_of_nonneg_left (hψbound (3 * P) (by linarith)) hB.le
    unfold Ctriv
    convert hb using 1
    ring
  change ‖primeKernel Φ χ P w‖ / P ≤ C * (I + V)
  by_cases hsmall : P < P₀
  · have hV₀ : 1 ≤ (P₀ ^ α₀ / Real.log 6) * V := by
      have hPpow : P ^ α₀ ≤ P₀ ^ α₀ :=
        Real.rpow_le_rpow hp.le hsmall.le exponent_pos.le
      have hlog : 1 ≤ L / Real.log 6 := (le_div_iff₀ hlog₆).mpr (by simpa using hL)
      have hrecip : 1 ≤ P₀ ^ α₀ * P ^ (-α₀) := by
        calc
          1 = P ^ α₀ * P ^ (-α₀) := by rw [← Real.rpow_add hp, add_neg_cancel, Real.rpow_zero]
          _ ≤ _ := mul_le_mul_of_nonneg_right hPpow hpow.le
      calc
        (1 : ℝ) = 1 * 1 := by ring
        _ ≤ (P₀ ^ α₀ * P ^ (-α₀)) * (L / Real.log 6) := by gcongr
        _ = _ := by unfold V; ring
    calc
      _ ≤ Ctriv := (div_le_iff₀ hp).mpr htriv
      _ ≤ Ctriv * ((P₀ ^ α₀ / Real.log 6) * V) := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hV₀ hCtriv.le
      _ ≤ C * (I + V) := by
        rw [← mul_assoc]
        apply mul_le_mul (c := V)
        · unfold C
          have h := mul_nonneg hCtriv.le (show 0 ≤ P₀ ^ α₀ / Real.log 6 by positivity)
          nlinarith
        · linarith
        · exact hV
        · positivity
  · by_cases hheight : L ≤ P ^ α₀
    · have hm := hloc P (le_of_not_gt hsmall) χ ψ hψ hd hind w hheight
      change ‖∑' n, term Φ ψ P w n‖ ≤ R * (P * P ^ (-α₀)) + E * P * I at hm
      let S := P * P ^ (-α₀)
      have hS : 1 ≤ S := by
        unfold S
        rw [scale_eq hp]
        exact Real.one_le_rpow (by linarith) (by linarith [exponent_small])
      have hgeom : S ≤ (P * V) / Real.log 6 := by
        apply (le_div_iff₀ hlog₆).mpr
        have hh := mul_le_mul_of_nonneg_left hL (zero_le_one.trans hS)
        simpa [S, V, mul_assoc] using hh
      have hlogq : Real.log (q : ℝ) ≤ P * V := by
        refine (conductor_log_le q w).trans ?_
        change L ≤ P * (P ^ (-α₀) * L)
        rw [← mul_assoc]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hS hLpos.le
      have hind' := induction_error hΦ hΦB ψ hd hp w
      rw [hind] at hind'
      have hpow' := powers_error hΦ hΦB ψ hp w
      have hpower : ‖primeKernel Φ ψ P w - ∑' n, term Φ ψ P w n‖ ≤
          (B * Cp * D) * S := by
        refine hpow'.trans ?_
        have hb := (hpowers (3 * P) (by linarith))
        change (∑ n ∈ (indices P).filter (fun n => ¬ n.Prime), vonMangoldt n) ≤ _ at hb
        calc
          _ ≤ B * (Cp * (Real.sqrt (3 * P) * Real.log (2 * (3 * P)) ^ 2)) := by
            exact mul_le_mul_of_nonneg_left (by simpa only [mul_assoc] using hb) hB.le
          _ ≤ B * (Cp * (D * S)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (power_scale (by linarith : 1 ≤ P)) hCp.le) hB.le
          _ = _ := by ring
      have hnorm : ‖primeKernel Φ χ P w‖ ≤
          B * Real.log (q : ℝ) + (B * Cp * D * S + (R * S + E * P * I)) := by
        let K := primeKernel Φ χ P w
        let K' := primeKernel Φ ψ P w
        let M := ∑' n, term Φ ψ P w n
        calc
          ‖K‖ = ‖(K - K') + ((K' - M) + M)‖ := by rw [sub_add_cancel, sub_add_cancel]
          _ ≤ _ := (norm_add_le _ _).trans
            (add_le_add hind' ((norm_add_le _ _).trans (add_le_add hpower hm)))
      apply (div_le_iff₀ hp).mpr
      calc
        _ ≤ _ := hnorm
        _ ≤ B * (P * V) + ((B * Cp * D + R) * ((P * V) / Real.log 6) + E * P * I) := by
          have h₁ := mul_le_mul_of_nonneg_left hlogq hB.le
          have h₂ := mul_le_mul_of_nonneg_left hgeom (show 0 ≤ B * Cp * D + R by positivity)
          linarith only [h₁, h₂, show (B * Cp * D + R) * S = B * Cp * D * S + R * S by ring]
        _ = (Cerr * V + E * I) * P := by unfold Cerr; ring
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ hp.le
          calc
            _ ≤ C * V + C * I := by
              apply add_le_add
              · apply mul_le_mul_of_nonneg_right _ hV
                unfold C
                linarith [show 0 ≤ Ctriv * (1 + P₀ ^ α₀ / Real.log 6) by positivity]
              · apply mul_le_mul_of_nonneg_right _ hI
                unfold C
                linarith [show 0 ≤ Ctriv * (1 + P₀ ^ α₀ / Real.log 6) by positivity]
            _ = _ := by ring
    · have hV₁ : 1 ≤ V := by
        have hL' : P ^ α₀ ≤ L := (lt_of_not_ge hheight).le
        calc
          _ = P ^ (-α₀) * P ^ α₀ := by rw [← Real.rpow_add hp, neg_add_cancel, Real.rpow_zero]
          _ ≤ _ := mul_le_mul_of_nonneg_left hL' hpow.le
      calc
        _ ≤ Ctriv := (div_le_iff₀ hp).mpr htriv
        _ ≤ C * (I + V) := by
          have hc : Ctriv ≤ C := by
            unfold C
            have h := mul_nonneg hCtriv.le (show 0 ≤ P₀ ^ α₀ / Real.log 6 by positivity)
            nlinarith
          simpa only [mul_one] using mul_le_mul hc (show 1 ≤ I + V by linarith) zero_le_one hC.le

end
end OrdinaryV89.LocalizedPrimes

theorem _root_.«OrdinaryV89».«LocalizedPrimes».«localized_prime_bound» : _root_.«OrdinaryV89».«LocalizedPrimesSpec».«localizedPrimeBoundStatement» :=
  @_root_.«OrdinaryV89».«LocalizedPrimes».«localized_prime_bound_conditional» (@_root_.«OrdinaryV89».«KernelRegular».«regular_bound»)
