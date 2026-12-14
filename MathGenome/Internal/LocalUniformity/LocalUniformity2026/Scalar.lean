import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Scalar
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Rough
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Tail
import Mathlib.NumberTheory.AbelSummation
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.LocalUniformity.LocalUniformity2026.FarTwists
open Filter Set
open scoped BigOperators Topology Classical

namespace LocalUniformity.Scalar

noncomputable section
open ScalarSpec

private theorem log_tendsto : Tendsto modelLog atTop atTop :=
  Real.tendsto_log_atTop

private theorem loglog_tendsto : Tendsto modelLogLog atTop atTop :=
  Real.tendsto_log_atTop.comp log_tendsto

private theorem loglog_pow_le (k : ℕ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ X : ℝ in atTop, modelLogLog X ^ k ≤ b * modelLog X := by
  filter_upwards [log_tendsto.eventually ((Real.isLittleO_pow_log_id_atTop (n := k)).def hb),
    loglog_tendsto.eventually_ge_atTop 0, log_tendsto.eventually_ge_atTop 0] with X h hl hL
  change ‖modelLogLog X ^ k‖ ≤ b * ‖modelLog X‖ at h
  rwa [Real.norm_of_nonneg (pow_nonneg hl _), Real.norm_of_nonneg hL] at h

private theorem loglog_pow_le_rpow (k : ℕ) {b r : ℝ} (hb : 0 < b) (hr : 0 < r) :
    ∀ᶠ X : ℝ in atTop, modelLogLog X ^ k ≤ b * modelLog X ^ r := by
  have h := isLittleO_log_rpow_rpow_atTop (k : ℝ) hr
  filter_upwards [log_tendsto.eventually (h.def hb), loglog_tendsto.eventually_ge_atTop 0,
    log_tendsto.eventually_ge_atTop 0] with X hsmall hl hL
  change ‖(modelLogLog X) ^ (k : ℝ)‖ ≤ b * ‖modelLog X ^ r‖ at hsmall
  rwa [Real.rpow_natCast, Real.norm_of_nonneg (pow_nonneg hl _),
    Real.norm_of_nonneg (Real.rpow_nonneg hL _)] at hsmall

private theorem density_pos (R : ℝ) : 0 < roughDensity R := by
  apply Finset.prod_pos
  intro p hp
  have hp' := ((mem_primesUpTo R p).mp hp).1.one_lt
  have hc : (1 : ℝ) < p := by exact_mod_cast hp'
  exact sub_pos.mpr ((div_lt_one (by positivity)).mpr hc)

private theorem arch_norm (v : ℝ) (n : ℕ) : ‖archimedeanTwist v n‖ = 1 := by
  simp only [archimedeanTwist, Complex.norm_exp, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, zero_mul, sub_zero, Real.exp_zero]

private theorem arch_mul (v : ℝ) {d n : ℕ} (hd : 0 < d) (hn : 0 < n) :
    archimedeanTwist v (d * n) = archimedeanTwist v d * archimedeanTwist v n := by
  rw [archimedeanTwist, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
  simp [archimedeanTwist, mul_add, Complex.exp_add]

private theorem arch_add (v w : ℝ) (n : ℕ) :
    archimedeanTwist (v + w) n = archimedeanTwist v n * archimedeanTwist w n := by
  simp [archimedeanTwist, add_mul, Complex.exp_add]

private theorem char_mul {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (d n : ℕ) :
    characterSequence χ (d * n) = characterSequence χ d * characterSequence χ n := by
  simp [characterSequence]

private theorem char_norm_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (n : ℕ) :
    ‖characterSequence χ n‖ ≤ 1 := χ.norm_le_one _

private theorem rough_sum_filter (R Z : ℝ) (b : ArithmeticSequence)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (v : ℝ) :
    RoughSpec.twistedRoughSum R Z b χ v =
      ∑ n ∈ (initialSegment ⌊Z⌋₊).filter (· ∈ roughNumbers R),
        b n * conjugate (characterSequence χ n) * archimedeanTwist (-v) n := by
  classical
  unfold RoughSpec.twistedRoughSum
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n _
  by_cases h : n ∈ roughNumbers R <;> simp [roughCoefficients, h]

private theorem rough_sum_norm_le (R Z M : ℝ) (b : ArithmeticSequence)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (v : ℝ)
    (hb : ∀ n : ℕ, 0 < n → ‖b n‖ ≤ M) :
    ‖RoughSpec.twistedRoughSum R Z b χ v‖ ≤ M * (TailSpec.roughCount R Z : ℝ) := by
  classical
  rw [rough_sum_filter]
  refine (norm_sum_le _ _).trans ?_
  have hc : (initialSegment ⌊Z⌋₊).filter (· ∈ roughNumbers R) =
      (Finset.Ioc 0 ⌊Z⌋₊).filter (· ∈ roughNumbers R) := by
    ext n
    simp [initialSegment, Nat.succ_le_iff]
  calc
    _ ≤ ∑ n ∈ (initialSegment ⌊Z⌋₊).filter (· ∈ roughNumbers R), M := by
      apply Finset.sum_le_sum
      intro n hn
      rw [norm_mul, arch_norm, mul_one, norm_mul, conjugate, norm_star]
      exact (mul_le_mul_of_nonneg_left (char_norm_le χ n) (norm_nonneg _)).trans
        (by simpa using hb n (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1)
    _ = _ := by rw [hc]; simp [TailSpec.roughCount, mul_comm]

private theorem coefficient_eq {f : ArithmeticSequence} {X : ℝ} {a : ModelPair}
    (hf : ¬ ModelSpec.ZeroOnPositive f) (ha : |a.tau| ≤ modelHeight X / 2) :
    ModelSpec.coefficient f X a =
      RoughSpec.twistedRoughSum (modelCutoff X) (modelUpper X) (completeExtension f)
        a.xi.character a.tau / ((modelUpper X * roughDensity (modelCutoff X) : ℝ) : ℂ) := by
  rw [rough_sum_filter, ModelSpec.coefficient, ite_eq_left ⟨hf, ha⟩]

theorem coefficient_size_conditional : coefficientSizeStatement := by
  intro ε hε
  obtain ⟨K, hK, hcount⟩ := Tail.rough_count_asymptotic 1 one_pos
  obtain ⟨c, C, hc, _, hdens⟩ := Tail.density_scale
  filter_upwards [hcount, hdens, loglog_pow_le_rpow 2 (show 0 < ε * c / K by positivity)
    (show 0 < (1 : ℝ) by norm_num), log_tendsto.eventually_ge_atTop 1,
    loglog_tendsto.eventually_ge_atTop 1, eventually_ge_atTop (1 : ℝ)]
    with X hcount hdens hsmall hL hl hX
  intro f a hf _ hnonzero _
  by_cases ha : |a.tau| ≤ modelHeight X / 2
  · have hU : 0 < modelUpper X := mul_pos (by linarith) (Real.exp_pos _)
    have hLU : modelLower X ≤ modelUpper X := by
      unfold modelLower modelUpper
      gcongr
      linarith [pow_nonneg (show 0 ≤ modelLogLog X by linarith) 5]
    have hδ := density_pos (modelCutoff X)
    have hlog : 0 < Real.log (modelCutoff X) := by
      rw [modelCutoff, Real.log_exp]
      positivity
    have hcount' := (abs_le.mp (hcount _ hLU le_rfl)).2
    have hsmall' : K * modelLog X ^ (-(1 : ℝ)) ≤ ε * roughDensity (modelCutoff X) := by
      rw [Real.rpow_neg (by linarith), Real.rpow_one]
      have hle := (le_div_iff₀ hK).mp (show modelLogLog X ^ 2 ≤
          (ε * c * modelLog X) / K from by simpa [div_mul_eq_mul_div] using hsmall)
      have hc' := (div_le_iff₀ hlog).mp hdens.1
      rw [modelCutoff, Real.log_exp] at hlog hc'
      have hL' : 0 < modelLog X := by linarith
      rw [mul_comm K, ← div_eq_inv_mul, div_le_iff₀ hL']
      have h := mul_le_mul_of_nonneg_left hc' (show 0 ≤ ε * modelLog X by positivity)
      apply le_of_mul_le_mul_right _ hlog
      calc
        K * modelLogLog X ^ 2 ≤ ε * c * modelLog X := by simpa [mul_comm] using hle
        _ ≤ (ε * roughDensity (modelCutoff X) * modelLog X) * modelLogLog X ^ 2 := by
          convert h using 1 <;> (try unfold modelCutoff) <;> ring
    rw [coefficient_eq hnonzero ha, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg hU.le hδ.le), div_le_iff₀ (mul_pos hU hδ)]
    have hb := rough_sum_norm_le (modelCutoff X) (modelUpper X) 1 (completeExtension f)
      a.xi.character a.tau (ModelData.completeExtension_one_bounded f hf)
    rw [one_mul] at hb
    exact hb.trans (by nlinarith [mul_le_mul_of_nonneg_left hsmall' hU.le])
  · simp [ModelSpec.coefficient, ha]
    positivity

theorem coefficient_bound_conditional :
    FarTwistsSpec.coefficientBoundStatement → FarTwistsSpec.coefficientBoundStatement :=
  fun h => h

theorem far_twists_conditional :
    FarTwistsSpec.farTwistsStatement → FarTwistsSpec.farTwistsStatement :=
  fun h => h

private theorem rough_dvd {R : ℝ} {m n : ℕ} (hm : 0 < m) (hd : m ∣ n)
    (hn : n ∈ roughNumbers R) : m ∈ roughNumbers R := by
  refine ⟨hm, fun p hp => hn.2 p ?_⟩
  obtain ⟨hpp, hpm, _⟩ := Nat.mem_primeFactors.mp hp
  exact Nat.mem_primeFactors.mpr ⟨hpp, hpm.trans hd, hn.1.ne'⟩

private theorem rough_coprime {R : ℝ} {q n : ℕ} (hq : 0 < q) (hqR : (q : ℝ) ≤ R)
    (hn : n ∈ roughNumbers R) : n.Coprime q := by
  by_contra h
  obtain ⟨p, hp, hpn, hpq⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  exact (not_lt_of_ge ((show (p : ℝ) ≤ q by exact_mod_cast Nat.le_of_dvd hq hpq).trans hqR))
    (hn.2 p (Nat.mem_primeFactors.mpr ⟨hp, hpn, hn.1.ne'⟩))

private theorem complete_on_rough {f : ArithmeticSequence} {X : ℝ} {a : ModelPair}
    (hf : ¬ ModelSpec.ZeroOnPositive f) {n : ℕ} (hn : n ∈ roughNumbers (modelCutoff X)) :
    ModelSpec.complete f X a n = characterTwist a.xi.character a.tau n := by
  rw [ModelSpec.complete, ite_eq_right hf]
  revert hn
  induction n using Nat.recOnMul with
  | zero => exact fun h => (Nat.lt_irrefl _ h.1).elim
  | one =>
    intro _
    simp [ModelData.completeModel_one, characterTwist, characterSequence, archimedeanTwist]
  | prime p hp =>
    intro hn
    have hRp := hn.2 p (Nat.mem_primeFactors.mpr ⟨hp, dvd_rfl, hp.ne_zero⟩)
    have h₁ := ModelData.completeModel_prime_pow (modelCutoff X) f a.xi.character a.tau p 1 hp
    have h₂ := ModelData.model_prime_pow (modelCutoff X) f a.xi.character a.tau p 1 hp one_pos
    simp only [pow_one, ite_eq_right (not_le.mpr hRp)] at h₁ h₂
    exact h₁.trans h₂
  | mul m n hm hn =>
    intro hmn
    have hm₀ : 0 < m := Nat.pos_of_mul_pos_right hmn.1
    have hn₀ : 0 < n := Nat.pos_of_mul_pos_left hmn.1
    have he : completeModel (modelCutoff X) f a.xi.character a.tau (m * n) =
        completeModel (modelCutoff X) f a.xi.character a.tau m *
        completeModel (modelCutoff X) f a.xi.character a.tau n :=
      ModelData.completeModel_multiplicative _ _ _ _ _ _ hm₀ hn₀
    rw [he,
      hm (rough_dvd hm₀ (dvd_mul_right m n) hmn), hn (rough_dvd hn₀ (dvd_mul_left n m) hmn)]
    simp only [characterTwist, char_mul, arch_mul _ hm₀ hn₀]
    ring

private theorem complete_rough_sum_center {f : ArithmeticSequence} {X : ℝ} {a : ModelPair}
    (hf : ¬ ModelSpec.ZeroOnPositive f) (hq : (a.xi.level : ℝ) ≤ modelCutoff X) (Z : ℝ) :
    RoughSpec.twistedRoughSum (modelCutoff X) Z (ModelSpec.complete f X a)
        a.xi.character a.tau = (TailSpec.roughCount (modelCutoff X) Z : ℂ) := by
  rw [rough_sum_filter]
  have hs : ∀ n ∈ (initialSegment ⌊Z⌋₊).filter (· ∈ roughNumbers (modelCutoff X)),
      ModelSpec.complete f X a n * conjugate (characterSequence a.xi.character n) *
        archimedeanTwist (-a.tau) n = (1 : ℂ) := by
    intro n hn
    have hr := (Finset.mem_filter.mp hn).2
    rw [complete_on_rough hf hr, characterTwist]
    let z := characterSequence a.xi.character n
    have hu := (ZMod.isUnit_iff_coprime n a.xi.level.val).mpr
      (rough_coprime a.xi.level.prop hq hr)
    have hz : ‖z‖ = 1 := a.xi.character.unit_norm_eq_one hu.unit
    have hc : z * conjugate z = 1 := by
      change z * (starRingEnd ℂ) z = 1
      rw [Complex.mul_conj, ← Complex.sq_norm, hz]
      norm_num
    have ht : archimedeanTwist a.tau n * archimedeanTwist (-a.tau) n = 1 := by
      rw [← arch_add, add_neg_cancel]
      simp [archimedeanTwist]
    change z * archimedeanTwist a.tau n * conjugate z * archimedeanTwist (-a.tau) n = 1
    calc
      _ = (z * conjugate z) * (archimedeanTwist a.tau n * archimedeanTwist (-a.tau) n) := by ring
      _ = _ := by rw [hc, ht, mul_one]
  rw [Finset.sum_congr rfl hs]
  simp [TailSpec.roughCount, initialSegment, show Finset.Icc 1 ⌊Z⌋₊ = Finset.Ioc 0 ⌊Z⌋₊ by
    ext n; simp [Nat.succ_le_iff]]

private theorem rough_sum_remainder (X Z : ℝ) (f : ArithmeticSequence) (a : ModelPair)
    (ψ : ModelCharacter) (v : ℝ) :
    RoughSpec.twistedRoughSum (modelCutoff X) Z (completeRemainder f X a) ψ.character v =
      RoughSpec.twistedRoughSum (modelCutoff X) Z (completeExtension f) ψ.character v -
        ModelSpec.coefficient f X a *
          RoughSpec.twistedRoughSum (modelCutoff X) Z (ModelSpec.complete f X a) ψ.character v := by
  simp only [rough_sum_filter, Finset.mul_sum, ← Finset.sum_sub_distrib, completeRemainder]
  apply Finset.sum_congr rfl
  intro n _
  ring

private theorem height_margin (A : ℝ) (hA : 1 ≤ A) :
    ∀ᶠ X : ℝ in atTop, modelUpperLog X ≤ modelHeight X / 2 ∧
      X ^ A + 2 * modelLog X ^ (1 / 50 : ℝ) ≤ modelHeight X / 2 := by
  filter_upwards [loglog_pow_le 5 one_pos, loglog_tendsto.eventually_ge_atTop (A + 2),
    eventually_ge_atTop (4 : ℝ), log_tendsto.eventually_ge_atTop 1] with X hp hl hX hL
  have hXp : 0 < X := by linarith
  have hH : 8 * X ^ A ≤ modelHeight X := by
    calc
      _ ≤ X ^ (2 : ℝ) * X ^ A := by
        gcongr
        rw [Real.rpow_two]
        nlinarith
      _ = X ^ (A + 2) := by rw [add_comm A, Real.rpow_add hXp]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) hl
  have hLX : modelLog X ≤ X := (Real.log_le_sub_one_of_pos hXp).trans (by linarith)
  have hXA : X ≤ X ^ A := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ X) hA
  have hT : modelLog X ^ (1 / 50 : ℝ) ≤ X := by
    refine le_trans ?_ hLX
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hL
      (show (1 / 50 : ℝ) ≤ 1 by norm_num)
  have hUL : modelUpperLog X = modelLog X + modelLogLog X ^ 5 := by
    simp [modelUpperLog, modelUpper, modelLog, Real.log_mul hXp.ne' (Real.exp_ne_zero _)]
  constructor <;> linarith

theorem near_at_center_conditional : nearAtCenterStatement := by
  obtain ⟨B, X₀, hB, _, hstable⟩ := Rough.rough_stability
  obtain ⟨K, hK, hcount⟩ := Tail.rough_count_asymptotic (1 / 5) (by norm_num)
  refine ⟨B + 2 * K, by positivity, ?_⟩
  intro A hA
  filter_upwards [hcount, eventually_ge_atTop X₀, eventually_ge_atTop (1 : ℝ),
    coefficient_size_conditional 1 one_pos, height_margin A hA] with X hc hX₀ hX hsize hmargin
  intro f a hf hmul hnza ha ht Z hZ
  have hτ := ht.trans hmargin.2
  have hq := ha.1.1
  have hpR : 1 ≤ modelCutoff X := Real.one_le_exp (sq_nonneg _)
  have hlevel : (a.xi.level : ℝ) ≤ modelCutoff X := by
    have h : a.xi.character.conductor = a.xi.level.val :=
      (DirichletCharacter.isPrimitive_def _).mp a.xi.primitive
    change (a.xi.level.val : ℝ) ≤ _
    rw [← h]
    exact hq.trans (Real.sqrt_le_self_iff.mpr (.inr hpR))
  have himax : ∀ u : ℝ, |u - a.tau| ≤ modelUpperLog X →
      ModelSpec.objective f X a.xi u ≤ ModelSpec.objective f X a.xi a.tau := by
    intro u hu
    apply ha.2 ⟨a.xi, u⟩
    refine ⟨hq, ?_⟩
    calc
      |u| = |u - a.tau + a.tau| := by rw [sub_add_cancel]
      _ ≤ |u - a.tau| + |a.tau| := abs_add_le ..
      _ ≤ modelHeight X := by linarith [hmargin.1]
  have hs := hstable X hX₀ (completeExtension f) (ModelData.completeExtension_one_bounded f hf)
    (ModelData.completeExtension_multiplicative f) (Or.inl (ModelData.completeExtension_one f))
    a.xi.character a.xi.primitive (by rwa [← Real.sqrt_eq_rpow]) a.tau
    (by simpa [ModelSpec.objective, MaxKernelSpec.vertical, MaxKernelSpec.abscissa] using himax)
    Z hZ
  have hZp : 0 < Z := (mul_pos (show 0 < X by linarith) (Real.exp_pos _)).trans_le hZ.1
  have hUp : 0 < modelUpper X := mul_pos (by linarith) (Real.exp_pos _)
  have hδ := density_pos (modelCutoff X)
  let c := ModelSpec.coefficient f X a
  let S := RoughSpec.twistedRoughSum (modelCutoff X) Z (completeExtension f) a.xi.character a.tau
  let U := RoughSpec.twistedRoughSum (modelCutoff X) (modelUpper X)
    (completeExtension f) a.xi.character a.tau
  have hU : U / (modelUpper X : ℂ) = c * (roughDensity (modelCutoff X) : ℂ) := by
    dsimp [c]
    rw [coefficient_eq hnza hτ, Complex.ofReal_mul]
    change U / (modelUpper X : ℂ) =
      (U / ((modelUpper X : ℂ) * (roughDensity (modelCutoff X) : ℂ))) *
        (roughDensity (modelCutoff X) : ℂ)
    field_simp [show (modelUpper X : ℂ) ≠ 0 by exact_mod_cast hUp.ne',
      show (roughDensity (modelCutoff X) : ℂ) ≠ 0 by exact_mod_cast hδ.ne']
  have hS : ‖S - c * ((roughDensity (modelCutoff X) * Z : ℝ) : ℂ)‖ ≤
      B * (Z * modelLog X ^ (-(1 / 5 : ℝ))) := by
    change ‖S / (Z : ℂ) - U / (modelUpper X : ℂ)‖ ≤ _ at hs
    rw [hU] at hs
    have heq : (S / (Z : ℂ) - c * (roughDensity (modelCutoff X) : ℂ)) * (Z : ℂ) =
        S - c * ((roughDensity (modelCutoff X) * Z : ℝ) : ℂ) := by
      rw [sub_mul, div_mul_cancel₀ _ (by exact_mod_cast hZp.ne'), Complex.ofReal_mul, mul_assoc]
    rw [← heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hZp.le]
    calc
      _ ≤ (B * modelLog X ^ (-(1 / 5 : ℝ))) * Z := mul_le_mul_of_nonneg_right hs hZp.le
      _ = _ := by ring
  rw [rough_sum_remainder, complete_rough_sum_center hnza hlevel]
  change ‖S - c * (TailSpec.roughCount (modelCutoff X) Z : ℂ)‖ ≤ _
  let δZ : ℝ := roughDensity (modelCutoff X) * Z
  let N : ℕ := TailSpec.roughCount (modelCutoff X) Z
  calc
    _ ≤ ‖S - c * (δZ : ℂ)‖ + ‖c * (((δZ - (N : ℝ)) : ℝ) : ℂ)‖ := by
      convert norm_add_le (S - c * (δZ : ℂ)) (c * (((δZ - (N : ℝ)) : ℝ) : ℂ)) using 1
      simp only [Complex.ofReal_sub, Complex.ofReal_natCast]
      congr 1
      ring
    _ ≤ B * (Z * modelLog X ^ (-(1 / 5 : ℝ))) +
        2 * (K * Z * modelLog X ^ (-(1 / 5 : ℝ))) := by
      refine add_le_add hS ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
      exact mul_le_mul (by have h := hsize f a hf hmul hnza ha; norm_num at h; exact h) (hc Z hZ.1 hZ.2) (abs_nonneg _) (by norm_num)
    _ = _ := by ring

private theorem sum_prefix_zero (c : ℕ → ℂ) (hc : c 0 = 0) (N : ℕ) :
    ∑ n ∈ Finset.Icc 0 N, c n = ∑ n ∈ initialSegment N, c n := by
  have h : Finset.Icc 0 N = insert 0 (initialSegment N) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_insert, initialSegment, zero_le, true_and]
    omega
  rw [h, Finset.sum_insert (by simp [initialSegment]), hc, zero_add]

private theorem twist_real_norm (w x : ℝ) :
    ‖Complex.exp ((w : ℂ) * Complex.I * (Real.log x : ℂ))‖ = 1 := by
  simp only [Complex.norm_exp, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, Real.exp_zero]

private theorem partial_twist (c : ℕ → ℂ) (hc : c 0 = 0) {Y Z B M : ℝ}
    (hY : 0 < Y) (hYZ : Y ≤ Z) (hB : 0 ≤ B)
    (hM : ∀ n : ℕ, 0 < n → ‖c n‖ ≤ M)
    (hS : ∀ x ∈ Icc Y Z, ‖∑ n ∈ initialSegment ⌊x⌋₊, c n‖ ≤ B * x)
    (w : ℝ) :
    ‖∑ n ∈ initialSegment ⌊Z⌋₊, archimedeanTwist w n * c n‖ ≤
      M * Y + B * Z * (2 + |w|) := by
  let g : ℝ → ℂ := fun x => Complex.exp ((w : ℂ) * Complex.I * (Real.log x : ℂ))
  let g' : ℝ → ℂ := fun x => ((w : ℂ) * Complex.I * ((x⁻¹ : ℝ) : ℂ)) * g x
  have hd (x : ℝ) (hx : x ∈ Icc Y Z) : HasDerivAt g (g' x) x := by
    have hx₀ := (hY.trans_le hx.1).ne'
    simpa only [g, g', mul_comm (g x), mul_comm (Complex.exp _)] using
      ((((Real.hasDerivAt_log hx₀).ofReal_comp).const_mul ((w : ℂ) * Complex.I)).cexp)
  have hgd : ContinuousOn g' (Icc Y Z) := by
    have hlog : ContinuousOn Real.log (Icc Y Z) :=
      Real.continuousOn_log.mono (fun x hx => (hY.trans_le hx.1).ne')
    exact (continuousOn_const.mul
      (Complex.continuous_ofReal.comp_continuousOn (continuousOn_id.inv₀
        (fun x hx => (hY.trans_le hx.1).ne')))).mul
      ((continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hlog)).cexp)
  have heqd : EqOn (deriv g) g' (Icc Y Z) := fun x hx => (hd x hx).deriv
  have hint : MeasureTheory.IntegrableOn (deriv g) (Icc Y Z) :=
    (hgd.integrableOn_compact isCompact_Icc).congr_fun heqd.symm measurableSet_Icc
  have habel := sum_mul_eq_sub_sub_integral_mul (c := c) hY.le hYZ
    (fun x hx => (hd x hx).differentiableAt) hint
  simp_rw [sum_prefix_zero c hc] at habel
  have hnorm (x : ℝ) : ‖g x‖ = 1 := twist_real_norm w x
  have hi : ‖∫ x in Ioc Y Z, deriv g x * ∑ n ∈ initialSegment ⌊x⌋₊, c n‖ ≤
      (B * |w|) * (Z - Y) := by
    have hm : MeasureTheory.volume (Ioc Y Z) < ⊤ := by
      rw [Real.volume_Ioc]
      exact ENNReal.ofReal_lt_top
    convert MeasureTheory.norm_setIntegral_le_of_norm_le_const hm
      (f := fun x => deriv g x * ∑ n ∈ initialSegment ⌊x⌋₊, c n)
      (C := B * |w|) ?_ using 1
    · rw [MeasureTheory.measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hYZ)]
    · intro x hx
      have hx' : x ∈ Icc Y Z := ⟨hx.1.le, hx.2⟩
      have hx₀ := hY.trans hx.1
      rw [heqd hx', norm_mul, show ‖g' x‖ = |w| * x⁻¹ by
        simp [g', hnorm, abs_of_pos hx₀]]
      calc
        _ ≤ (|w| * x⁻¹) * (B * x) :=
          mul_le_mul_of_nonneg_left (hS x hx') (by positivity)
        _ = _ := by field_simp
  have hlow : ‖∑ n ∈ initialSegment ⌊Y⌋₊, g n * c n‖ ≤ M * Y := by
    have hM₀ := (norm_nonneg (c 1)).trans (hM 1 one_pos)
    calc
      _ ≤ ∑ n ∈ initialSegment ⌊Y⌋₊, M := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
        rw [norm_mul, hnorm, one_mul]
        exact hM n (Finset.mem_Icc.mp hn).1
      _ = M * (⌊Y⌋₊ : ℝ) := by simp [initialSegment, Nat.card_Icc, mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.floor_le hY.le) hM₀
  have hunion : initialSegment ⌊Z⌋₊ =
      initialSegment ⌊Y⌋₊ ∪ Finset.Ioc ⌊Y⌋₊ ⌊Z⌋₊ := by
    ext n
    have hh := Nat.floor_le_floor hYZ
    simp only [initialSegment, Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_union]
    omega
  have hdis : Disjoint (initialSegment ⌊Y⌋₊) (Finset.Ioc ⌊Y⌋₊ ⌊Z⌋₊) := by
    rw [Finset.disjoint_left]
    exact fun n h₁ h₂ => (not_lt_of_ge (Finset.mem_Icc.mp h₁).2) (Finset.mem_Ioc.mp h₂).1
  change ‖∑ n ∈ initialSegment ⌊Z⌋₊, g n * c n‖ ≤ _
  rw [hunion, Finset.sum_union hdis, habel]
  refine (norm_add_le _ _).trans (add_le_add hlow ?_)
  have hs' : ‖g Z * ∑ n ∈ initialSegment ⌊Z⌋₊, c n -
      g Y * ∑ n ∈ initialSegment ⌊Y⌋₊, c n‖ ≤ B * Z + B * Y := by
    refine (norm_sub_le _ _).trans ?_
    simp_rw [norm_mul, hnorm, one_mul]
    exact add_le_add (hS Z ⟨hYZ, le_rfl⟩) (hS Y ⟨le_rfl, hYZ⟩)
  exact (norm_sub_le _ _).trans ((add_le_add hs' hi).trans (by
    nlinarith [mul_le_mul_of_nonneg_left hYZ hB,
      mul_nonneg (mul_nonneg hB (abs_nonneg w)) hY.le]))

private theorem remainder_norm_le {f : ArithmeticSequence} {X : ℝ} {a : ModelPair}
    (hf : OneBounded f) (hn : ¬ ModelSpec.ZeroOnPositive f)
    (hc : ‖ModelSpec.coefficient f X a‖ ≤ 2) (n : ℕ) (hn₀ : 0 < n) :
    ‖completeRemainder f X a n‖ ≤ 3 := by
  have hm : OneBounded (ModelSpec.complete f X a) := by
    rw [ModelSpec.complete, ite_eq_right hn]
    exact ModelData.completeModel_one_bounded _ _ _ _ hf
  exact (norm_sub_le _ _).trans (by
    rw [norm_mul]
    linarith [ModelData.completeExtension_one_bounded f hf n hn₀,
      mul_le_mul hc (hm n hn₀) (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)])

private theorem same_character {ψ ξ : ModelCharacter}
    (h : (⟨(ψ.level : ℕ), ψ.character⟩ : Σ q : ℕ, DirichletCharacter ℂ q) =
      ⟨(ξ.level : ℕ), ξ.character⟩) : ψ = ξ := by
  rcases ψ with ⟨p, ψ, hp⟩
  rcases ξ with ⟨q, ξ, hq⟩
  have he : p = q := Subtype.ext (congrArg Sigma.fst h)
  subst q
  have hh := Sigma.mk.inj_iff.mp h
  have hψ : ψ = ξ := eq_of_heq hh.2
  subst ξ
  rfl

private theorem rough_lower_margin {X Z : ℝ} (hX : 0 < X) (hl : 1 ≤ modelLogLog X)
    (hL : 0 < modelLog X)
    (hZ : X * Real.exp (-(modelLogLog X ^ 5) / 2) ≤ Z) :
    modelLower X ≤ Z * modelLog X ^ (-(1 / 10 : ℝ)) := by
  let l := modelLogLog X
  have hp : l ≤ l ^ 5 := by
    simpa using pow_le_pow_right₀ hl (show (1 : ℕ) ≤ 5 by decide)
  have he : -(l ^ 5) ≤ -(l ^ 5) / 2 + (- (1 / 10 : ℝ)) * l := by linarith
  calc
    modelLower X ≤ X * Real.exp (-(l ^ 5) / 2 + (-(1 / 10 : ℝ)) * l) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) hX.le
    _ = (X * Real.exp (-(l ^ 5) / 2)) * modelLog X ^ (-(1 / 10 : ℝ)) := by
      rw [Real.exp_add, Real.rpow_def_of_pos hL, mul_assoc, mul_comm (-(1 / 10 : ℝ))]
      rfl
    _ ≤ _ := mul_le_mul_of_nonneg_right hZ (Real.rpow_nonneg hL.le _)

theorem rough_difference_conditional (hfar : FarTwistsSpec.farTwistsStatement) :
    roughDifferenceStatement := by
  obtain ⟨γ, k, _, _, _, hk, hfar⟩ := hfar
  obtain ⟨B, hB, hnear⟩ := near_at_center_conditional
  let κ := min k (1 / 10 : ℝ)
  refine ⟨κ, lt_min hk (by norm_num), ?_⟩
  intro A C hA hC
  obtain ⟨K, hK, hfar⟩ := hfar A C hA hC
  refine ⟨3 * K + (3 + 4 * B), by positivity, ?_⟩
  filter_upwards [hfar, hnear A hA, coefficient_size_conditional 1 one_pos,
    eventually_ge_atTop (1 : ℝ), log_tendsto.eventually_ge_atTop 1,
    loglog_tendsto.eventually_ge_atTop 1] with X hfar hnear hcoef hX hL hl
  intro f a hf hm hn ha ψ hψ v hv Z hZ
  let T := modelLog X ^ (1 / 50 : ℝ)
  have hT : 1 ≤ T := Real.one_le_rpow hL (by norm_num)
  have hLp : 0 < modelLog X := by linarith
  have hpow (r : ℝ) : 0 < modelLog X ^ r := Real.rpow_pos_of_pos hLp _
  have hr₁ : modelLog X ^ (-k) ≤ modelLog X ^ (-κ) :=
    Real.rpow_le_rpow_of_exponent_le hL (neg_le_neg (min_le_left _ _))
  have hr₂ : modelLog X ^ (-(1 / 10 : ℝ)) ≤ modelLog X ^ (-κ) :=
    Real.rpow_le_rpow_of_exponent_le hL (neg_le_neg (min_le_right _ _))
  have hy := rough_lower_margin (by linarith : 0 < X) hl hLp hZ.1
  have hy₀ : 0 < modelLower X := mul_pos (by linarith) (Real.exp_pos _)
  have hZ₀ : 0 < Z := (mul_pos (by linarith : 0 < X) (Real.exp_pos _)).trans_le hZ.1
  have hZZ : modelLower X ≤ Z := hy.trans (mul_le_of_le_one_right hZ₀.le
    (Real.rpow_le_one_of_one_le_of_nonpos hL (by norm_num)))
  have hc : ‖ModelSpec.coefficient f X a‖ ≤ 2 := by norm_num at hcoef; exact hcoef f a hf hm hn ha
  by_cases h : (⟨(ψ.level : ℕ), ψ.character⟩ : Σ q : ℕ, DirichletCharacter ℂ q) ≠
      ⟨(a.xi.level : ℕ), a.xi.character⟩ ∨ 2 * T < |v - a.tau|
  · have hfar' := hfar f a hf hm hn ha ψ hψ v hv h
    have h1 := (hfar' (completeExtension f) (.inl rfl)).2 Z ⟨hZZ, hZ.2⟩
    have h2 := (hfar' (ModelSpec.complete f X a) (.inr rfl)).2 Z ⟨hZZ, hZ.2⟩
    rw [rough_sum_remainder]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]
    have hh := mul_le_mul hc h2 (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
    calc
      _ ≤ 3 * K * (Z * modelLog X ^ (-k)) := by linarith
      _ ≤ _ := by gcongr; linarith
  · push Not at h
    have he := same_character h.1
    subst ψ
    have ht : |a.tau| ≤ X ^ A + 2 * T := by
      calc
        |a.tau| = |v + -(v - a.tau)| := by ring_nf
        _ ≤ |v| + |-(v - a.tau)| := abs_add_le ..
        _ ≤ _ := by rw [abs_neg]; linarith [h.2]
    let b := completeRemainder f X a
    let c : ℕ → ℂ := fun n => roughCoefficients (modelCutoff X) b a.xi.character n *
      archimedeanTwist (-a.tau) n
    have hc0 : c 0 = 0 := by simp [c, roughCoefficients, roughNumbers]
    have hcn (n : ℕ) (hn₀ : 0 < n) : ‖c n‖ ≤ 3 := by
      by_cases hr : n ∈ roughNumbers (modelCutoff X)
      · simp only [c, roughCoefficients, ite_eq_left hr, norm_mul, arch_norm, mul_one,
          conjugate, norm_star]
        exact (mul_le_mul_of_nonneg_left (char_norm_le a.xi.character n)
          (norm_nonneg _)).trans (by simpa using remainder_norm_le hf hn hc n hn₀)
      · norm_num [c, roughCoefficients, hr]
    have hS (x : ℝ) (hx : x ∈ Icc (modelLower X) Z) :
        ‖∑ n ∈ initialSegment ⌊x⌋₊, c n‖ ≤
          (B * modelLog X ^ (-(1 / 5 : ℝ))) * x := by
      simpa [mul_left_comm, mul_comm, mul_assoc, c, b, RoughSpec.twistedRoughSum] using
        hnear f a hf hm hn ha ht x ⟨hx.1, hx.2.trans hZ.2⟩
    have htw := partial_twist c hc0 hy₀ hZZ (show 0 ≤ B * modelLog X ^ (-(1 / 5 : ℝ)) by
      positivity) hcn hS (-(v - a.tau))
    have heq : (∑ n ∈ initialSegment ⌊Z⌋₊, archimedeanTwist (-(v - a.tau)) n * c n) =
        RoughSpec.twistedRoughSum (modelCutoff X) Z b a.xi.character v := by
      apply Finset.sum_congr rfl
      intro n _
      have hh : -v = -(v - a.tau) + -a.tau := by ring
      rw [hh, arch_add]
      dsimp [c]
      ring
    rw [heq, abs_neg] at htw
    have ht' : 2 + |v - a.tau| ≤ 4 * T := by linarith [h.2]
    have hcomp :
        (B * modelLog X ^ (-(1 / 5 : ℝ))) * Z * (4 * T) ≤
          (4 * B) * (Z * modelLog X ^ (-(1 / 10 : ℝ))) := by
      calc
        _ = (4 * B) * (Z * (modelLog X ^ (-(1 / 5 : ℝ)) * T)) := by ring
        _ ≤ _ := by
          dsimp [T]
          rw [← Real.rpow_add hLp]
          gcongr
          norm_num
    calc
      _ ≤ 3 * modelLower X +
          (B * modelLog X ^ (-(1 / 5 : ℝ))) * Z * (2 + |v - a.tau|) := htw
      _ ≤ (3 + 4 * B) * (Z * modelLog X ^ (-(1 / 10 : ℝ))) := by
        have := mul_le_mul_of_nonneg_left hy (show (0 : ℝ) ≤ 3 by norm_num)
        have := (mul_le_mul_of_nonneg_left ht' (show 0 ≤
          (B * modelLog X ^ (-(1 / 5 : ℝ))) * Z by positivity)).trans hcomp
        linarith
      _ ≤ _ := mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left hr₂ hZ₀.le)
        (by positivity) (by positivity)

private theorem factor_split (R : ℝ) (n : ℕ) (hn : 0 < n) :
    ∃ d ∈ smoothNumbers R, ∃ m ∈ roughNumbers R, d * m = n := by
  revert hn
  induction n using Nat.recOnMul with
  | zero => simp
  | one =>
    intro _
    exact ⟨1, ModelData.one_smooth R, 1, ModelData.one_rough R, by simp⟩
  | prime p hp =>
    intro _
    by_cases h : (p : ℝ) ≤ R
    · exact ⟨p, ⟨hp.pos, by simp [hp.primeFactors, h]⟩, 1, ModelData.one_rough R, by simp⟩
    · exact ⟨1, ModelData.one_smooth R, p, ⟨hp.pos, by simp [hp.primeFactors, lt_of_not_ge h]⟩,
        by simp⟩
  | mul n₁ n₂ ih₁ ih₂ =>
    intro h
    obtain ⟨d₁, hd₁, m₁, hm₁, rfl⟩ := ih₁ (Nat.pos_of_mul_pos_right h)
    obtain ⟨d₂, hd₂, m₂, hm₂, rfl⟩ := ih₂ (Nat.pos_of_mul_pos_left h)
    refine ⟨d₁ * d₂, ⟨Nat.mul_pos hd₁.1 hd₂.1, ?_⟩,
      m₁ * m₂, ⟨Nat.mul_pos hm₁.1 hm₂.1, ?_⟩, by ring⟩
    · intro p hp
      rw [Nat.primeFactors_mul hd₁.1.ne' hd₂.1.ne', Finset.mem_union] at hp
      exact hp.elim (hd₁.2 p) (hd₂.2 p)
    · intro p hp
      rw [Nat.primeFactors_mul hm₁.1.ne' hm₂.1.ne', Finset.mem_union] at hp
      exact hp.elim (hm₁.2 p) (hm₂.2 p)

private theorem factor_split_unique {R : ℝ} {d m e n : ℕ}
    (hd : d ∈ smoothNumbers R) (hm : m ∈ roughNumbers R)
    (he : e ∈ smoothNumbers R) (hn : n ∈ roughNumbers R)
    (h : d * m = e * n) : d = e ∧ m = n := by
  have hdEq : d = e := by
    apply Nat.eq_of_factorization_eq hd.1.ne' he.1.ne'
    intro p
    have hh := congrArg (fun k : ℕ => k.factorization p) h
    simp only [Nat.factorization_mul hd.1.ne' hm.1.ne',
      Nat.factorization_mul he.1.ne' hn.1.ne', Finsupp.add_apply] at hh
    by_cases hp : (p : ℝ) ≤ R
    · have hfm : m.factorization p = 0 := by
        by_contra hfm
        exact (not_lt_of_ge hp) (hm.2 p (by simpa [Nat.support_factorization] using
          (Finsupp.mem_support_iff.mpr hfm)))
      have hfn : n.factorization p = 0 := by
        by_contra hfn
        exact (not_lt_of_ge hp) (hn.2 p (by simpa [Nat.support_factorization] using
          (Finsupp.mem_support_iff.mpr hfn)))
      simpa [hfm, hfn] using hh
    · have hzero (d : ℕ) (hd : d ∈ smoothNumbers R) : d.factorization p = 0 := by
        by_contra hh
        exact hp (hd.2 p (by simpa [Nat.support_factorization] using
          (Finsupp.mem_support_iff.mpr hh)))
      rw [hzero d hd, hzero e he]
  exact ⟨hdEq, Nat.eq_of_mul_eq_mul_left hd.1 (hdEq ▸ h)⟩

private theorem floor_product {Z : ℝ} (hZ : 0 ≤ Z) {d m : ℕ} (hd : 0 < d) :
    m ≤ ⌊Z / (d : ℝ)⌋₊ ↔ d * m ≤ ⌊Z⌋₊ := by
  rw [Nat.le_floor_iff (by positivity), Nat.le_floor_iff hZ, Nat.cast_mul,
    le_div_iff₀ (by positivity), mul_comm]

private theorem smooth_rough_sum (R Z : ℝ) (hZ : 0 ≤ Z) (F : ℕ → ℂ) :
    ∑ n ∈ initialSegment ⌊Z⌋₊, F n =
      ∑ d ∈ (initialSegment ⌊Z⌋₊).filter (· ∈ smoothNumbers R),
        ∑ m ∈ (initialSegment ⌊Z / (d : ℝ)⌋₊).filter (· ∈ roughNumbers R), F (d * m) := by
  let ds := (initialSegment ⌊Z⌋₊).filter (· ∈ smoothNumbers R)
  let ms (d : ℕ) := (initialSegment ⌊Z / (d : ℝ)⌋₊).filter (· ∈ roughNumbers R)
  rw [Finset.sum_sigma' ds ms (fun d m => F (d * m))]
  symm
  refine Finset.sum_bij (fun a _ => a.1 * a.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨d, m⟩ h
    change (⟨d, m⟩ : Sigma (fun _ : ℕ => ℕ)) ∈ ds.sigma ms at h
    simp only [Finset.mem_sigma, ds, ms, Finset.mem_filter] at h
    exact Finset.mem_Icc.mpr ⟨Nat.mul_pos h.1.2.1 h.2.2.1,
      (floor_product hZ h.1.2.1).mp (Finset.mem_Icc.mp h.2.1).2⟩
  · rintro ⟨d, m⟩ h ⟨e, n⟩ h' heq
    change (⟨d, m⟩ : Sigma (fun _ : ℕ => ℕ)) ∈ ds.sigma ms at h
    change (⟨e, n⟩ : Sigma (fun _ : ℕ => ℕ)) ∈ ds.sigma ms at h'
    simp only [Finset.mem_sigma, ds, ms, Finset.mem_filter] at h h'
    obtain ⟨rfl, rfl⟩ := factor_split_unique h.1.2 h.2.2 h'.1.2 h'.2.2 heq
    rfl
  · intro n hn
    obtain ⟨hpos, hle⟩ := Finset.mem_Icc.mp hn
    obtain ⟨d, hd, m, hm, rfl⟩ := factor_split R n hpos
    refine ⟨⟨d, m⟩, Finset.mem_sigma.mpr ⟨?_, ?_⟩, rfl⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨hd.1, (Nat.le_of_dvd hpos (dvd_mul_right d m)).trans hle⟩, hd⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨hm.1, (floor_product hZ hd.1).mpr hle⟩, hm⟩

private theorem completeModel_on_smooth {R : ℝ} {f : ArithmeticSequence}
    {q : ℕ} [NeZero q] (ξ : DirichletCharacter ℂ q) (τ : ℝ) {d : ℕ}
    (hd : d ∈ smoothNumbers R) : completeModel R f ξ τ d = completeExtension f d := by
  unfold completeModel completeExtension
  apply Finset.prod_congr rfl
  intro p hp
  have h := (ModelData.small_prime_agreement R f ξ τ p
    (Nat.prime_of_mem_primeFactors hp) (hd.2 p hp)).2.1
  rw [show modelSequence R f ξ τ p = f p from h]

open private smooth_eq_factored from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Tail in
private theorem smooth_reciprocals (R : ℝ) :
    HasSum (fun d : smoothNumbers R => (d.val : ℝ)⁻¹) (roughDensity R)⁻¹ := by
  let F : ℕ → ℝ := fun n => (n : ℝ)⁻¹
  have hf : F 1 = 1 := by simp [F]
  have hmul {m n : ℕ} (_ : m.Coprime n) : F (m * n) = F m * F n := by
    simp [F, mul_comm]
  have hgeom {p : ℕ} (hp : p.Prime) : ‖(p : ℝ)⁻¹‖ < 1 := by
    rw [Real.norm_of_nonneg (by positivity), inv_lt_one₀ (by exact_mod_cast hp.pos)]
    exact_mod_cast hp.one_lt
  have hs {p : ℕ} (hp : p.Prime) : Summable (fun n : ℕ => ‖F (p ^ n)‖) := by
    simpa [F, inv_pow, norm_pow] using (summable_geometric_of_norm_lt_one (hgeom hp)).norm
  have h := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum
      hf @hmul @hs (primesUpTo R)).2
  rw [← smooth_eq_factored] at h
  have heq : ((primesUpTo R).filter Nat.Prime) = primesUpTo R :=
    Finset.filter_true_of_mem (fun p hp => ((mem_primesUpTo R p).mp hp).1)
  rw [heq] at h
  convert h using 1
  unfold roughDensity
  rw [← Finset.prod_inv_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  simpa [F, inv_pow, one_div] using
    (tsum_geometric_of_norm_lt_one (hgeom ((mem_primesUpTo R p).mp hp).1)).symm

private theorem finite_smooth_reciprocals (R : ℝ) (s : Finset ℕ)
    (hs : ∀ d ∈ s, d ∈ smoothNumbers R) :
    ∑ d ∈ s, (d : ℝ)⁻¹ ≤ (roughDensity R)⁻¹ := by
  have h := smooth_reciprocals R
  let e : {d // d ∈ s} ↪ smoothNumbers R :=
    ⟨fun d => ⟨d.val, hs d.val d.prop⟩, fun _ _ he => Subtype.ext (congrArg (fun x : smoothNumbers R => x.val) he)⟩
  have hb := h.summable.sum_le_tsum (s.attach.map e) (fun d _ => by positivity)
  rw [h.tsum_eq, Finset.sum_map] at hb
  change (∑ d ∈ s.attach, ((d.val : ℕ) : ℝ)⁻¹) ≤ _ at hb
  exact (Finset.sum_attach s (fun d : ℕ => (d : ℝ)⁻¹)) ▸ hb

private theorem rough_character_eq {Q : ℕ} [NeZero Q] (χ : DirichletCharacter ℂ Q)
    [NeZero (star χ).conductor] {R : ℝ} {n : ℕ} (hQ : (Q : ℝ) ≤ R)
    (hn : n ∈ roughNumbers R) :
    characterSequence χ n =
      conjugate (characterSequence (star χ).primitiveCharacter n) := by
  have hc := (rough_coprime (Nat.pos_of_ne_zero (NeZero.ne Q)) hQ hn).isCoprime
  have he := (star χ).primitiveCharacter_apply_of_isCoprime hc
  simp only [Int.cast_natCast, MulChar.star_apply] at he
  simp [conjugate, characterSequence, he]

private theorem long_smooth_range (D : ℝ) (hD : 1 ≤ D) :
    ∀ᶠ X : ℝ in atTop, ∀ Z : ℝ, X * modelLog X ^ (-D) ≤ Z →
      Z ≤ X * modelLog X ^ D → ∀ d : ℕ, 0 < d →
        (d : ℝ) ≤ modelDivisorCutoff X →
        Z / (d : ℝ) ∈ Icc (X * Real.exp (-(modelLogLog X ^ 5) / 2)) (modelUpper X) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ), log_tendsto.eventually_ge_atTop 1,
    loglog_tendsto.eventually_ge_atTop (2 * (D + 1))] with X hX hL hl
  intro Z hZ₁ hZ₂ d hd hdx
  let l := modelLogLog X
  have hl₁ : 1 ≤ l := by linarith
  have hl₄ : l ≤ l ^ 4 := by simpa using pow_le_pow_right₀ hl₁ (show 1 ≤ (4 : ℕ) by decide)
  have hbound : D * l + l ^ 4 ≤ l ^ 5 / 2 := by
    rw [pow_succ l 4]
    nlinarith [mul_le_mul_of_nonneg_left hl₄ (show 0 ≤ D by linarith),
      mul_le_mul_of_nonneg_right hl (show 0 ≤ l ^ 4 by positivity)]
  have hLp : 0 < modelLog X := by linarith
  have hZ : 0 ≤ Z := (mul_nonneg (by linarith) (Real.rpow_nonneg hLp.le _)).trans hZ₁
  constructor
  · apply (le_div_iff₀ (by positivity)).mpr
    calc
      (X * Real.exp (-(l ^ 5) / 2)) * (d : ℝ) ≤
          (X * Real.exp (-(l ^ 5) / 2)) * Real.exp (l ^ 4) := mul_le_mul_of_nonneg_left hdx (by positivity)
      _ = X * Real.exp (-(l ^ 5) / 2 + l ^ 4) := by rw [mul_assoc, ← Real.exp_add]
      _ ≤ X * Real.exp (l * -D) := by
        gcongr
        linarith
      _ = X * modelLog X ^ (-D) := by rw [Real.rpow_def_of_pos hLp]; rfl
      _ ≤ _ := hZ₁
  · calc
      Z / (d : ℝ) ≤ Z := div_le_self hZ (by exact_mod_cast hd)
      _ ≤ X * modelLog X ^ D := hZ₂
      _ ≤ modelUpper X := by
        rw [Real.rpow_def_of_pos hLp]
        unfold modelUpper
        change X * Real.exp (l * D) ≤ X * Real.exp (l ^ 5)
        have hl₅ : 0 ≤ l ^ 5 := by positivity
        gcongr
        nlinarith [pow_nonneg (show 0 ≤ l by positivity) 4]

private theorem smooth_convolution_bound {X Z v C k B H E : ℝ} {Q : ℕ} [NeZero Q]
    (χ : DirichletCharacter ℂ Q) (b u : ArithmeticSequence)
    (hZ : 0 ≤ Z) (hL : 0 ≤ modelLog X) (hB : 0 ≤ B) (hH : 0 ≤ H)
    (hQ : (Q : ℝ) ≤ modelLog X ^ C) (hQR : (Q : ℝ) ≤ modelCutoff X)
    (hu : OneBounded u) (hb : ∀ n : ℕ, 0 < n → ‖b n‖ ≤ H)
    (hmul : ∀ d ∈ smoothNumbers (modelCutoff X), ∀ m : ℕ, 0 < m →
      b (d * m) = u d * b m)
    (hrough : ∀ ψ : ModelCharacter, (ψ.character.conductor : ℝ) ≤ modelLog X ^ C →
      ∀ d ∈ smoothNumbers (modelCutoff X), (d : ℝ) ≤ modelDivisorCutoff X →
        ‖RoughSpec.twistedRoughSum (modelCutoff X) (Z / (d : ℝ)) b ψ.character v‖ ≤
          B * (Z / (d : ℝ) * modelLog X ^ (-k)))
    (htail : Summable (TailSpec.smoothTailTerm X))
    (htail' : (∑' n, TailSpec.smoothTailTerm X n) ≤ E) :
    ‖DilSpec.longTwistedSum b χ Z v‖ ≤
      B * (Z * modelLog X ^ (-k)) * (roughDensity (modelCutoff X))⁻¹ + H * Z * E := by
  let R := modelCutoff X
  let χ' : DirichletCharacter ℂ Q := star χ
  let : NeZero χ'.conductor := ⟨χ'.conductor_ne_zero⟩
  let ψ : ModelCharacter := ⟨⟨χ'.conductor, Nat.pos_of_ne_zero χ'.conductor_ne_zero⟩,
    χ'.primitiveCharacter, χ'.primitiveCharacter_isPrimitive⟩
  have hψ : (ψ.character.conductor : ℝ) ≤ modelLog X ^ C := by
    have h := (DirichletCharacter.isPrimitive_def _).mp ψ.primitive
    rw [h]
    have hle : (χ'.conductor : ℝ) ≤ Q := by
      exact_mod_cast (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne Q)) χ'.conductor_dvd_level)
    exact hle.trans hQ
  let ds := (initialSegment ⌊Z⌋₊).filter (· ∈ smoothNumbers R)
  let W (d : ℕ) := u d * characterTwist χ (-v) d
  let S (d : ℕ) := RoughSpec.twistedRoughSum R (Z / (d : ℝ)) b ψ.character v
  have hsum : DilSpec.longTwistedSum b χ Z v = ∑ d ∈ ds, W d * S d := by
    unfold DilSpec.longTwistedSum
    rw [smooth_rough_sum R Z hZ]
    apply Finset.sum_congr rfl
    intro d hd
    have hds : d ∈ smoothNumbers R := (Finset.mem_filter.mp hd).2
    simp only [S, rough_sum_filter, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m hm
    have hr := (Finset.mem_filter.mp hm).2
    have hχ : characterSequence χ m = conjugate (characterSequence ψ.character m) :=
      rough_character_eq χ hQR hr
    rw [hmul d hds m hr.1]
    simp only [W, characterTwist, char_mul, arch_mul _ hds.1 hr.1, hχ]
    ring
  have hterm (d : ℕ) (hd : d ∈ ds) : ‖W d * S d‖ ≤
      B * (Z * modelLog X ^ (-k)) * (d : ℝ)⁻¹ + H * Z * TailSpec.smoothTailTerm X d := by
    have hds : d ∈ smoothNumbers R := (Finset.mem_filter.mp hd).2
    have hd₀ : 0 < (d : ℝ) := by exact_mod_cast hds.1
    have hZd : 0 ≤ Z / (d : ℝ) := by positivity
    have hW : ‖W d‖ ≤ 1 := by
      simp only [W, characterTwist, norm_mul, arch_norm, mul_one]
      exact (mul_le_mul_of_nonneg_left (char_norm_le χ d) (norm_nonneg _)).trans
        (by simpa using hu d hds.1)
    have hprod : ‖W d * S d‖ ≤ ‖S d‖ := by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) hW
    have htailpos : 0 ≤ TailSpec.smoothTailTerm X d := by
      unfold TailSpec.smoothTailTerm
      split <;> positivity
    by_cases hd' : (d : ℝ) ≤ modelDivisorCutoff X
    · refine hprod.trans ((hrough ψ hψ d hds hd').trans ?_)
      rw [show B * (Z / (d : ℝ) * modelLog X ^ (-k)) =
        B * (Z * modelLog X ^ (-k)) * (d : ℝ)⁻¹ by ring]
      exact le_add_of_nonneg_right (by positivity)
    · have hnle : (TailSpec.roughCount R (Z / (d : ℝ)) : ℝ) ≤ Z / (d : ℝ) := by
        refine le_trans ?_ (Nat.floor_le hZd)
        exact_mod_cast (show TailSpec.roughCount R (Z / (d : ℝ)) ≤ ⌊Z / (d : ℝ)⌋₊ by
          unfold TailSpec.roughCount
          simpa using Finset.card_filter_le (s := Finset.Ioc 0 ⌊Z / (d : ℝ)⌋₊) (· ∈ roughNumbers R))
      refine hprod.trans ((rough_sum_norm_le R _ H b ψ.character v hb).trans ?_)
      unfold TailSpec.smoothTailTerm
      rw [ite_eq_left ⟨hds, lt_of_not_ge hd'⟩]
      have hp : (1 : ℝ) ≤ 2 ^ d.primeFactors.card := one_le_pow₀ (by norm_num)
      calc
        _ ≤ H * (Z / (d : ℝ)) := mul_le_mul_of_nonneg_left hnle hH
        _ = H * Z * (1 / (d : ℝ)) := by ring
        _ ≤ H * Z * (2 ^ d.primeFactors.card / (d : ℝ)) := by gcongr
        _ ≤ _ := le_add_of_nonneg_left (by positivity)
  rw [hsum]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  gcongr
  · exact finite_smooth_reciprocals R ds (fun _ hd => (Finset.mem_filter.mp hd).2)
  · exact (htail.sum_le_tsum ds fun d _ => by
      unfold TailSpec.smoothTailTerm
      split <;> positivity).trans htail'

theorem long_sums_conditional (hfar : FarTwistsSpec.farTwistsStatement) :
    longSumsStatement := by
  obtain ⟨k₁, hk₁, hdiff⟩ := rough_difference_conditional hfar
  obtain ⟨γ, k₂, _, _, _, hk₂, hfar⟩ := hfar
  let k := min k₁ k₂
  have hk : 0 < k := lt_min hk₁ hk₂
  refine ⟨k / 2, by positivity, ?_⟩
  intro A C D hA hC hD
  obtain ⟨B₁, hB₁, hdiff⟩ := hdiff A C hA hC
  obtain ⟨B₂, hB₂, hfar⟩ := hfar A C hA hC
  obtain ⟨c, c', hc, _, hδ⟩ := Tail.density_scale
  obtain ⟨E, hE, htail⟩ := Tail.smooth_tail (k / 2) (by positivity)
  let B := B₁ + B₂
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨B + 3 * E, by positivity, ?_⟩
  filter_upwards [hdiff, hfar, hδ, htail, ModelData.cutoff_eventually_gt C,
    loglog_pow_le_rpow 2 hc (show 0 < k / 2 by positivity), long_smooth_range D hD,
    coefficient_size_conditional 1 one_pos, log_tendsto.eventually_ge_atTop 1,
    loglog_tendsto.eventually_ge_atTop 1, eventually_ge_atTop (1 : ℝ)]
    with X hdiff hfar hδ htail hcut hs hrange hsize hL hl hX
  intro f a hf hm hn ha
  have hLp : 0 < modelLog X := by linarith
  have hpow (t : ℝ) : 0 < modelLog X ^ t := Real.rpow_pos_of_pos hLp _
  have hcoef : ‖ModelSpec.coefficient f X a‖ ≤ 2 := by norm_num at hsize; exact hsize f a hf hm hn ha
  have hfc := ModelData.completeExtension_one_bounded f hf
  have hfm := ModelData.completeExtension_multiplicative f
  have hr₁ : modelLog X ^ (-k₁) ≤ modelLog X ^ (-k) :=
    Real.rpow_le_rpow_of_exponent_le hL (neg_le_neg (min_le_left _ _))
  have hr₂ : modelLog X ^ (-k₂) ≤ modelLog X ^ (-k) :=
    Real.rpow_le_rpow_of_exponent_le hL (neg_le_neg (min_le_right _ _))
  have hden : (roughDensity (modelCutoff X))⁻¹ ≤ modelLog X ^ (k / 2) := by
    have hp := density_pos (modelCutoff X)
    have hlog : 0 < modelLogLog X ^ 2 := by positivity
    rw [modelCutoff, Real.log_exp] at hδ
    rw [inv_le_comm₀ hp (hpow _)]
    calc
      (modelLog X ^ (k / 2))⁻¹ ≤ c / modelLogLog X ^ 2 := by
        rw [inv_eq_one_div, div_le_div_iff₀ (hpow _) hlog, one_mul]
        exact hs
      _ ≤ _ := hδ.1
  have finish (b : ArithmeticSequence)
      (hb : ∀ n : ℕ, 0 < n → ‖b n‖ ≤ 3)
      (hmb : ∀ d ∈ smoothNumbers (modelCutoff X), ∀ m : ℕ, 0 < m →
        b (d * m) = completeExtension f d * b m)
      (hr : ∀ ψ : ModelCharacter, (ψ.character.conductor : ℝ) ≤ modelLog X ^ C →
        ∀ v : ℝ, |v| ≤ X ^ A →
          ∀ Z ∈ Icc (X * Real.exp (-(modelLogLog X ^ 5) / 2)) (modelUpper X),
            ‖RoughSpec.twistedRoughSum (modelCutoff X) Z b ψ.character v‖ ≤
              B * (Z * modelLog X ^ (-k))) :
      DilSpec.LongTwistBound A C D (k / 2) (B + 3 * E) X b := by
    intro Z v hZ₁ hZ₂ hv Q _ hQ χ
    have hZ : 0 ≤ Z := (mul_nonneg (show 0 ≤ X by linarith) (hpow _).le).trans hZ₁
    have hbnd := smooth_convolution_bound χ b (completeExtension f) hZ hLp.le hB.le
      (show (0 : ℝ) ≤ 3 by norm_num) hQ (hQ.trans hcut.le) hfc hb hmb
      (fun ψ hψ d hd hd' => hr ψ hψ v hv (Z / (d : ℝ))
        (hrange Z hZ₁ hZ₂ d hd.1 hd')) htail.1 htail.2
    refine hbnd.trans ?_
    calc
      _ ≤ B * (Z * modelLog X ^ (-k)) * modelLog X ^ (k / 2) +
          3 * Z * (E * modelLog X ^ (-(k / 2))) := by
        gcongr
      _ = _ := by
        rw [mul_assoc B (Z * _), mul_assoc Z, ← Real.rpow_add hLp,
          show -k + k / 2 = -(k / 2) by ring]
        unfold modelLog
        ring
  constructor
  · refine finish (completeRemainder f X a) (remainder_norm_le hf hn hcoef) ?_ ?_
    · intro d hd m hm'
      have hg : ModelSpec.complete f X a (d * m) =
          ModelSpec.complete f X a d * ModelSpec.complete f X a m := by
        simp only [ModelSpec.complete, ite_eq_right hn]
        exact ModelData.completeModel_multiplicative _ _ _ _ _ _ hd.1 hm'
      have hgd : ModelSpec.complete f X a d = completeExtension f d := by
        rw [ModelSpec.complete, ite_eq_right hn]
        exact completeModel_on_smooth _ _ hd
      unfold completeRemainder
      have hf' : completeExtension f (d * m) = completeExtension f d * completeExtension f m :=
        hfm d m hd.1 hm'
      rw [hf', hg, hgd]
      ring
    · intro ψ hψ v hv Z hZ
      refine (hdiff f a hf hm hn ha ψ hψ v hv Z hZ).trans ?_
      have hZ₀ : 0 ≤ Z := (mul_nonneg (show 0 ≤ X by linarith)
        (Real.exp_pos _).le).trans hZ.1
      gcongr
      dsimp [B]
      linarith
  · intro hbeyond
    refine finish (completeExtension f) (fun n hn => (hfc n hn).trans (by norm_num))
      (fun d hd m hmp => hfm d m hd.1 hmp) ?_
    intro ψ hψ v hv Z hZ
    have hsep :
        (⟨(ψ.level : ℕ), ψ.character⟩ : Σ q : ℕ, DirichletCharacter ℂ q) ≠
            ⟨(a.xi.level : ℕ), a.xi.character⟩ ∨
          2 * modelLog X ^ (1 / 50 : ℝ) < |v - a.tau| := by
      rcases hbeyond with hc' | ht'
      · left
        intro he
        have h := same_character he
        subst ψ
        exact (not_lt_of_ge hψ) hc'
      · right
        have h := abs_add_le v (-(v - a.tau))
        rw [show v + -(v - a.tau) = a.tau by ring, abs_neg] at h
        linarith
    have hZ₀ : 0 ≤ Z := (mul_nonneg (show 0 ≤ X by linarith)
      (Real.exp_pos _).le).trans hZ.1
    have hy := rough_lower_margin (by linarith : 0 < X) hl hLp hZ.1
    have hZZ : modelLower X ≤ Z := hy.trans (mul_le_of_le_one_right hZ₀
      (Real.rpow_le_one_of_one_le_of_nonpos hL (by norm_num)))
    refine ((hfar f a hf hm hn ha ψ hψ v hv hsep (completeExtension f) (.inl rfl)).2 Z
      ⟨hZZ, hZ.2⟩).trans ?_
    gcongr
    dsimp [B]
    linarith

end

end LocalUniformity.Scalar

theorem _root_.«LocalUniformity».«Scalar».«coefficient_bound» : _root_.«LocalUniformity».«FarTwistsSpec».«coefficientBoundStatement» :=
  @_root_.«LocalUniformity».«Scalar».«coefficient_bound_conditional» (@_root_.«LocalUniformity».«FarTwists».«coefficient_bound»)
theorem _root_.«LocalUniformity».«Scalar».«coefficient_size» : _root_.«LocalUniformity».«ScalarSpec».«coefficientSizeStatement» :=
  @_root_.«LocalUniformity».«Scalar».«coefficient_size_conditional»
theorem _root_.«LocalUniformity».«Scalar».«far_twists» : _root_.«LocalUniformity».«FarTwistsSpec».«farTwistsStatement» :=
  @_root_.«LocalUniformity».«Scalar».«far_twists_conditional» (@_root_.«LocalUniformity».«FarTwists».«far_twists»)
theorem _root_.«LocalUniformity».«Scalar».«long_sums» : _root_.«LocalUniformity».«ScalarSpec».«longSumsStatement» :=
  @_root_.«LocalUniformity».«Scalar».«long_sums_conditional» (@_root_.«LocalUniformity».«FarTwists».«far_twists»)
theorem _root_.«LocalUniformity».«Scalar».«near_at_center» : _root_.«LocalUniformity».«ScalarSpec».«nearAtCenterStatement» :=
  @_root_.«LocalUniformity».«Scalar».«near_at_center_conditional»
theorem _root_.«LocalUniformity».«Scalar».«rough_difference» : _root_.«LocalUniformity».«ScalarSpec».«roughDifferenceStatement» :=
  @_root_.«LocalUniformity».«Scalar».«rough_difference_conditional» (@_root_.«LocalUniformity».«FarTwists».«far_twists»)
