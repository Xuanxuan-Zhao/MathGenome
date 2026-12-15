import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticTruncation
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticIdealInverse
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticPeriodic
import Batteries.Tactic.OpenPrivate

namespace OrdinaryV89.SexticTruncation

open SexticSeriesSpec SexticInverseSeriesSpec
open PowerSeries (coeff constantCoeff)
open Filter
open scoped Topology

noncomputable section

abbrev testPolynomial : SexticTruncationSpec.normalizedTruncationType :=
  @SexticTruncationSpec.testPolynomial
abbrev inversePolynomial : SexticTruncationSpec.normalizedTruncationType :=
  @SexticTruncationSpec.inversePolynomial

open private euler_factor_finite coeff_rescaled_exp phase_norm quotient_character_values
  from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticIdealInverse

private theorem norm_nonneg (t : ℝ) (ht : 0 ≤ t) (A : PowerSeries ℂ) :
    0 ≤ coeffNorm t A :=
  tsum_nonneg fun _ => mul_nonneg (_root_.norm_nonneg _) (pow_nonneg ht _)

private theorem norm_le_of_coeff_le {t : ℝ} (ht : 0 < t) {A B : PowerSeries ℂ}
    (hB : HasFiniteCoeffNorm t B) (h : ∀ k, ‖coeff k A‖ ≤ ‖coeff k B‖) :
    HasFiniteCoeffNorm t A ∧ coeffNorm t A ≤ coeffNorm t B := by
  have h' (k : ℕ) := mul_le_mul_of_nonneg_right (h k) (pow_nonneg ht.le k)
  have hs := hB.2.of_nonneg_of_le (fun k => mul_nonneg (_root_.norm_nonneg _) (pow_nonneg ht.le k)) h'
  exact ⟨⟨ht, hs⟩, hs.tsum_le_tsum h' hB.2⟩

private theorem norm_mul_le {t : ℝ} {A B : PowerSeries ℂ}
    (hA : HasFiniteCoeffNorm t A) (hB : HasFiniteCoeffNorm t B) :
    HasFiniteCoeffNorm t (A * B) ∧ coeffNorm t (A * B) ≤ coeffNorm t A * coeffNorm t B := by
  let a (k : ℕ) := ‖coeff k A‖ * t ^ k
  let b (k : ℕ) := ‖coeff k B‖ * t ^ k
  have hab : Summable (fun p : ℕ × ℕ => a p.1 * b p.2) :=
    summable_mul_of_summable_norm hA.2.norm hB.2.norm
  have hm (k : ℕ) : ‖coeff k (A * B)‖ * t ^ k ≤
      ∑ p ∈ Finset.antidiagonal k, a p.1 * b p.2 := by
    rw [PowerSeries.coeff_mul]
    calc
      _ ≤ (∑ p ∈ Finset.antidiagonal k, ‖coeff p.1 A * coeff p.2 B‖) * t ^ k :=
        mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pow_nonneg hA.1.le _)
      _ = _ := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro p hp
        rw [← Finset.mem_antidiagonal.mp hp, pow_add, norm_mul]
        dsimp [a, b]
        ring
  have hs := summable_sum_mul_antidiagonal_of_summable_mul hab
  have h := hs.of_nonneg_of_le (fun k => mul_nonneg (_root_.norm_nonneg _) (pow_nonneg hA.1.le k)) hm
  refine ⟨⟨hA.1, h⟩, ?_⟩
  calc
    _ ≤ _ := h.tsum_le_tsum hm hs
    _ = _ := (hA.2.tsum_mul_tsum_eq_tsum_sum_antidiagonal hB.2 hab).symm

private theorem norm_poly {t : ℝ} (ht : 0 < t) (P : Polynomial ℂ) :
    HasFiniteCoeffNorm t (P : PowerSeries ℂ) :=
  SexticSeries.hasFiniteCoeffNorm_polynomial ht P

private theorem norm_trunc_le {t : ℝ} {A : PowerSeries ℂ}
    (hA : HasFiniteCoeffNorm t A) (d : ℕ) :
    coeffNorm t (truncLe d A : PowerSeries ℂ) ≤ coeffNorm t A :=
  (norm_le_of_coeff_le hA.1 hA fun k => by
    rw [Polynomial.coeff_coe, truncLe, PowerSeries.coeff_trunc]
    split <;> simp).2

private theorem norm_change_radius {s t : ℝ} (hs : 0 < s) (hst : s ≤ t)
    {A : PowerSeries ℂ} (hA : HasFiniteCoeffNorm t A) :
    HasFiniteCoeffNorm s A ∧ coeffNorm s A ≤ coeffNorm t A := by
  have h (k : ℕ) : ‖coeff k A‖ * s ^ k ≤ ‖coeff k A‖ * t ^ k := by gcongr
  have hs' := hA.2.of_nonneg_of_le
    (fun k => mul_nonneg (_root_.norm_nonneg _) (pow_nonneg hs.le k)) h
  exact ⟨⟨hs, hs'⟩, hs'.tsum_le_tsum h hA.2⟩

private theorem norm_C_mul (t : ℝ) (z : ℂ) (A : PowerSeries ℂ) :
    coeffNorm t (PowerSeries.C z * A) = ‖z‖ * coeffNorm t A := by
  simp only [coeffNorm, PowerSeries.coeff_C_mul, _root_.norm_mul, mul_assoc, tsum_mul_left]

private theorem norm_one (t : ℝ) : coeffNorm t 1 = 1 := by
  unfold coeffNorm
  rw [tsum_eq_single 0]
  · simp
  · intro k hk
    simp [PowerSeries.coeff_one, hk]

private theorem eulerFactor_bound {q : ℕ} [NeZero q] (η : DirichletCharacter ℂ q)
    (v : ℝ) {p : ℕ} (hp : 0 < p) :
    coeffNorm (3 / 2) (eulerFactor η v p) ≤
      1 + Real.exp (‖Real.log (p : ℝ)‖ * (3 / 2)) := by
  let z : ℂ := characterSequence η p * LocalUniformity.archimedeanTwist v p / (p : ℂ) ^ 2
  let t : ℝ := 3 / 2
  let f (k : ℕ) := (‖Real.log (p : ℝ)‖ * t) ^ k / (k.factorial : ℝ)
  have hz : ‖z‖ ≤ 1 := by
    have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
    have hη : ‖characterSequence η p‖ ≤ 1 := DirichletCharacter.norm_le_one _ _
    dsimp [z]
    rw [norm_div, _root_.norm_mul, phase_norm, mul_one, norm_pow, Complex.norm_natCast]
    exact div_le_one_of_le₀ (hη.trans (one_le_pow₀ hp')) (by positivity)
  have hf : HasSum f (Real.exp (‖Real.log (p : ℝ)‖ * t)) :=
    by simpa [f, Real.exp_eq_exp_ℝ] using
      (NormedSpace.expSeries_div_hasSum_exp (‖Real.log (p : ℝ)‖ * t))
  have h1 : HasFiniteCoeffNorm t (1 : PowerSeries ℂ) := by
    simpa using norm_poly (t := t) (by norm_num [t]) (1 : Polynomial ℂ)
  have hpw (k : ℕ) : ‖coeff k (eulerFactor η v p)‖ * t ^ k ≤
      ‖coeff k (1 : PowerSeries ℂ)‖ * t ^ k + f k := by
    unfold eulerFactor
    rw [map_sub]
    change ‖coeff k (1 : PowerSeries ℂ) -
      coeff k (PowerSeries.C z * PowerSeries.rescale (Real.log (p : ℝ) : ℂ)
        (PowerSeries.exp ℂ))‖ * t ^ k ≤ _
    calc
      _ ≤ (‖coeff k (1 : PowerSeries ℂ)‖ +
          ‖coeff k (PowerSeries.C z * PowerSeries.rescale (Real.log (p : ℝ) : ℂ)
            (PowerSeries.exp ℂ))‖) * t ^ k :=
        mul_le_mul_of_nonneg_right (norm_sub_le _ _) (by positivity)
      _ = ‖coeff k (1 : PowerSeries ℂ)‖ * t ^ k + ‖z‖ * f k := by
        rw [add_mul, PowerSeries.coeff_C_mul, coeff_rescaled_exp, _root_.norm_mul]
        simp only [norm_div, norm_pow, Complex.norm_real, Complex.norm_natCast]
        dsimp [f]
        rw [mul_pow]
        ring
      _ ≤ _ := add_le_add_right (mul_le_of_le_one_left (by change 0 ≤ f k; unfold f; positivity) hz) _
  change coeffNorm t _ ≤ _
  calc
    _ ≤ _ := (euler_factor_finite η v p (r := t) (by norm_num [t])).2.tsum_le_tsum hpw (h1.2.add hf.summable)
    _ = _ := by rw [h1.2.tsum_add hf.summable, hf.tsum_eq]; exact congrArg (· + _) (norm_one t)

private theorem norm_prod_le {ι : Type*} {t : ℝ} (ht : 0 < t) (S : Finset ι)
    (A : ι → PowerSeries ℂ) (M : ι → ℝ)
    (h : ∀ p ∈ S, HasFiniteCoeffNorm t (A p) ∧ coeffNorm t (A p) ≤ M p) :
    HasFiniteCoeffNorm t (∏ p ∈ S, A p) ∧
      coeffNorm t (∏ p ∈ S, A p) ≤ ∏ p ∈ S, M p := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, norm_one, le_refl, and_true]
    simpa using norm_poly ht (1 : Polynomial ℂ)
  | insert p S hp ih =>
    simp only [Finset.prod_insert hp]
    obtain ⟨ha, hab⟩ := h p (Finset.mem_insert_self _ _)
    obtain ⟨hb, hbb⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    obtain ⟨hs, hbnd⟩ := norm_mul_le ha hb
    refine ⟨hs, hbnd.trans (mul_le_mul hab hbb (norm_nonneg t ht.le _) ?_)⟩
    exact (norm_nonneg t ht.le _).trans hab

theorem correctionNorm : SexticTruncationSpec.correctionNormStatement := by
  intro S
  obtain ⟨K, hK, hnorm⟩ := SexticPeriodic.nonexceptionalCoeffNorm
  let m (p : ℕ) := 1 + Real.exp (‖Real.log (p : ℝ)‖ * (3 / 2))
  let M := ∏ p ∈ S, m p * m p
  have hM : 0 < M := Finset.prod_pos fun _ _ => by dsimp [m]; positivity
  refine ⟨K * M, mul_pos hK hM, ?_⟩
  intro q _ ψ v hψ hv hS
  let : NeZero (q.lcm 3) := ⟨Nat.lcm_ne_zero (NeZero.ne q) (by decide)⟩
  let η := ψ.mul epsilonThree
  have hseries : characterSeries η v = characterSeries (SexticPeriodicSpec.epsilonTwist ψ) v := by
    ext k
    simp only [characterSeries, PowerSeries.coeff_mk]
    congr 1
    apply tsum_congr
    intro n
    change characterSequence η (n + 1) * _ * _ / _ =
      (SexticPeriodicSpec.epsilonTwist ψ) ((n + 1 : ℕ) : ZMod (q * 3)) * _ * _ / _
    rw [quotient_character_values, SexticPeriodic.epsilonTwistApply]
    rfl
  obtain ⟨ha, hb, hab⟩ := hnorm ψ v hψ hv
  have ht : (0 : ℝ) < 3 / 2 := by norm_num
  have hbnd : coeffNorm (3 / 2) (characterSeries η v) ≤ K * sexticHeight ψ v := by
    rw [hseries]
    exact (le_add_of_nonneg_left (norm_nonneg _ ht.le _)).trans hab
  have hη : HasFiniteCoeffNorm (3 / 2) (characterSeries η v) := hseries ▸ hb
  simp only [correctionSeries, hS]
  change HasFiniteCoeffNorm _ (characterSeries η v * _) ∧ coeffNorm _ (characterSeries η v * _) ≤ _
  obtain ⟨hprod, hpb⟩ := norm_prod_le ht S (fun p => eulerFactor ψ v p * eulerFactor η v p)
    (fun p => m p * m p) (fun p hp => by
      have hpos : 0 < p := by
        rw [← hS] at hp
        exact ((SexticInverseSeries.mem_excludedPrimes ψ).mp hp).1.pos
      obtain ⟨hf, hb⟩ := norm_mul_le (euler_factor_finite ψ v p ht) (euler_factor_finite η v p ht)
      exact ⟨hf, hb.trans (mul_le_mul (eulerFactor_bound ψ v hpos) (eulerFactor_bound η v hpos)
        (norm_nonneg _ ht.le _) (by dsimp [m]; positivity))⟩)
  obtain ⟨hfin, hbound⟩ := norm_mul_le hη hprod
  refine ⟨hfin, hbound.trans ?_⟩
  calc
    _ ≤ (K * sexticHeight ψ v) * M :=
      mul_le_mul hbnd hpb (norm_nonneg _ ht.le _) ((norm_nonneg _ ht.le _).trans hbnd)
    _ = _ := by ring

private theorem truncLe_coeff {k d : ℕ} (h : k ≤ d) (A : PowerSeries ℂ) :
    coeff k (truncLe d A : PowerSeries ℂ) = coeff k A :=
  PowerSeries.coeff_coe_trunc_of_lt (Nat.lt_succ_of_le h)

private theorem truncLt_coeff {k d : ℕ} (h : k < d) (A : PowerSeries ℂ) :
    coeff k (truncLt d A : PowerSeries ℂ) = coeff k A :=
  PowerSeries.coeff_coe_trunc_of_lt h

private theorem constantCoeff_ne_zero {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) (v : ℝ) :
    constantCoeff (characterSeries ψ v) ≠ 0 := by
  have h := congrArg (fun A : PowerSeries ℂ => constantCoeff A)
    (SexticIdealInverse.inverse_identity ψ v)
  simp only [map_mul, map_one] at h
  intro hf
  simp [hf] at h

theorem constantTerms : SexticTruncationSpec.constantTermsStatement := by
  intro q _ ψ v N hN
  have h := congrArg (fun A : PowerSeries ℂ => constantCoeff A)
    (SexticIdealInverse.inverse_identity ψ v)
  simp only [map_mul, map_one] at h
  unfold SexticTruncationSpec.testPolynomial
    SexticTruncationSpec.inversePolynomial
  dsimp only
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, ← Polynomial.coeff_coe,
    ← Polynomial.coeff_coe, truncLe_coeff (Nat.zero_le _), truncLe_coeff (Nat.zero_le _)]
  simp only [PowerSeries.coeff_zero_eq_constantCoeff, map_mul]
  refine ⟨inv_mul_cancel₀ (constantCoeff_ne_zero ψ v), ?_⟩
  have hU : constantCoeff (truncLt N (mobiusSeries ψ v) : PowerSeries ℂ) =
      constantCoeff (mobiusSeries ψ v) := by
    simpa only [PowerSeries.coeff_zero_eq_constantCoeff] using
      truncLt_coeff (Nat.zero_lt_of_lt hN) (mobiusSeries ψ v)
  rw [hU, ← mul_assoc]
  exact h

private theorem norm_truncLt (t : ℝ) (N : ℕ) (A : PowerSeries ℂ) :
    coeffNorm t (truncLt N A : PowerSeries ℂ) =
      ∑ k ∈ Finset.range N, ‖coeff k A‖ * t ^ k := by
  unfold coeffNorm
  rw [tsum_eq_sum (s := Finset.range N)]
  · apply Finset.sum_congr rfl
    intro k hk
    rw [truncLt_coeff (Finset.mem_range.mp hk)]
  · intro k hk
    rw [Polynomial.coeff_coe, truncLt, PowerSeries.coeff_trunc, ite_eq_right (mt Finset.mem_range.mpr hk)]
    simp

private theorem geom_bound (N : ℕ) :
    (∑ k ∈ Finset.range N, (3 / 2 : ℝ) ^ k) ≤ 2 * (3 / 2 : ℝ) ^ N := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [Finset.sum_range_succ, pow_succ]
    linarith

private theorem normalized_product {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q)
    (v : ℝ) (N : ℕ) :
    ((testPolynomial ψ v N * inversePolynomial ψ v N : Polynomial ℂ) : PowerSeries ℂ) =
      (truncLe (2 * N) (characterSeries ψ v) : PowerSeries ℂ) *
      (truncLe (2 * N) (correctionSeries ψ v *
        (truncLt N (mobiusSeries ψ v) : PowerSeries ℂ)) : PowerSeries ℂ) := by
  let z := constantCoeff (characterSeries ψ v)
  let A : PowerSeries ℂ := truncLe (2 * N) (characterSeries ψ v)
  let B : PowerSeries ℂ := truncLe (2 * N) (correctionSeries ψ v *
    (truncLt N (mobiusSeries ψ v) : PowerSeries ℂ))
  simp only [testPolynomial, inversePolynomial, SexticTruncationSpec.testPolynomial,
    SexticTruncationSpec.inversePolynomial, Polynomial.coe_mul, Polynomial.coe_C]
  change (PowerSeries.C z⁻¹ * A) * (PowerSeries.C z * B) = A * B
  calc
    _ = (PowerSeries.C z⁻¹ * PowerSeries.C z) * (A * B) := by ac_rfl
    _ = _ := by rw [← map_mul, inv_mul_cancel₀ (constantCoeff_ne_zero ψ v), map_one, one_mul]

theorem tailNorm : SexticTruncationSpec.tailNormStatement := by
  intro q _ ψ v hψ hv
  let t : ℝ := 3 / 2
  have ht : 0 < t := by norm_num [t]
  let A := characterSeries ψ v
  let C := correctionSeries ψ v
  let U := mobiusSeries ψ v
  let z := constantCoeff A
  obtain ⟨_, _, hA⟩ := SexticPeriodic.nonexceptionalCoeffNorm
  obtain ⟨ha, _, _⟩ := hA ψ v hψ hv
  obtain ⟨_, _, hC⟩ := correctionNorm (excludedPrimes ψ)
  obtain ⟨hc, _⟩ := hC ψ v hψ hv rfl
  obtain ⟨L, hL, hU⟩ := SexticIdealInverse.uniform_coefficient_bound
  have hUb (N : ℕ) : coeffNorm t (truncLt N U : PowerSeries ℂ) ≤ (2 * L) * t ^ N := by
    rw [norm_truncLt]
    calc
      _ ≤ ∑ k ∈ Finset.range N, L * t ^ k := by
        apply Finset.sum_le_sum
        intro k _
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg ht.le _)
        simpa only [U, mobiusSeries, PowerSeries.coeff_mk] using hU ψ v k
      _ = L * (∑ k ∈ Finset.range N, t ^ k) := (Finset.mul_sum ..).symm
      _ ≤ L * (2 * t ^ N) := mul_le_mul_of_nonneg_left (geom_bound N) hL.le
      _ = _ := by ring
  refine ⟨1 + coeffNorm t A * (coeffNorm t C * (2 * L)), ?_, ?_⟩
  · have := norm_nonneg t ht.le A
    have := norm_nonneg t ht.le C
    positivity
  intro N _
  let V : PowerSeries ℂ := truncLt N U
  let D : PowerSeries ℂ := truncLe (2 * N) A
  let E : PowerSeries ℂ := truncLe (2 * N) (C * V)
  obtain ⟨hcv, hcvb⟩ := norm_mul_le hc (norm_poly ht (truncLt N U))
  have hD : coeffNorm t D ≤ coeffNorm t A := norm_trunc_le ha _
  have hE : coeffNorm t E ≤ coeffNorm t C * ((2 * L) * t ^ N) :=
    (norm_trunc_le hcv _).trans (hcvb.trans
      (mul_le_mul_of_nonneg_left (hUb N) (norm_nonneg _ ht.le _)))
  simp only [SexticTruncationSpec.testPolynomial, SexticTruncationSpec.inversePolynomial,
    Polynomial.coe_mul, Polynomial.coe_C]
  change coeffNorm t (PowerSeries.C z⁻¹ * D) * coeffNorm t (PowerSeries.C z * E) ≤ _
  rw [norm_C_mul, norm_C_mul, _root_.norm_inv]
  have hz : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr (constantCoeff_ne_zero ψ v)
  calc
    _ = coeffNorm t D * coeffNorm t E := by
      rw [show ‖z‖⁻¹ * coeffNorm t D * (‖z‖ * coeffNorm t E) =
        (‖z‖⁻¹ * ‖z‖) * (coeffNorm t D * coeffNorm t E) by ring, inv_mul_cancel₀ hz, one_mul]
    _ ≤ coeffNorm t A * (coeffNorm t C * ((2 * L) * t ^ N)) :=
      mul_le_mul hD hE (norm_nonneg _ ht.le _) (norm_nonneg _ ht.le _)
    _ = (coeffNorm t A * (coeffNorm t C * (2 * L))) * t ^ N := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg ht.le _)

private theorem coeff_mul_congr {A B C D : PowerSeries ℂ} {k : ℕ}
    (h : ∀ j ≤ k, coeff j A = coeff j C) (g : ∀ j ≤ k, coeff j B = coeff j D) :
    coeff k (A * B) = coeff k (C * D) := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  apply Finset.sum_congr rfl
  intro p hp
  have hsum := Finset.mem_antidiagonal.mp hp
  rw [h _ (by omega), g _ (by omega)]

private theorem radius_ge_one : 1 ≤ sexticRadius :=
  Real.one_le_exp (by norm_num)

private theorem radius_sq_lt : sexticRadius ^ 2 < (3 / 2 : ℝ) := by
  rw [sexticRadius, ← Real.exp_nat_mul]
  refine (Real.exp_le_two_add_div_two_sub (by norm_num) (by norm_num)).trans_lt ?_
  norm_num

private theorem windowNorm (N : ℕ) (hN : 1 ≤ N) (U : PowerSeries ℂ)
    (δ : ℝ) (hδ : 0 ≤ δ) (h : ∀ k, N ≤ k → k ≤ 2 * N → ‖coeff k U‖ ≤ δ) :
    coeffNorm sexticRadius ((truncLe (2 * N) U - truncLt N U : Polynomial ℂ) :
      PowerSeries ℂ) ≤ 3 * ((N : ℝ) * sexticRadius ^ (2 * N) * δ) := by
  let W := truncLe (2 * N) U - truncLt N U
  let r := sexticRadius
  have hr : 0 ≤ r := zero_le_one.trans radius_ge_one
  have hw (k : ℕ) : W.coeff k = (if N ≤ k ∧ k ≤ 2 * N then coeff k U else 0) := by
    simp only [W, Polynomial.coeff_sub, truncLe, truncLt, PowerSeries.coeff_trunc, Nat.lt_succ_iff]
    by_cases h₁ : N ≤ k
    · by_cases h₂ : k ≤ 2 * N <;> simp [h₁, h₂, Nat.not_lt.mpr h₁]
    · have h₂ : k ≤ 2 * N := by omega
      simp [h₁, h₂, Nat.lt_of_not_ge h₁]
  change coeffNorm r (W : PowerSeries ℂ) ≤ _
  unfold coeffNorm
  rw [tsum_eq_sum (s := Finset.range (2 * N + 1))]
  · calc
      _ ≤ ∑ _k ∈ Finset.range (2 * N + 1), δ * r ^ (2 * N) := by
        apply Finset.sum_le_sum
        intro k hk
        rw [Polynomial.coeff_coe, hw]
        split
        · rename_i hh
          exact mul_le_mul (h k hh.1 hh.2) (pow_le_pow_right₀ radius_ge_one hh.2)
            (pow_nonneg hr _) hδ
        · simp [mul_nonneg hδ (pow_nonneg hr _)]
      _ = ((2 * N + 1 : ℕ) : ℝ) * (δ * r ^ (2 * N)) := by simp
      _ ≤ _ := by
        have hcast : (1 : ℝ) ≤ N := by exact_mod_cast hN
        push_cast
        calc
          (2 * (N : ℝ) + 1) * (δ * r ^ (2 * N)) ≤
              (3 * (N : ℝ)) * (δ * r ^ (2 * N)) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = _ := by change _ = 3 * ((N : ℝ) * r ^ (2 * N) * δ); ring
  · intro k hk
    have hh : ¬ k ≤ 2 * N := by simpa using hk
    rw [Polynomial.coeff_coe, hw, ite_eq_right (fun h => hh h.2)]
    simp

private theorem errorCoeff {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q)
    (v : ℝ) (N k : ℕ) (hk : k ≤ 2 * N) :
    coeff k ((1 - testPolynomial ψ v N * inversePolynomial ψ v N : Polynomial ℂ) :
      PowerSeries ℂ) =
    coeff k (characterSeries ψ v * correctionSeries ψ v *
      ((truncLe (2 * N) (mobiusSeries ψ v) - truncLt N (mobiusSeries ψ v) : Polynomial ℂ) :
        PowerSeries ℂ)) := by
  let A := characterSeries ψ v
  let C := correctionSeries ψ v
  let U := mobiusSeries ψ v
  let V : PowerSeries ℂ := truncLt N U
  rw [Polynomial.coe_sub, Polynomial.coe_one, map_sub, normalized_product,
    coeff_mul_congr (C := A) (D := C * V)
      (fun j hj => truncLe_coeff (hj.trans hk) A)
      (fun j hj => truncLe_coeff (hj.trans hk) (C * V))]
  rw [Polynomial.coe_sub, mul_sub, map_sub, ← mul_assoc,
    coeff_mul_congr (C := A * C) (D := U) (fun _ _ => rfl)
      (fun j hj => truncLe_coeff (hj.trans hk) U)]
  rw [SexticIdealInverse.inverse_identity ψ v]

private theorem norm_error_split {r t : ℝ} (hr : 0 < r) (hrt : r ≤ t)
    (d : ℕ) (P Q : Polynomial ℂ) {G : PowerSeries ℂ}
    (hG : HasFiniteCoeffNorm r G)
    (h : ∀ k ≤ d, coeff k ((1 - P * Q : Polynomial ℂ) : PowerSeries ℂ) = coeff k G) :
    coeffNorm r ((1 - P * Q : Polynomial ℂ) : PowerSeries ℂ) ≤
      coeffNorm r G + (r / t) ^ d * coeffNorm t ((P * Q : Polynomial ℂ) : PowerSeries ℂ) := by
  have ht : 0 < t := hr.trans_le hrt
  let F : PowerSeries ℂ := (P * Q : Polynomial ℂ)
  let x := (r / t) ^ d
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hF := norm_poly ht (P * Q)
  have hE := norm_poly hr (1 - P * Q)
  have hpoint (k : ℕ) :
      ‖coeff k ((1 - P * Q : Polynomial ℂ) : PowerSeries ℂ)‖ * r ^ k ≤
        ‖coeff k G‖ * r ^ k + x * (‖coeff k F‖ * t ^ k) := by
    by_cases hk : k ≤ d
    · rw [h k hk]
      exact le_add_of_nonneg_right (by positivity)
    · have hk0 : k ≠ 0 := by omega
      rw [Polynomial.coe_sub, Polynomial.coe_one, map_sub, PowerSeries.coeff_one,
        ite_eq_right hk0, zero_sub, norm_neg]
      change ‖coeff k F‖ * r ^ k ≤ _
      have hp : (r / t) ^ k ≤ x :=
        pow_le_pow_of_le_one (by positivity) ((div_le_one ht).mpr hrt) (by omega)
      refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
      calc
        _ = (r / t) ^ k * (‖coeff k F‖ * t ^ k) := by
          rw [← mul_left_comm, ← mul_pow, div_mul_cancel₀ _ ht.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_right hp (by positivity)
  unfold coeffNorm
  exact (hE.2.tsum_le_tsum hpoint (hG.2.add (hF.2.mul_left x))).trans_eq
    (by rw [hG.2.tsum_add (hF.2.mul_left x), tsum_mul_left])

theorem errorEstimate : SexticTruncationSpec.errorEstimateStatement := by
  intro q _ ψ v hψ hv
  let t : ℝ := 3 / 2
  let r := sexticRadius
  let A := characterSeries ψ v
  let C := correctionSeries ψ v
  let U := mobiusSeries ψ v
  have hr₁ : 1 ≤ r := radius_ge_one
  have hr : 0 < r := zero_lt_one.trans_le hr₁
  have ht : 0 < t := by norm_num [t]
  have hrt : r ≤ t := by
    have hh : r ≤ r ^ 2 := by nlinarith
    exact hh.trans radius_sq_lt.le
  obtain ⟨_, _, hA⟩ := SexticPeriodic.nonexceptionalCoeffNorm
  obtain ⟨ha, _, _⟩ := hA ψ v hψ hv
  obtain ⟨_, _, hC⟩ := correctionNorm (excludedPrimes ψ)
  obtain ⟨hc, _⟩ := hC ψ v hψ hv rfl
  obtain ⟨hac, _⟩ := norm_mul_le (norm_change_radius hr hrt ha).1 (norm_change_radius hr hrt hc).1
  obtain ⟨L, hL, htail⟩ := tailNorm ψ v hψ hv
  let B := coeffNorm r (A * C)
  have hB : 0 ≤ B := norm_nonneg _ hr.le _
  refine ⟨3 * B + L, by linarith, ?_⟩
  intro N hN hsmall
  let P := testPolynomial ψ v N
  let Q := inversePolynomial ψ v N
  let W := truncLe (2 * N) U - truncLt N U
  let δ := Real.exp (-(4 / 10 ^ 6 : ℝ) * N)
  obtain ⟨hG, hGb⟩ := norm_mul_le hac (norm_poly hr W)
  have hw : coeffNorm r (W : PowerSeries ℂ) ≤ 3 * ((N : ℝ) * r ^ (2 * N) * δ) := by
    apply windowNorm N hN U δ (Real.exp_pos _).le
    intro k hk hk'
    simpa only [U, mobiusSeries, PowerSeries.coeff_mk] using hsmall k hk hk'
  have hlow : coeffNorm r (A * C * (W : PowerSeries ℂ)) ≤
      (3 * B) * ((N : ℝ) * r ^ (2 * N) * δ) := by
    calc
      _ ≤ B * coeffNorm r (W : PowerSeries ℂ) := hGb
      _ ≤ B * (3 * ((N : ℝ) * r ^ (2 * N) * δ)) := mul_le_mul_of_nonneg_left hw hB
      _ = _ := by ring
  have hpq : coeffNorm t ((P * Q : Polynomial ℂ) : PowerSeries ℂ) ≤ L * t ^ N := by
    rw [Polynomial.coe_mul]
    exact (norm_mul_le (norm_poly ht P) (norm_poly ht Q)).2.trans (htail N hN)
  have hhigh : (r / t) ^ (2 * N) * coeffNorm t ((P * Q : Polynomial ℂ) : PowerSeries ℂ) ≤
      L * (r ^ 2 / t) ^ N := by
    calc
      _ ≤ (r / t) ^ (2 * N) * (L * t ^ N) := mul_le_mul_of_nonneg_left hpq (by positivity)
      _ = L * (r ^ 2 / t) ^ N := by
        rw [pow_mul, ← mul_left_comm, ← mul_pow, div_pow]
        congr 2
        field_simp
  calc
    _ ≤ _ := norm_error_split hr hrt (2 * N) P Q hG (errorCoeff ψ v N)
    _ ≤ (3 * B) * ((N : ℝ) * r ^ (2 * N) * δ) + L * (r ^ 2 / t) ^ N :=
      add_le_add hlow hhigh
    _ ≤ _ := by
      unfold SexticTruncationSpec.errorBound
      change _ ≤ (3 * B + L) * ((N : ℝ) * r ^ (2 * N) * δ + (r ^ 2 / t) ^ N)
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

theorem errorBoundTendsto : SexticTruncationSpec.errorBoundTendstoStatement := by
  let a : ℝ := -(2 / 10 ^ 6)
  have ha : Real.exp a < 1 := Real.exp_lt_one_iff.mpr (by norm_num [a])
  have h₁ := tendsto_self_mul_const_pow_of_lt_one (Real.exp_pos a).le ha
  have h₂ : Tendsto (fun N : ℕ => (sexticRadius ^ 2 / (3 / 2)) ^ N) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      ((div_lt_one (by norm_num)).mpr radius_sq_lt)
  have hform (N : ℕ) : SexticTruncationSpec.errorBound N =
      (N : ℝ) * Real.exp a ^ N + (sexticRadius ^ 2 / (3 / 2)) ^ N := by
    have he : sexticRadius ^ (2 * N) * Real.exp (-(4 / 10 ^ 6 : ℝ) * N) =
        Real.exp a ^ N := by
      rw [sexticRadius, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      push_cast
      dsimp [a]
      ring
    unfold SexticTruncationSpec.errorBound
    rw [mul_assoc, he]
  change Tendsto SexticTruncationSpec.errorBound atTop (𝓝 0)
  simpa only [← hform, zero_add] using h₁.add h₂

end
end OrdinaryV89.SexticTruncation
