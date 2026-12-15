import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.PositionalMixing
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.LocalizedPrimes
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.PrimeCounts
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.PositionalMixing
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.LocalizedPrimes
open MeasureTheory Set
open scoped BigOperators

namespace OrdinaryV89.PositionalMixing

noncomputable section

open Classical
open LocalUniformity.PositionalMixingSpec (closeQuadruples)

-- These companion lemmas are independent of its prime-kernel estimate.
open private exists_cutoff primePolynomial primePolynomial_eq decay primeError positions
  quadruple_fourier_bound unit_interval_card kernel_integral packing_bound halfOpen_lower
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.PositionalMixing
open private phase from MathGenome.Internal.LocalUniformity.LocalUniformity2026.PositionalSquare

local notation "primeLabels" => LocalUniformity.PositionalMixingSpec.primeBand

private theorem log_height_le {N t : ℝ} (hN : 2 ≤ N) (ht : |t| ≤ N) :
    Real.log (2 * (3 + |t|)) ≤ 4 * Real.log N := by
  rw [← show Real.log (N ^ (4 : ℕ)) = 4 * Real.log N by simp [Real.log_pow]]
  apply Real.log_le_log (by positivity)
  have h := mul_nonneg (show 0 ≤ N - 2 by linarith)
    (show 0 ≤ N ^ 3 + 2 * N ^ 2 + 4 * N + 6 by positivity)
  nlinarith only [h, ht]

private theorem principal_kernel_bound
    (localized : LocalizedPrimesSpec.localizedPrimeBoundStatement)
    (φ : ℝ → ℝ) (hφ : KernelCutoff fun x => (φ x : ℂ)) :
    ∃ D : ℝ, 0 < D ∧ ∀ N T t : ℝ, 2 ≤ N → 2 ≤ T → |t| ≤ N →
      ‖primePolynomial φ T t‖ ^ 2 ≤
        D * T ^ 2 * ((1 + |t|)⁻¹ ^ (4 : ℕ) + primeError rho0 N T ^ 2) := by
  obtain ⟨C, hC, estimate⟩ := localized _ hφ 2 (by norm_num)
  refine ⟨32 * C ^ 2, by positivity, fun N T t hN hT ht => ?_⟩
  let χ : DirichletCharacter ℂ 1 := 1
  have hex : (⟨1, χ⟩ : Σ n : ℕ, DirichletCharacter ℂ n) ∈
      sexticExceptionalCharacters := by simp [sexticExceptionalCharacters, χ]
  have hTpos : 0 < T := by linarith
  have h := estimate T hT χ χ DirichletCharacter.isPrimitive_one_level_one
    (dvd_refl 1) (DirichletCharacter.changeLevel_self χ) t
  rw [ite_eq_left hex] at h
  change ‖LocalUniformity.PrimeKernelSpec.primeSum (fun x => (φ x : ℂ))
    (1 : DirichletCharacter ℂ 1) T t‖ / T ≤ _ at h
  rw [← primePolynomial_eq φ hTpos t hφ.2.2] at h
  simp only [Nat.cast_one, mul_one, Real.rpow_two] at h
  let r : ℝ := 1 / (1 + |t|) ^ 2
  let κ := primeError rho0 N T
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hp : T ^ (-(8 * rho0)) ≤ T ^ (-rho0) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num [rho0])
  have herror : T ^ (-(8 * rho0)) * Real.log (2 * (3 + |t|)) ≤ 4 * κ := by
    have hprod := mul_le_mul hp (log_height_le hN ht)
      (Real.log_nonneg (by linarith [abs_nonneg t])) (by positivity)
    calc
      _ ≤ T ^ (-rho0) * (4 * Real.log N) := hprod
      _ ≤ 4 * κ := by
        dsimp [κ, primeError]
        linarith only [show 0 ≤ 4 * (T ^ (-(1 / 2 : ℝ)) * Real.log (2 * T) ^ 2) by positivity]
  have hmajor : ‖primePolynomial φ T t‖ ≤ (4 * C * T) * (r + κ) := by
    apply ((div_le_iff₀ hTpos).mp h).trans
    have hsum : r + T ^ (-(8 * rho0)) * Real.log (2 * (3 + |t|)) ≤
        4 * (r + κ) := by linarith only [hr, herror]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum hC.le)
      hTpos.le).trans_eq (by ring)
  calc
    _ ≤ ((4 * C * T) * (r + κ)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hmajor 2
    _ ≤ (4 * C * T) ^ 2 * (2 * (r ^ 2 + κ ^ 2)) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg (r - κ)]) (sq_nonneg _)
    _ = _ := by
      change _ = 32 * C ^ 2 * T ^ 2 * ((1 + |t|)⁻¹ ^ (4 : ℕ) + κ ^ 2)
      have hr2 : r ^ 2 = (1 + |t|)⁻¹ ^ (4 : ℕ) := by
        rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, inv_pow, ← one_div]
      rw [hr2]
      ring

private theorem decay_majorizes (t : ℝ) : (1 + |t|)⁻¹ ^ (4 : ℕ) ≤ decay t := by
  unfold decay
  rw [inv_pow]
  apply inv_anti₀ (by positivity)
  have h : 1 + t ^ 2 ≤ (1 + |t|) ^ 2 := by
    nlinarith only [abs_nonneg t, sq_abs t]
  have h₁ : 1 ≤ (1 + |t|) ^ 2 := by nlinarith only [abs_nonneg t, sq_nonneg |t|]
  exact h.trans (by
    have hprod := mul_nonneg (sub_nonneg.mpr h₁) (sq_nonneg (1 + |t|))
    nlinarith only [hprod])

private theorem bounded_positions {ι : Type*} (A B : Finset ι) (x : ι → ℝ)
    {N T C₀ : ℝ} (hN : 0 < N) (hN' : N ≤ 2) :
    ((closeQuadruples A B x T C₀).card : ℝ) ≤
      2 * ((primeLabels T).card : ℝ) ^ 2 * ((A.card : ℝ) * B.card / N) := by
  have hcard : (closeQuadruples A B x T C₀).card ≤
      A.card * B.card * ((primeLabels T).card * (primeLabels T).card) := by
    unfold closeQuadruples
    exact (Finset.card_filter_le _ _).trans_eq (by simp)
  have hmul : (A.card : ℝ) * B.card ≤ 2 * ((A.card : ℝ) * B.card / N) := by
    rw [← mul_div_assoc, le_div_iff₀ hN, mul_comm (2 : ℝ)]
    exact mul_le_mul_of_nonneg_left hN' (by positivity)
  calc
    _ ≤ (A.card : ℝ) * B.card * ((primeLabels T).card : ℝ) ^ 2 := by
      rw [pow_two]
      exact_mod_cast hcard
    _ ≤ _ := (mul_le_mul_of_nonneg_right hmul (sq_nonneg _)).trans_eq (by ring)

private theorem bounded_primes {ι : Type*} (A B : Finset ι) (x : ι → ℝ)
    {N T T₀ C₀ : ℝ} (hN : 1 ≤ N) (hT : 1 ≤ T) (hupper : T ≤ T₀) (hC₀ : 0 ≤ C₀)
    (hA : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → 1 ≤ |x i - x j|)
    (hB : ∀ i ∈ B, ∀ j ∈ B, i ≠ j → 1 ≤ |x i - x j|) :
    ((closeQuadruples A B x T C₀).card : ℝ) ≤
      (⌈2 * C₀⌉₊ + 1 : ℕ) / (T₀ ^ (-(1 / 2 : ℝ)) * Real.log 2 ^ 2) ^ 2 *
        ((primeLabels T).card : ℝ) ^ 2 *
        (primeError rho0 N T ^ 2 * Real.sqrt ((A.card : ℝ) * B.card)) := by
  let k : ℝ := T₀ ^ (-(1 / 2 : ℝ)) * Real.log 2 ^ 2
  let J : ℝ := (⌈2 * C₀⌉₊ + 1 : ℕ)
  let v : ℝ := (primeLabels T).card
  let d : ℝ := Real.sqrt ((A.card : ℝ) * B.card)
  have hTpos : 0 < T := by linarith
  have hT₀pos : 0 < T₀ := hTpos.trans_le hupper
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hk : 0 < k := by dsimp [k]; positivity
  have hkκ : k ≤ primeError rho0 N T := by
    apply le_trans _ (le_add_of_nonneg_left (mul_nonneg (Real.log_nonneg hN) (by positivity)))
    exact mul_le_mul
      (Real.rpow_le_rpow_of_nonpos hTpos hupper (by norm_num))
      (pow_le_pow_left₀ hlog.le (Real.log_le_log (by norm_num) (by linarith)) 2)
      (sq_nonneg _) (by positivity)
  have hfactor : 1 ≤ primeError rho0 N T ^ 2 / k ^ 2 := by
    rw [le_div_iff₀ (by positivity), one_mul]
    exact pow_le_pow_left₀ hk.le hkκ 2
  change _ ≤ J / k ^ 2 * v ^ 2 * (primeError rho0 N T ^ 2 * d)
  calc
    _ ≤ J * v ^ 2 * d := packing_bound A B x T C₀ hTpos hC₀ hA hB
    _ ≤ (J * v ^ 2 * d) * (primeError rho0 N T ^ 2 / k ^ 2) := by
      exact le_mul_of_one_le_right (by dsimp [J, v, d]; positivity) hfactor
    _ = _ := by ring

universe u

/-- The positional estimate using the ordinary localized kernel at modulus one. -/
theorem positional_mixing_conditional
    (localized : LocalizedPrimesSpec.localizedPrimeBoundStatement) :
    PositionalMixingSpec.mixingStatement.{u} := by
  intro a b C₀ ha hab hC₀
  obtain ⟨φ, hφdiff, hφcomp, hφsupp, hφnonneg, hφone⟩ := exists_cutoff
  obtain ⟨D, hD, hkernel⟩ :=
    principal_kernel_bound localized φ ⟨hφdiff, hφcomp, hφsupp⟩
  obtain ⟨c, T₀, hc, hT₀, hband⟩ := halfOpen_lower PrimeCounts.dyadicPrimes
  obtain ⟨W, hW, hWmajor, hWfreq⟩ := LocalUniformity.PositionalSquare.bandlimitedMajorant (-(C₀ / a)) (C₀ / a)
  obtain ⟨M, hM, hMS⟩ := LocalUniformity.PositionalSquare.positionalMeanSquare.{u} a b ha hab
  let mass := ∫ y : ℝ, W y
  have hmass : 0 ≤ mass := integral_nonneg hW
  let k := T₀ ^ (-(1 / 2 : ℝ)) * Real.log 2 ^ 2
  let J : ℝ := (⌈2 * C₀⌉₊ + 1 : ℕ)
  let K := mass / (2 * Real.pi) * D * (Real.pi + 2 * M)
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let C := 2 + J / k ^ 2 + K / c ^ 2
  have hCsmallN : 2 ≤ C := by
    dsimp [C]
    linarith only [div_nonneg hJ (sq_nonneg k), div_nonneg hK (sq_nonneg c)]
  have hCsmallT : J / k ^ 2 ≤ C := by
    dsimp [C]
    linarith only [div_nonneg hK (sq_nonneg c)]
  have hClarge : K / c ^ 2 ≤ C := by
    dsimp [C]
    linarith only [div_nonneg hJ (sq_nonneg k)]
  refine ⟨C, by linarith only [hCsmallN], ?_⟩
  intro ι L A B x N T hN hT hAL hBL hx hsep
  let d : ℝ := (A.card : ℝ) * B.card
  let v : ℝ := (primeLabels T).card
  let κ := primeError rho0 N T
  let E : ℝ := (closeQuadruples A B x T C₀).card
  let R := d / N + κ ^ 2 * Real.sqrt d
  change E ≤ C * v ^ 2 * R
  have hNpos : 0 < N := by linarith
  have hR : 0 ≤ R := by dsimp [R, d]; positivity
  have hRfirst : d / N ≤ R := le_add_of_nonneg_right (by positivity)
  have hRsecond : κ ^ 2 * Real.sqrt d ≤ R :=
    le_add_of_nonneg_left (by dsimp [d]; positivity)
  have enlarge {C' : ℝ} (h : C' ≤ C) : C' * v ^ 2 * R ≤ C * v ^ 2 * R :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (sq_nonneg v)) hR
  by_cases hNlarge : 2 ≤ N
  · have separated (s : Finset ι) (hs : s ⊆ L) :
        ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1 ≤ |x i - x j| :=
      fun i hi j hj => hsep i (hs hi) j (hs hj)
    by_cases hTlarge : T₀ ≤ T
    · have hT₂ := hT₀.trans hTlarge
      have hTpos : 0 < T := by linarith
      have hlog : 0 < Real.log T := Real.log_pos (by linarith)
      have hMpos (s : Finset ι) (hs : s ⊆ L) :
          (∫ t in Icc (-N) N, ‖positions s x t‖ ^ 2) ≤ (2 * M * N) * (s.card : ℝ) := by
        have h := hMS s x (fun _ => 1) N 1 0 N hNpos hN
          (fun i hi => hx i (hs hi)) (unit_interval_card s x (separated s hs))
        simpa [positions, phase, Complex.ofReal_mul, Finset.sum_const, nsmul_eq_mul,
          ← two_mul, mul_left_comm M 2, mul_assoc] using h
      have hI := kernel_integral A B x φ N T D κ (2 * M * N) hD.le (by positivity)
        (fun t ht => (hkernel N T t hNlarge hT₂ (abs_le.mpr ht)).trans
          (mul_le_mul_of_nonneg_left (add_le_add_left (decay_majorizes t) _) (by positivity)))
        (hMpos A hAL) (hMpos B hBL)
      have hF := quadruple_fourier_bound A B x φ hφnonneg hφone a C₀ N T ha hNpos hT₂
        (fun i hi => (hx i (hAL hi)).1) (fun i hi => (hx i (hBL hi)).1) W hW hWmajor hWfreq
      have hpoly : Real.pi * (d / N) + (2 * M) * (κ ^ 2 * Real.sqrt d) ≤
          (Real.pi + 2 * M) * R := by
        rw [add_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left hRfirst Real.pi_pos.le)
          (mul_le_mul_of_nonneg_left hRsecond (by positivity))
      have hscaled : E * Real.log T ^ 2 ≤ K * T ^ 2 * R := by
        refine hF.trans ((mul_le_mul_of_nonneg_left hI
          (show 0 ≤ mass / (2 * Real.pi * N) by positivity)).trans ?_)
        calc
          _ = (mass / (2 * Real.pi) * D * T ^ 2) *
              (Real.pi * (d / N) + (2 * M) * (κ ^ 2 * Real.sqrt d)) := by
            change mass / (2 * Real.pi * N) *
              (D * T ^ 2 * (Real.pi * d + κ ^ 2 * (2 * M * N * Real.sqrt d))) = _
            field_simp
          _ ≤ _ := (mul_le_mul_of_nonneg_left hpoly (by positivity)).trans_eq
            (by dsimp [K]; ring)
      have hTv : T ≤ v * Real.log T / c := by
        have h := hband T hTlarge
        change c * (T / Real.log T) ≤ v at h
        rwa [← mul_div_assoc, div_le_iff₀ hlog, mul_comm c T, ← le_div_iff₀ hc] at h
      have hnorm : E ≤ (K / c ^ 2) * v ^ 2 * R := by
        apply (mul_le_mul_iff_left₀ (show 0 < Real.log T ^ 2 by positivity)).mp
        calc
          _ = E * Real.log T ^ 2 := by ring
          _ ≤ K * T ^ 2 * R := hscaled
          _ ≤ K * (v * Real.log T / c) ^ 2 * R :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hTpos.le hTv 2) hK) hR
          _ = _ := by ring
      exact hnorm.trans (enlarge hClarge)
    · have hpack := bounded_primes A B x hN hT (le_of_not_ge hTlarge) hC₀
        (separated A hAL) (separated B hBL)
      change E ≤ J / k ^ 2 * v ^ 2 * (κ ^ 2 * Real.sqrt d) at hpack
      exact hpack.trans ((mul_le_mul_of_nonneg_left hRsecond (by positivity)).trans
        (enlarge hCsmallT))
  · have hbound := bounded_positions (T := T) (C₀ := C₀) A B x hNpos (le_of_not_ge hNlarge)
    change E ≤ 2 * v ^ 2 * (d / N) at hbound
    exact hbound.trans ((mul_le_mul_of_nonneg_left hRfirst (by positivity)).trans
      (enlarge hCsmallN))

end
end OrdinaryV89.PositionalMixing

universe v8_closure_24fc59878a330d95_u0
theorem _root_.«OrdinaryV89».«PositionalMixing».«positional_mixing» : _root_.«OrdinaryV89».«PositionalMixingSpec».«mixingStatement».{v8_closure_24fc59878a330d95_u0} :=
  @_root_.«OrdinaryV89».«PositionalMixing».«positional_mixing_conditional».{v8_closure_24fc59878a330d95_u0} (@_root_.«OrdinaryV89».«LocalizedPrimes».«localized_prime_bound»)
