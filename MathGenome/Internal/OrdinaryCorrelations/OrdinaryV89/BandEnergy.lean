import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.BandEnergy
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.GramBound
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.TransferData
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.KernelDefs
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Ordinary

import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.GramBound
open LocalUniformity
open scoped BigOperators

namespace OrdinaryV89.BandEnergy

open TransferDataSpec hiding TerminalParameters
open BandEnergySpec

noncomputable section

private theorem band_prime {t : TerminalParameters} {X : ℝ} {i : Fin 2} {p : ℕ}
    (hp : p ∈ band t X i) : p.Prime := by
  fin_cases i
  · exact ((TransferData.mem_firstBand t X p).mp hp).1
  · exact ((TransferData.mem_secondBand t X p).mp hp).1

private theorem block_mem_primes {t : TerminalParameters} {X U : ℝ} {i : Fin 2}
    {p : ℕ} (hU : 2 ≤ U) (hp : p ∈ blockBand t X i U) :
    p ∈ primesUpTo (2 * U) ∧ p ∈ primesUpTo (3 * U) := by
  obtain ⟨hp, _, hright⟩ := Finset.mem_filter.mp hp
  exact ⟨(mem_primesUpTo _ _).2 ⟨band_prime hp, hright⟩,
    (mem_primesUpTo _ _).2 ⟨band_prime hp, by linarith⟩⟩

private theorem block_weight {t : TerminalParameters} {X U : ℝ} {i : Fin 2}
    {p : ℕ} (hU : 2 ≤ U) (hp : p ∈ blockBand t X i U) :
    Real.log U ≤ gramCutoff ((p : ℝ) / U) * Real.log p := by
  obtain ⟨_, hleft, hright⟩ := Finset.mem_filter.mp hp
  have hUpos : 0 < U := by linarith
  have hlog := Real.log_le_log hUpos hleft.le
  have hcut := OrdinaryV89.gramCutoff_valid.2.2.2.2 ((p : ℝ) / U)
    ⟨(le_div_iff₀ hUpos).2 (by simpa using hleft.le),
      (div_le_iff₀ hUpos).2 hright⟩
  exact hlog.trans (le_mul_of_one_le_left
    ((Real.log_nonneg (by linarith : 1 ≤ U)).trans hlog) hcut)

private theorem primes_card (z : ℝ) :
    (primesUpTo z).card = Nat.primeCounting ⌊z⌋₊ := by
  rw [← Nat.primesLE_card_eq_primeCounting]
  congr 1
  ext p
  rw [mem_primesUpTo, Nat.mem_primesLE]
  exact ⟨fun ⟨hp, hz⟩ => ⟨Nat.le_floor hz, hp⟩,
    fun ⟨hz, hp⟩ => ⟨hp, (Nat.le_floor_iff' hp.ne_zero).1 hz⟩⟩

theorem block_coefficient_norm_conditional : blockCoefficientNormStatement := by
  classical
  obtain ⟨C, hC, hπ⟩ := LocalUniformity.Ordinary.piBound
  refine ⟨2 * C, by positivity, fun t X i U a hU ha => ?_⟩
  have hUpos : 0 < U := by linarith
  have hlog : 0 < Real.log U := Real.log_pos (by linarith)
  have hsub : blockBand t X i U ⊆ primesUpTo (3 * U) :=
    fun _ hp => (block_mem_primes hU hp).2
  rw [← Finset.sum_subset hsub (fun p _ hp => by simp [blockCoefficients, hp])]
  have hcard : ((blockBand t X i U).card : ℝ) ≤ 2 * C * (U / Real.log U) := by
    calc
      _ ≤ ((primesUpTo (2 * U)).card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card (fun _ hp => (block_mem_primes hU hp).1))
      _ ≤ C * (2 * U / Real.log (2 * U)) := by rw [primes_card]; exact hπ _ (by linarith)
      _ ≤ C * (2 * U / Real.log U) := by
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) hlog
          (Real.log_le_log hUpos (show U ≤ 2 * U by linarith))) hC.le
      _ = _ := by ring
  calc
    _ ≤ ∑ p ∈ blockBand t X i U, 1 / (U ^ 2 * Real.log U) := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hpBand, hpLeft, _⟩ := Finset.mem_filter.mp hp
      have hw := block_weight hU hp
      have hw0 : 0 ≤ gramCutoff ((p : ℝ) / U) * Real.log p := hlog.le.trans hw
      simp only [blockCoefficients, ite_eq_left hp, norm_div, norm_mul, Complex.norm_natCast,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        div_pow, mul_pow, Real.sq_sqrt hw0]
      have hd : U ^ 2 * Real.log U ≤ (p : ℝ) ^ 2 *
          (gramCutoff ((p : ℝ) / U) * Real.log p) := by gcongr
      exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
        (ha p (band_prime hpBand)) 2) ((by positivity : 0 ≤ U ^ 2 * Real.log U).trans hd)).trans
        (by rw [one_pow]; exact one_div_le_one_div_of_le (by positivity) hd)
    _ = ((blockBand t X i U).card : ℝ) / (U ^ 2 * Real.log U) := by simp [div_eq_mul_inv]
    _ ≤ (2 * C * (U / Real.log U)) / (U ^ 2 * Real.log U) :=
      div_le_div_of_nonneg_right hcard (by positivity)
    _ = _ := by field_simp

private theorem prime_polynomial_eq_inner (t : TerminalParameters) (X : ℝ) (i : Fin 2)
    (U : ℝ) (hU : 2 ≤ U) (a : ArithmeticSequence) {Q : ℕ} [NeZero Q]
    (χ : DirichletCharacter ℂ Q) (v : ℝ) :
    star (primeInner U (blockCoefficients t X i U a) (primeVector gramCutoff U χ (-v))) =
      primePolynomial t X i U a χ v := by
  classical
  rw [OrdinaryV89.primeInner_conj, star_star]
  change _ = ∑ p ∈ blockBand t X i U, a p * characterTwist χ (-v) p / (p : ℂ)
  have hsub : blockBand t X i U ⊆ primesUpTo (3 * U) :=
    fun _ hp => (block_mem_primes hU hp).2
  rw [← Finset.sum_subset hsub (fun p _ hp => by simp [blockCoefficients, hp])]
  apply Finset.sum_congr rfl
  intro p hp
  let m : ℝ := Real.sqrt (gramCutoff ((p : ℝ) / U) * Real.log p)
  have hm : (m : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos_of_pos ((Real.log_pos (by linarith : 1 < U)).trans_le
      (block_weight hU hp))).ne'
  have hp0 : p ≠ 0 := ((mem_primesUpTo _ _).mp (block_mem_primes hU hp).1).1.ne_zero
  have htw : star (GramSpec.twist p (-(-v))) = archimedeanTwist (-v) p := by
    rw [neg_neg, GramSpec.twist, Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hp0),
      ← Complex.natCast_log, archimedeanTwist]
    change (starRingEnd ℂ) (Complex.exp _) = _
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
    ring
  have hreal : star (m : ℂ) = (m : ℂ) := Complex.conj_ofReal _
  simp only [blockCoefficients, ite_eq_left hp, GramSpec.primeVector, star_mul, star_star, htw,
    LocalUniformity.characterTwist, LocalUniformity.characterSequence]
  change a p / ((p : ℂ) * (m : ℂ)) * (archimedeanTwist (-v) p * (χ p * star (m : ℂ))) = _
  rw [hreal]
  field_simp

private theorem rho_pos : 0 < rho0 := by norm_num [rho0]

private theorem band_exponents {t : TerminalParameters} (ht : IsAdmissible t) :
    1 ≤ t.b₁ ∧ t.b₁ ≤ t.B ∧ 1 ≤ rho0 * t.b₁ := by
  obtain ⟨hg, hC, _, hb, _, h₁, h₂, h₃, _⟩ := ht
  have hnum : 1000 ≤ 100 * (G₀ t.C + t.C + 10) := by
    change 1000 ≤ 100 * (100 * (t.C + 10) + t.C + 10)
    linarith
  have hd : 0 ≤ 100 * (G₀ t.C + t.C + 10) / rho0 :=
    div_nonneg (by linarith) rho_pos.le
  have hm := (div_le_iff₀ rho_pos).1 (show
    100 * (G₀ t.C + t.C + 10) / rho0 ≤ t.b₁ by linarith)
  exact ⟨by linarith, (h₁.trans (h₂.trans h₃)).le, by linarith⟩

private theorem block_geometry {t : TerminalParameters} (ht : IsAdmissible t)
    {X : ℝ} (hL : 0 < L X) (hll : 2 ≤ Real.log (L X))
    (i : Fin 2) (k : ℕ) (hk : k ∈ dyadicBlocks t X i) :
    primeMin t X / 2 ≤ (2 : ℝ) ^ k ∧
      (t.b₁ / 2) * Real.log (L X) ≤ Real.log ((2 : ℝ) ^ k) ∧
      Real.log ((2 : ℝ) ^ k) ≤ t.B * Real.log (L X) := by
  obtain ⟨hb, _, _⟩ := band_exponents ht
  have hL₁ : 1 ≤ L X := by
    by_contra! h
    linarith [Real.log_neg hL h]
  have hn := (TransferData.mem_dyadicBlocks t X i k).mp hk
  have hlow := TransferData.block_lower_bound t X i _ ht hL₁ hn
  have hl₂ : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ))]
  have hlower := Real.log_le_log (by unfold TransferDataSpec.primeMin TerminalDataSpec.primeMin; positivity) hlow
  change Real.log (L X ^ t.b₁ / 2) ≤ _ at hlower
  rw [Real.log_div (by positivity : L X ^ t.b₁ ≠ 0) (by norm_num), Real.log_rpow hL] at hlower
  obtain ⟨p, hp⟩ := hn
  obtain ⟨hpBand, hpLeft, _⟩ := Finset.mem_filter.mp hp
  have hpUpper : (p : ℝ) ≤ L X ^ t.B := by
    fin_cases i
    · obtain ⟨_, _, _, _, _, _, h₁, h₂, _⟩ := ht
      exact ((TransferData.mem_firstBand t X p).mp hpBand).2.2.trans
        (Real.rpow_le_rpow_of_exponent_le hL₁ (h₁.trans h₂).le)
    · exact ((TransferData.mem_secondBand t X p).mp hpBand).2.2
  refine ⟨hlow, ?_, ?_⟩
  · nlinarith [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hll)]
  · rw [← Real.log_rpow hL]
    exact Real.log_le_log (by positivity) (hpLeft.le.trans hpUpper)

private theorem block_logs {t : TerminalParameters} (ht : IsAdmissible t)
    {X : ℝ} (hL : 0 < L X) (hll : 2 ≤ Real.log (L X)) (i : Fin 2) :
    (∑ k ∈ dyadicBlocks t X i, (Real.log ((2 : ℝ) ^ k))⁻¹) ≤
      (t.B / Real.log 2 + 1) / (t.b₁ / 2) := by
  obtain ⟨hb, hB, _⟩ := band_exponents ht
  have hl₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl : 0 < Real.log (L X) := by linarith
  have hbl : 0 < t.b₁ / 2 := by linarith
  let N := t.B * Real.log (L X) / Real.log 2
  -- Bound the number of blocks by their largest possible index.
  have hsub : dyadicBlocks t X i ⊆ Finset.range (⌊N⌋₊ + 1) := by
    intro k hk
    have h := (block_geometry ht hL hll i k hk).2.2
    rw [Real.log_pow] at h
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor ((le_div_iff₀ hl₂).2 h)))
  have hN : 0 ≤ N := div_nonneg (mul_nonneg (by linarith) hl.le) hl₂.le
  have hc : ((dyadicBlocks t X i).card : ℝ) ≤ (t.B / Real.log 2 + 1) * Real.log (L X) := by
    have hcard := Nat.cast_le (α := ℝ) |>.2 (Finset.card_le_card hsub)
    rw [Finset.card_range, Nat.cast_add, Nat.cast_one] at hcard
    calc
      _ ≤ N + 1 := hcard.trans (add_le_add_left (Nat.floor_le hN) _)
      _ ≤ N + Real.log (L X) := by linarith
      _ = _ := by dsimp [N]; ring
  calc
    _ ≤ ∑ k ∈ dyadicBlocks t X i, ((t.b₁ / 2) * Real.log (L X))⁻¹ := by
      exact Finset.sum_le_sum (fun k hk => inv_anti₀ (by positivity)
        (block_geometry ht hL hll i k hk).2.1)
    _ = ((dyadicBlocks t X i).card : ℝ) / ((t.b₁ / 2) * Real.log (L X)) := by
      simp [div_eq_mul_inv]
    _ ≤ ((t.B / Real.log 2 + 1) * Real.log (L X)) /
          ((t.b₁ / 2) * Real.log (L X)) := div_le_div_of_nonneg_right hc (by positivity)
    _ = _ := by field_simp

private theorem height_log {t : TerminalParameters} (ht : IsAdmissible t)
    {E X Y : ℝ} (hE : 0 ≤ E) (hX : 1 ≤ X) (hL : 1 ≤ L X)
    (hYlow : L X ^ (-E) ≤ Y / X) (hYhigh : Y / X ≤ L X ^ E)
    {Q : ℕ} [NeZero Q] (hQ : (Q : ℝ) ≤ L X ^ t.C) :
    0 < Y ∧ kernelLog Q (Y ^ (t.C₁ + 3)) ≤
      (Real.log 10 + t.C + (t.C₁ + 3) * (1 + E)) * L X := by
  obtain ⟨_, hC, hC₁, _⟩ := ht
  have hXp : 0 < X := by linarith
  have hLp : 0 < L X := by linarith
  have hYpos := (div_pos_iff_of_pos_right hXp).mp
    ((Real.rpow_pos_of_pos hLp (-E)).trans_le hYlow)
  let Z := X * L X ^ E
  have hYZ : Y ≤ Z := by simpa [Z, mul_comm] using (div_le_iff₀ hXp).1 hYhigh
  have hZ : 1 ≤ Z := one_le_mul_of_one_le_of_one_le hX (Real.one_le_rpow hL hE)
  have hv : Y ^ (t.C₁ + 3) ≤ Z ^ (t.C₁ + 3) :=
    Real.rpow_le_rpow hYpos.le hYZ (by linarith)
  have hv₁ : 1 ≤ Z ^ (t.C₁ + 3) := Real.one_le_rpow hZ (by linarith)
  have hq : 0 < (Q : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne Q))
  have hlog : Real.log (L X) ≤ L X := by linarith [Real.log_le_sub_one_of_pos hLp]
  have harg : 2 * (Q : ℝ) * (3 + 2 * Y ^ (t.C₁ + 3)) ≤
      10 * L X ^ t.C * Z ^ (t.C₁ + 3) := by
    calc
      _ ≤ 2 * L X ^ t.C * (5 * Z ^ (t.C₁ + 3)) := by
        gcongr
        linarith
      _ = _ := by ring
  refine ⟨hYpos, ?_⟩
  unfold kernelLog
  apply (Real.log_le_log (by positivity) harg).trans
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
    Real.log_rpow hLp, Real.log_rpow (by linarith : 0 < Z)]
  have hZlog : Real.log Z = L X + E * Real.log (L X) := by
    dsimp [Z]
    rw [Real.log_mul hXp.ne' (by positivity), Real.log_rpow hLp]
    rfl
  rw [hZlog]
  nlinarith [mul_nonneg (show 0 ≤ Real.log (10 : ℝ) by positivity) (sub_nonneg.mpr hL),
    mul_nonneg (show 0 ≤ t.C by linarith) (sub_nonneg.mpr hlog),
    mul_nonneg (show 0 ≤ (t.C₁ + 3) * E by positivity) (sub_nonneg.mpr hlog)]

private theorem block_energy {G D : ℝ} (hG : 0 < G) (hD : 0 < D)
    (gram : ∀ (q : ℕ) [NeZero q] (P V : ℝ) (J : ℕ)
      (χ : Fin J → DirichletCharacter ℂ q) (v : Fin J → ℝ) (a : ArithmeticSequence),
      2 ≤ P → TwistList V χ v →
      (∑ j, ‖primeInner P a (primeVector gramCutoff P (χ j) (v j))‖ ^ 2) ≤
        G * (P + (J : ℝ) * kernelError P q V) *
          (∑ p ∈ primesUpTo (3 * P), ‖a p‖ ^ 2))
    (coeff : ∀ (t : TerminalParameters) (X : ℝ) (i : Fin 2) (U : ℝ)
      (a : ArithmeticSequence), 2 ≤ U → TerminalDataSpec.PrimeCoefficientsBounded a →
      (∑ p ∈ primesUpTo (3 * U), ‖blockCoefficients t X i U a p‖ ^ 2) ≤
        D / (U * Real.log U ^ 2))
    {Q J : ℕ} [NeZero Q] {V U : ℝ}
    (χ : Fin J → DirichletCharacter ℂ Q) (v : Fin J → ℝ)
    (hlist : TwistList V χ (fun j => -v j)) (hU : 2 ≤ U)
    (t : TerminalParameters) (X : ℝ) (i : Fin 2) (a : ArithmeticSequence)
    (ha : TerminalDataSpec.PrimeCoefficientsBounded a) :
    Real.log U * (∑ j, ‖primePolynomial t X i U a (χ j) (v j)‖ ^ 2) ≤
      (G * D) * (1 + (J : ℝ) * (U ^ (-8 * rho0) * kernelLog Q V)) / Real.log U := by
  have hUp : 0 < U := by linarith
  have hl : 0 < Real.log U := Real.log_pos (by linarith)
  have hk : 0 ≤ kernelError U Q V := by
    unfold kernelError kernelLog
    apply mul_nonneg (Real.rpow_nonneg hUp.le _) (Real.log_nonneg ?_)
    have hq : 1 ≤ (Q : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (NeZero.ne Q))
    have h := hlist.1
    nlinarith
  have h := gram Q U V J χ (fun j => -v j) (blockCoefficients t X i U a) hU hlist
  simp only [← prime_polynomial_eq_inner t X i U hU a, norm_star] 
  calc
    _ ≤ Real.log U * (G * (U + (J : ℝ) * kernelError U Q V) *
        (∑ p ∈ primesUpTo (3 * U), ‖blockCoefficients t X i U a p‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left h hl.le
    _ ≤ Real.log U * (G * (U + (J : ℝ) * kernelError U Q V) *
        (D / (U * Real.log U ^ 2))) := by
      gcongr
      exact coeff t X i U a hU ha
    _ = _ := by
      unfold kernelError
      rw [show 1 - 8 * rho0 = 1 + (-8 * rho0) by ring,
        Real.rpow_add hUp, Real.rpow_one]
      field_simp

private theorem energy_lower {t : TerminalParameters} (ht : IsAdmissible t)
    {X Y : ℝ} (hL : 0 < L X) (hll : 2 ≤ Real.log (L X))
    {Q J : ℕ} [NeZero Q] (a : ArithmeticSequence)
    (χ : Fin J → DirichletCharacter ℂ Q) (v : Fin J → ℝ)
    (hv : ∀ j, v j ∈ exceptionalFrequencies t X Y a (χ j)) :
    (J : ℝ) * primeMin t X ^ (-2 * ν₀) ≤ energy t X 0 a χ v := by
  have hP : 0 < primeMin t X := Real.rpow_pos_of_pos hL _
  have hb := (band_exponents ht).1
  have hlog (k : ℕ) : 0 ≤ Real.log ((2 : ℝ) ^ k) :=
    Real.log_nonneg (one_le_pow₀ (by norm_num))
  unfold energy
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ j : Fin J, primeMin t X ^ (-2 * ν₀) := by simp [mul_comm]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j _
      obtain ⟨_, k, hk, hlarge⟩ := hv j
      have hlogk : 1 ≤ Real.log ((2 : ℝ) ^ k) := by
        have h := (block_geometry ht hL hll 0 k hk).2.1
        nlinarith [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hll)]
      calc
        _ = (primeMin t X ^ (-ν₀)) ^ 2 := by
          rw [← Real.rpow_mul_natCast hP.le]
          congr 1
          push_cast
          ring
        _ ≤ ‖primePolynomial t X 0 ((2 : ℝ) ^ k) a (χ j) (v j)‖ ^ 2 :=
          pow_le_pow_left₀ (by positivity) hlarge 2
        _ ≤ _ * ‖primePolynomial t X 0 ((2 : ℝ) ^ k) a (χ j) (v j)‖ ^ 2 :=
          le_mul_of_one_le_left (sq_nonneg _) hlogk
        _ ≤ _ := Finset.single_le_sum (f := fun k =>
          Real.log ((2 : ℝ) ^ k) * ‖primePolynomial t X 0 ((2 : ℝ) ^ k) a (χ j) (v j)‖ ^ 2)
          (fun k _ => mul_nonneg (hlog k) (sq_nonneg _)) hk

private theorem absorption_factor {t : TerminalParameters} (ht : IsAdmissible t)
    {X : ℝ} (hL : 1 ≤ L X) :
    L X * primeMin t X ^ (2 * ν₀ - 8 * rho0) ≤ (L X)⁻¹ := by
  have hp := (band_exponents ht).2.2
  have hLp : 0 < L X := by linarith
  unfold TransferDataSpec.primeMin TerminalDataSpec.primeMin ν₀
  rw [← Real.rpow_mul hLp.le]
  calc
    _ = L X ^ (1 + t.b₁ * (2 * (rho0 / 8) - 8 * rho0)) := by
      rw [Real.rpow_add hLp, Real.rpow_one]
    _ ≤ L X ^ (-(1 : ℝ)) := by
      apply Real.rpow_le_rpow_of_exponent_le hL
      nlinarith
    _ = _ := by rw [Real.rpow_neg_one]

theorem band_energy_conditional (primeGram : GramBoundSpec.primeGramStatement) :
    bandEnergyStatement := by
  intro t ht E hE
  obtain ⟨G, hG, gram⟩ := primeGram gramCutoff OrdinaryV89.gramCutoff_valid
  obtain ⟨D, hD, coeff⟩ := block_coefficient_norm_conditional
  obtain ⟨hb, hB, _⟩ := band_exponents ht
  have hC : 2 ≤ t.C := ht.2.1
  have hC₁ : 2 ≤ t.C₁ := ht.2.2.1
  have hl₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let H := Real.log 10 + t.C + (t.C₁ + 3) * (1 + E)
  let R := (t.B / Real.log 2 + 1) / (t.b₁ / 2)
  let F := (2 : ℝ) ^ (8 * rho0)
  have hH : 0 < H := by
    dsimp [H]
    have hp : 0 ≤ (t.C₁ + 3) * (1 + E) := by positivity
    linarith [Real.log_nonneg (by norm_num : 1 ≤ (10 : ℝ))]
  have hR : 0 < R := by
    have hb' : 0 < t.b₁ := by linarith
    have hB' : 0 < t.B := hb'.trans_le hB
    dsimp [R]
    positivity
  have hF : 0 < F := by dsimp [F]; positivity
  let M := G * D * R * (1 + F * H)
  have hM : 0 < M := by dsimp [M]; positivity
  let C := max (max H R) (2 * M)
  have hHC : H ≤ C := (le_max_left H R).trans (le_max_left _ _)
  have hRC : R ≤ C := (le_max_right H R).trans (le_max_left _ _)
  have hMC : 2 * M ≤ C := le_max_right _ _
  let X₀ := max 3 (Real.exp (max (Real.exp 2) (2 * M)))
  refine ⟨C, X₀, hH.trans_le hHC, le_max_left _ _, ?_⟩
  intro X Y hX hy₁ hy₂ Q _ hQ
  have hX₁ : 1 ≤ X := by
    have := (le_max_left (3 : ℝ) (Real.exp (max (Real.exp 2) (2 * M)))).trans hX
    linarith
  have hlower : max (Real.exp 2) (2 * M) ≤ L X :=
    (Real.le_log_iff_exp_le (by linarith : 0 < X)).2 ((le_max_right _ _).trans hX)
  have hL : 0 < L X := (Real.exp_pos _).trans_le ((le_max_left _ _).trans hlower)
  have hll : 2 ≤ Real.log (L X) := (Real.le_log_iff_exp_le hL).2 ((le_max_left _ _).trans hlower)
  have hL₁ : 1 ≤ L X := by
    by_contra! h
    linarith [Real.log_neg hL h]
  have hML : 2 * M ≤ L X := (le_max_right _ _).trans hlower
  obtain ⟨hY, hheight⟩ := height_log ht hE hX₁ hL₁ hy₁ hy₂ hQ
  have hg (i : Fin 2) (k : ℕ) (hk : k ∈ dyadicBlocks t X i) :=
    block_geometry ht hL hll i k hk
  have hh (i : Fin 2) : (∑ k ∈ dyadicBlocks t X i, (Real.log ((2 : ℝ) ^ k))⁻¹) ≤ R :=
    block_logs ht hL hll i
  refine ⟨hheight.trans (mul_le_mul_of_nonneg_right hHC hL.le),
    fun i => ⟨fun k hk => (hg i k hk).1, (hh i).trans hRC⟩, ?_⟩
  intro a ha J χ v hv hsep
  let V := Y ^ (t.C₁ + 3)
  -- The Gram vectors use the conjugate phase, so apply Gram at frequencies −v.
  have hlist : TwistList V χ (fun j => -v j) := by
    refine ⟨by positivity, fun j => by simpa only [abs_neg] using (hv j).1, ?_⟩
    intro j k hjk hχ
    simpa only [neg_sub_neg, abs_sub_comm (v k) (v j)] using hsep j k hjk hχ
  let P := primeMin t X
  have hP : 0 < P := Real.rpow_pos_of_pos hL _
  have hsum (i : Fin 2) :
      energy t X i a χ v ≤ M * (1 + (J : ℝ) * L X * P ^ (-8 * rho0)) := by
    let A := G * D * (1 + (J : ℝ) * L X * P ^ (-8 * rho0) * (F * H))
    have hA : 0 ≤ A := by dsimp [A]; positivity
    have hA' : A ≤ G * D * (1 + F * H) * (1 + (J : ℝ) * L X * P ^ (-8 * rho0)) := by
      dsimp [A]
      have h := mul_nonneg (mul_nonneg hG.le hD.le)
        (show 0 ≤ F * H + (J : ℝ) * L X * P ^ (-8 * rho0) by positivity)
      linarith only [h]
    unfold energy
    calc
      _ ≤ ∑ k ∈ dyadicBlocks t X i, A * (Real.log ((2 : ℝ) ^ k))⁻¹ := by
        apply Finset.sum_le_sum
        intro k hk
        let U := (2 : ℝ) ^ k
        have huLog : 1 ≤ Real.log U := by
          have h := (hg i k hk).2.1
          nlinarith [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hll)]
        have hu : 2 ≤ U := by
          exact (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1).trans
            ((Real.le_log_iff_exp_le (by positivity : 0 < U)).1 huLog)
        have hpw : U ^ (-8 * rho0) ≤ F * P ^ (-8 * rho0) := by
          have hh := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < P / 2)
            (hg i k hk).1 (by linarith [rho_pos] : -8 * rho0 ≤ 0)
          refine hh.trans_eq ?_
          dsimp [F]
          rw [Real.div_rpow hP.le (by norm_num), div_eq_mul_inv, ← Real.rpow_neg (by norm_num : 0 ≤ (2 : ℝ))]
          ring_nf
        have herr : U ^ (-8 * rho0) * kernelLog Q V ≤ (L X * P ^ (-8 * rho0)) * (F * H) := by
          calc
            _ ≤ U ^ (-8 * rho0) * (H * L X) := mul_le_mul_of_nonneg_left hheight (by positivity)
            _ ≤ (F * P ^ (-8 * rho0)) * (H * L X) :=
              mul_le_mul_of_nonneg_right hpw (by positivity)
            _ = _ := by ring
        refine (block_energy hG hD gram coeff χ v hlist hu t X i a ha).trans ?_
        rw [← div_eq_mul_inv]
        apply div_le_div_of_nonneg_right _ (by linarith : 0 ≤ Real.log U)
        dsimp [A]
        have hscaled : (J : ℝ) * (U ^ (-8 * rho0) * kernelLog Q V) ≤
            (J : ℝ) * L X * P ^ (-8 * rho0) * (F * H) :=
          (mul_le_mul_of_nonneg_left herr (Nat.cast_nonneg J)).trans_eq (by ring)
        exact mul_le_mul_of_nonneg_left (add_le_add_right hscaled 1) (by positivity)
      _ = A * (∑ k ∈ dyadicBlocks t X i, (Real.log ((2 : ℝ) ^ k))⁻¹) :=
        (Finset.mul_sum ..).symm
      _ ≤ A * R := mul_le_mul_of_nonneg_left (hh i) hA
      _ ≤ (G * D * (1 + F * H) * (1 + (J : ℝ) * L X * P ^ (-8 * rho0))) * R :=
        mul_le_mul_of_nonneg_right hA' hR.le
      _ = _ := by dsimp [M]; ring
  have hlow := energy_lower ht hL hll a χ v hv
  -- Relative to the first-band lower bound, the error contributes at most one half.
  have habs : M * ((J : ℝ) * L X * P ^ (-8 * rho0)) ≤
      ((J : ℝ) * P ^ (-2 * ν₀)) / 2 := by
    have hw := absorption_factor ht hL₁
    have hMdiv : M * (L X)⁻¹ ≤ 1 / 2 := by
      rw [← div_eq_mul_inv]
      apply (div_le_iff₀ hL).2
      linarith
    calc
      _ = (M * (L X * P ^ (2 * ν₀ - 8 * rho0))) * ((J : ℝ) * P ^ (-2 * ν₀)) := by
        symm
        calc
          _ = M * ((J : ℝ) * L X) * (P ^ (2 * ν₀ - 8 * rho0) * P ^ (-2 * ν₀)) := by ring
          _ = _ := by
            rw [← Real.rpow_add hP, show 2 * ν₀ - 8 * rho0 + -(2 : ℝ) * ν₀ = -8 * rho0 by ring]
            ring
      _ ≤ (M * (L X)⁻¹) * ((J : ℝ) * P ^ (-2 * ν₀)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw hM.le) (by positivity)
      _ ≤ (1 / 2) * ((J : ℝ) * P ^ (-2 * ν₀)) :=
        mul_le_mul_of_nonneg_right hMdiv (by positivity)
      _ = _ := by ring
  have hJ : (J : ℝ) * P ^ (-2 * ν₀) ≤ 2 * M := by
    have hfirst := hsum 0
    linarith only [hlow, hfirst, habs]
  refine ⟨hlow, fun i => ⟨(hsum i).trans ?_, ?_⟩⟩
  · exact mul_le_mul_of_nonneg_right (by linarith [hMC]) (by positivity)
  · have hupper := hsum i
    linarith only [hupper, habs, hJ, hMC]

end

end OrdinaryV89.BandEnergy

theorem _root_.«OrdinaryV89».«BandEnergy».«band_energy» : _root_.«OrdinaryV89».«BandEnergySpec».«bandEnergyStatement» :=
  @_root_.«OrdinaryV89».«BandEnergy».«band_energy_conditional» (@_root_.«OrdinaryV89».«GramBound».«prime_gram»)
theorem _root_.«OrdinaryV89».«BandEnergy».«block_coefficient_norm» : _root_.«OrdinaryV89».«BandEnergySpec».«blockCoefficientNormStatement» :=
  @_root_.«OrdinaryV89».«BandEnergy».«block_coefficient_norm_conditional»
