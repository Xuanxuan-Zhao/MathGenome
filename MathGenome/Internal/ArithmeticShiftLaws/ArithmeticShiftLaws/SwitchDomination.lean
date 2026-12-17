import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.SwitchLaw
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.SwitchDomination

open scoped ENNReal BigOperators

namespace ArithmeticShiftLaws.SwitchDomination

open Classical SwitchDominationSpec SwitchLawSpec
open LocalUniformity (primesUpTo mem_primesUpTo)
noncomputable section

abbrev eligibleCofactors := SwitchDominationSpec.eligibleCofactors

open private card_primesUpTo from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.PrimeEstimates
open private eligible_of_mass_ne_zero mass_upper_at colour_prime from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.SwitchLaw
open private binMass_mul_conditional from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.BinExperiment

private def primeFactorWeight (p : ℕ) : ℝ := 1 - 1 / (p : ℝ)

private theorem primeFactorWeight_pos {p : ℕ} (hp : p.Prime) :
    0 < primeFactorWeight p := by
  have h : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  unfold primeFactorWeight
  rw [sub_pos, div_lt_iff₀ (by positivity)]
  simpa using h

private theorem ofReal_primeFactorWeight (p : ℕ) (hp : p.Prime) :
    ENNReal.ofReal (primeFactorWeight p) = 1 - (p : ℝ≥0∞)⁻¹ := by
  rw [primeFactorWeight, ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one,
    one_div, ENNReal.ofReal_inv_of_pos]
  · rw [ENNReal.ofReal_natCast]
  · exact_mod_cast hp.pos

/-- Bound the truncated reciprocal sum by the full geometric law on the allowed primes. -/
private theorem harmonic_supported (F S : Finset ℕ) (hF : IsPrimeSet F)
    (hS : ∀ s ∈ S, 0 < s ∧ SupportedOnPrimes s F) :
    (∑ s ∈ S, 1 / (s : ℝ)) ≤ ∏ p ∈ F, (primeFactorWeight p)⁻¹ := by
  let A := ∏ p ∈ F, primeFactorWeight p
  have hA : 0 < A := Finset.prod_pos fun p hp => primeFactorWeight_pos (hF p hp)
  have hmass (s : ℕ) (hs : s ∈ S) :
      colourMass F s = ENNReal.ofReal (A / s) := by
    have hpos : 0 < (s : ℝ) := by exact_mod_cast (hS s hs).1
    rw [ENNReal.ofReal_div_of_pos hpos, ENNReal.ofReal_natCast]
    simp [colourMass, BinExperimentSpec.colourMass, (hS s hs).1, (hS s hs).2, A,
      ENNReal.ofReal_prod_of_nonneg (fun p hp => (primeFactorWeight_pos (hF p hp)).le)]
    congr 1
    exact Finset.prod_congr rfl fun p hp => (ofReal_primeFactorWeight p (hF p hp)).symm
  have hle := (ENNReal.sum_le_tsum (f := colourMass F) S).trans (colourMass_tsum F hF).le
  rw [Finset.sum_congr rfl hmass, ← ENNReal.ofReal_sum_of_nonneg (fun s hs => by positivity),
    ← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff (by norm_num)] at hle
  simp_rw [div_eq_mul_inv, one_mul] at hle ⊢
  rw [← Finset.mul_sum] at hle
  rw [Finset.prod_inv_distrib]
  change _ ≤ A⁻¹
  rw [← one_div, le_div_iff₀ hA, mul_comm]
  exact hle

private theorem largePrimeCount {C : ℝ}
    (hC : 0 < C) (hpi : ∀ x : ℝ, 2 ≤ x →
      (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ C * (x / Real.log x))
    {x z : ℝ} (hx : 0 ≤ x) (hz : 1 < z) :
    (((primesUpTo x).filter fun q : ℕ => z < (q : ℝ)).card : ℝ) ≤ C * (x / Real.log z) := by
  have hlogz : 0 < Real.log z := Real.log_pos hz
  by_cases h : ((primesUpTo x).filter fun q : ℕ => z < (q : ℝ)).Nonempty
  · obtain ⟨q, hq⟩ := h
    obtain ⟨hq, hzq⟩ := Finset.mem_filter.mp hq
    obtain ⟨hq, hqx⟩ := (mem_primesUpTo x q).mp hq
    have h2 : 2 ≤ x := (by exact_mod_cast hq.two_le : (2 : ℝ) ≤ q).trans hqx
    have hcard := Finset.card_le_card (Finset.filter_subset (fun q : ℕ => z < (q : ℝ)) (primesUpTo x))
    rw [card_primesUpTo] at hcard
    refine (by exact_mod_cast hcard : _ ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ)).trans ((hpi x h2).trans ?_)
    gcongr
    exact hzq.le.trans hqx
  · rw [Finset.not_nonempty_iff_eq_empty.mp h]
    simpa using (show 0 ≤ C * (x / Real.log z) from by positivity)

private theorem cofactorCount_aux {C : ℝ} (hC : 0 < C)
    (hpi : ∀ x : ℝ, 2 ≤ x → (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ C * (x / Real.log x))
    (P : Finset ℕ) {x X z : ℝ} (hx : 0 ≤ x) (hxX : x ≤ X) (hz : 1 < z) :
    ((eligibleCofactors P z x).card : ℝ) ≤
      (C * x / Real.log z) * ∏ p ∈ primesUpTo X \ P, (primeFactorWeight p)⁻¹ := by
  have hlogz : 0 < Real.log z := Real.log_pos hz
  let S := (Finset.Icc 1 ⌊X⌋₊).filter fun s => Avoids s P
  let R (s : ℕ) := (primesUpTo (x / s)).filter fun q : ℕ => z < (q : ℝ)
  have hs (s : ℕ) (hs : s ∈ S) : 0 < s ∧ (s : ℝ) ≤ X ∧ Avoids s P := by
    obtain ⟨hs, ha⟩ := Finset.mem_filter.mp hs
    obtain ⟨h1, hX⟩ := Finset.mem_Icc.mp hs
    exact ⟨h1, (Nat.le_floor_iff (hx.trans hxX)).mp hX, ha⟩
  have hF : IsPrimeSet (primesUpTo X \ P) :=
    fun p hp => ((mem_primesUpTo X p).mp (Finset.mem_sdiff.mp hp).1).1
  have hsupport s (h : s ∈ S) : 0 < s ∧ SupportedOnPrimes s (primesUpTo X \ P) := by
    obtain ⟨hpos, hX, ha⟩ := hs s h
    refine ⟨hpos, fun p hp hd => Finset.mem_sdiff.mpr ⟨(mem_primesUpTo X p).mpr
      ⟨hp, (by exact_mod_cast Nat.le_of_dvd hpos hd : (p : ℝ) ≤ s).trans hX⟩,
        fun hmem => ha p hmem hd⟩⟩
  -- Every cofactor is the product of at least one pair in this finite family.
  have hcard : (eligibleCofactors P z x).card ≤ (S.sigma R).card := by
    apply Finset.card_le_card_of_surjOn (fun t : Σ _ : ℕ, ℕ => t.1 * t.2)
    intro r hr
    obtain ⟨hr, havoid, q, hq, hd, hzq⟩ :=
      Finset.mem_filter.mp (show r ∈ (Finset.Icc 1 ⌊x⌋₊).filter _ from hr)
    obtain ⟨hr1, hrx⟩ := Finset.mem_Icc.mp hr
    have hrx := (Nat.le_floor_iff hx).mp hrx
    obtain ⟨s, hrs⟩ := hd
    have hsp : 0 < s := by
      by_contra! h
      simp [Nat.eq_zero_of_le_zero h] at hrs
      omega
    have heq : s * q = r := by rw [mul_comm, ← hrs]
    have hsr : s ≤ r := Nat.le_of_dvd hr1 ⟨q, heq.symm⟩
    have hcast : (s : ℝ) * q = r := by exact_mod_cast heq
    refine ⟨⟨s, q⟩, Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨hsp, (Nat.le_floor_iff (hx.trans hxX)).mpr
        ((by exact_mod_cast hsr : (s : ℝ) ≤ r).trans (hrx.trans hxX))⟩,
      fun p hp hd => havoid p hp (heq ▸ dvd_mul_of_dvd_left hd q)⟩, ?_⟩, heq⟩
    exact Finset.mem_filter.mpr ⟨(mem_primesUpTo _ q).mpr ⟨hq,
      (le_div_iff₀ (by exact_mod_cast hsp : (0 : ℝ) < s)).mpr
        (by rwa [mul_comm, hcast])⟩, hzq⟩
  calc
    _ ≤ ((S.sigma R).card : ℝ) := by exact_mod_cast hcard
    _ = ∑ s ∈ S, ((R s).card : ℝ) := by rw [Finset.card_sigma, Nat.cast_sum]
    _ ≤ ∑ s ∈ S, (C * x / Real.log z) * (1 / (s : ℝ)) := by
      apply Finset.sum_le_sum
      intro s hs
      convert largePrimeCount hC hpi (show 0 ≤ x / (s : ℝ) by positivity) hz using 1
      ring
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (harmonic_supported _ _ hF hsupport) (by positivity)

theorem cofactorCount : cofactorCountStatement := by
  intro β k hβ hβ'
  obtain ⟨C, hC, hpi⟩ := LocalUniformity.Ordinary.piBound
  obtain ⟨_, D, _, hD, hprod⟩ := PrimeEstimates.primeProduct
  let A := Real.exp (2 * (k : ℝ))
  let L : ℝ := 1 + 2 * k / Real.log 3
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨C * A * D * L / β, by positivity, fun N m hN hm P hp hP => ?_⟩
  let X := A * N
  let z := (N : ℝ) ^ β
  have hN' : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : 0 < (N : ℝ) := by linarith
  have hA : 1 ≤ A := Real.one_le_exp (by positivity)
  have hNX : (N : ℝ) ≤ X := le_mul_of_one_le_left (by positivity) hA
  have h3X := hN'.trans hNX
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  have hz : 1 < z := Real.one_lt_rpow (by linarith) hβ
  have hlogzpos : 0 < Real.log z := Real.log_pos hz
  have hlogz : Real.log z = β * Real.log (N : ℝ) := Real.log_rpow hNpos _
  have hlogX : Real.log X ≤ L * Real.log (N : ℝ) := by
    have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have hh := Real.log_le_log (by norm_num : (0 : ℝ) < 3) hN'
    dsimp [X, A, L]
    rw [Real.log_mul (Real.exp_ne_zero _) hNpos.ne', Real.log_exp, add_mul, one_mul]
    have ht := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2 * (k : ℝ) / Real.log 3)
    rw [div_mul_cancel₀ _ hl3.ne'] at ht
    linarith
  have hsub : P ⊆ primesUpTo X := by
    intro p h
    exact (mem_primesUpTo X p).mpr ⟨hp p h, (hP p h).trans
      ((Real.rpow_le_self_of_one_le (by linarith) (by linarith)).trans hNX)⟩
  have hcomp : (∏ p ∈ primesUpTo X \ P, (primeFactorWeight p)⁻¹) =
      (∏ p ∈ primesUpTo X, (primeFactorWeight p)⁻¹) * ∏ p ∈ P, primeFactorWeight p := by
    rw [← Finset.prod_sdiff hsub (f := fun p => (primeFactorWeight p)⁻¹), mul_assoc,
      ← Finset.prod_mul_distrib]
    have he : (∏ p ∈ P, (primeFactorWeight p)⁻¹ * primeFactorWeight p) = 1 :=
      Finset.prod_eq_one fun p h => inv_mul_cancel₀ (primeFactorWeight_pos (hp p h)).ne'
    rw [he, mul_one]
  have hprodX := (hprod X h3X).2
  change (∏ p ∈ primesUpTo X, (primeFactorWeight p)⁻¹) ≤ _ at hprodX
  change ((eligibleCofactors P z (X / m)).card : ℝ) ≤ _
  calc
    _ ≤ (C * (X / m) / Real.log z) *
        ∏ p ∈ primesUpTo X \ P, (primeFactorWeight p)⁻¹ :=
      cofactorCount_aux hC hpi P (by positivity)
        (div_le_self (by positivity) (by exact_mod_cast hm)) hz
    _ ≤ (C * (X / m) / Real.log z) *
        ((D * (L * Real.log (N : ℝ))) * ∏ p ∈ P, primeFactorWeight p) := by
      rw [hcomp]
      have hweight : 0 ≤ ∏ p ∈ P, primeFactorWeight p :=
        Finset.prod_nonneg fun p h => (primeFactorWeight_pos (hp p h)).le
      gcongr
      exact hprodX.trans (by gcongr)
    _ = _ := by rw [hlogz]; dsimp [X]; field_simp; ring_nf; simp [primeFactorWeight, one_div]

private theorem mass_le_cofactor_indicator {k N : ℕ} {β : ℝ} {P : Finset ℕ}
    {Q : Fin k → Finset ℕ} {w : ℝ → ℝ} (hw : IsBinWindow w)
    (r : ℕ) (b : Fin k → ℤ) (m : Fin k → ℕ) (hm : 0 < ∏ i, m i) :
    switchMass N β P Q w (r, b, m) ≤
      if r ∈ eligibleCofactors P ((N : ℝ) ^ β)
          (Real.exp (2 * k) * N / (∏ i, m i : ℕ)) then
        ENNReal.ofReal (Real.exp k) * ∏ i, binWeight w (m i) (b i) else 0 := by
  by_cases hz : switchMass N β P Q w (r, b, m) = 0
  · rw [hz]; exact zero_le
  have hu := mass_upper_at (N := N) (β := β) (P := P) (Q := Q) hw r b m
  have hn : switchInteger (r, b, m) ∈ Finset.Icc 1 ⌊Real.exp (2 * k) * N⌋₊ := by
    by_contra h
    rw [ite_eq_right h] at hu
    exact hz (nonpos_iff_eq_zero.mp hu)
  rw [ite_eq_left hn] at hu
  obtain ⟨hr, hav, hlarge, _, _⟩ := eligible_of_mass_ne_zero hz
  have hprod : 0 < ((∏ i, m i : ℕ) : ℝ) := by exact_mod_cast hm
  have hn' := (Nat.le_floor_iff (by positivity : 0 ≤ Real.exp (2 * k) * N)).mp
    (Finset.mem_Icc.mp hn).2
  change ((r * ∏ i, m i : ℕ) : ℝ) ≤ _ at hn'
  rw [Nat.cast_mul] at hn'
  have hcut : (r : ℝ) ≤ Real.exp (2 * k) * N / (∏ i, m i : ℕ) :=
    (le_div_iff₀ hprod).mpr hn'
  have hmem : r ∈ eligibleCofactors P ((N : ℝ) ^ β)
      (Real.exp (2 * k) * N / (∏ i, m i : ℕ)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hr,
      (Nat.le_floor_iff (by positivity)).mpr hcut⟩, hav, hlarge⟩
  rw [ite_eq_left hmem]
  exact hu

private theorem colour_product {k : ℕ} {P : Finset ℕ} {Q : Fin k → Finset ℕ}
    (hs : IsPrimeSplit P Q) (m : Fin k → ℕ)
    (hm : ∀ i, 0 < m i ∧ SupportedOnPrimes (m i) (Q i)) :
    (∏ i, colourMass (Q i) (m i)) =
      ENNReal.ofReal ((∏ p ∈ P, primeFactorWeight p) / (∏ i, m i : ℕ)) := by
  have hp : 0 < ∏ i, m i := Finset.prod_pos fun i _ => (hm i).1
  have he : Finset.univ.biUnion Q = P := by
    ext p
    simpa only [Finset.mem_biUnion, Finset.mem_univ, true_and] using (hs.2.1 p).symm
  have hn : 0 < ((∏ i, m i : ℕ) : ℝ) := by exact_mod_cast hp
  simp only [colourMass, BinExperimentSpec.colourMass, hm, true_and, ite_true]
  rw [ENNReal.prod_div_distrib_of_ne_top (fun i _ => ENNReal.natCast_ne_top (m i)),
    ENNReal.ofReal_div_of_pos hn, ENNReal.ofReal_natCast, Nat.cast_prod]
  congr 1
  rw [← Finset.prod_biUnion (fun i _ j _ hij => hs.2.2 hij), he,
    ENNReal.ofReal_prod_of_nonneg (fun p h => (primeFactorWeight_pos (hs.1 p h)).le)]
  exact Finset.prod_congr rfl fun p h => (ofReal_primeFactorWeight p (hs.1 p h)).symm

/-- Compare the first joint masses before applying the common conditional law. -/
private theorem marginal_first_le {k N : ℕ} {β C : ℝ} {P : Finset ℕ}
    {Q : Fin k → Finset ℕ} {w : ℝ → ℝ} (hC : 0 < C)
    (hcount : ∀ m : ℕ, 0 < m →
      ((eligibleCofactors P ((N : ℝ) ^ β) (Real.exp (2 * k) * N / m)).card : ℝ) ≤
        C * ((N : ℝ) / m) * ∏ p ∈ P, primeFactorWeight p)
    (hs : IsPrimeSplit P Q) (hw : IsBinWindow w) (b : Fin k → ℤ) (m : Fin k → ℕ) :
    (∑' r, switchMass N β P Q w (r, b, m)) ≤
      ENNReal.ofReal (C * Real.exp k * N) *
        ∏ i, (colourMass (Q i) (m i) * binWeight w (m i) (b i)) := by
  by_cases hm : ∀ i, 0 < m i ∧ SupportedOnPrimes (m i) (Q i)
  swap
  · have hz (r : ℕ) : switchMass N β P Q w (r, b, m) = 0 :=
      by_contra fun h => hm (eligible_of_mass_ne_zero h).2.2.2.2
    simp [hz]
  let M := ∏ i, m i
  have hM : 0 < M := Finset.prod_pos fun i _ => (hm i).1
  let R := eligibleCofactors P ((N : ℝ) ^ β) (Real.exp (2 * k) * N / M)
  let W := ∏ i, binWeight w (m i) (b i)
  have hsum : (∑' r : ℕ, if r ∈ R then ENNReal.ofReal (Real.exp k) * W else 0) =
      (R.card : ℝ≥0∞) * (ENNReal.ofReal (Real.exp k) * W) := by
    rw [tsum_eq_sum (s := R) (fun r hr => ite_eq_right hr)]
    simp [Finset.sum_const, nsmul_eq_mul]
  calc
    _ ≤ ∑' r : ℕ, if r ∈ R then ENNReal.ofReal (Real.exp k) * W else 0 :=
      ENNReal.tsum_le_tsum fun r => mass_le_cofactor_indicator hw r b m hM
    _ = _ := hsum
    _ ≤ _ := by
      rw [Finset.prod_mul_distrib, colour_product hs m hm, ← mul_assoc, ← mul_assoc]
      refine mul_le_mul' ?_ le_rfl
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ (C * ((N : ℝ) / M) * ∏ p ∈ P, primeFactorWeight p) * Real.exp k :=
          mul_le_mul_of_nonneg_right (hcount M hM) (Real.exp_pos _).le
        _ = _ := by ring

theorem switchDomination : switchDominationStatement := by
  intro ε β k hε _ hβ hβ' _
  obtain ⟨C, hC, hcount⟩ := cofactorCount β k hβ hβ'
  let a := Real.exp (-(k : ℝ)) * (ε / 2)
  have ha : 0 < a := by dsimp [a]; positivity
  refine ⟨C * Real.exp k / a, by positivity, fun N α P Q w hN _ hαβ hP hs hw hbad E => ?_⟩
  dsimp only
  let T := ∑' x, switchMass N β P Q w x
  let D := ENNReal.ofReal (C * Real.exp k / a)
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hP' (p : ℕ) (hp : p ∈ P) : (p : ℝ) ≤ (N : ℝ) ^ β :=
    (hP p hp).trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by omega)) hαβ.le)
  have hl : ENNReal.ofReal (a * N) ≤ T := by
    have h := SwitchLaw.switchMass_lower N α β ε P Q w hε hαβ hP hs hw hbad (Finset.Icc 1 N)
      (fun _ h => h) (by
        simp only [Nat.card_Icc, Nat.add_sub_cancel]
        have hε' : ε ≤ 1 := by linarith
        simpa using mul_le_mul_of_nonneg_right hε' hNpos.le)
    refine (le_of_eq ?_).trans (h.trans (ENNReal.tsum_le_tsum fun x => by split_ifs <;> simp))
    congr 1
    dsimp [a]
    ring
  have hscale : ENNReal.ofReal (C * Real.exp k * N) / T ≤ D := by
    calc
      _ ≤ ENNReal.ofReal (C * Real.exp k * N) / ENNReal.ofReal (a * N) :=
        ENNReal.div_le_div_left hl _
      _ = D := by
        rw [← ENNReal.ofReal_div_of_pos (by positivity)]
        congr 1
        field_simp
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  rintro ⟨b, m, m'⟩
  by_cases he : (b, m, m') ∈ E
  · simp only [ite_eq_left he]
    change (∑' r, switchDoubleMass N β P Q w (r, b, m) m' / T) ≤
      D * ∏ i, binJoint (Q i) w (m i) (b i) (m' i)
    have hj (i : Fin k) : binJoint (Q i) w (m i) (b i) (m' i) =
        (colourMass (Q i) (m i) * binWeight w (m i) (b i)) *
          binConditional (Q i) w (b i) (m' i) := by
      rw [binJoint, BinExperimentSpec.binJoint, ← mul_assoc]
      exact congrArg (· * binConditional (Q i) w (b i) (m' i))
        (binMass_mul_conditional (Q i) (colour_prime hs i) hw (b i) (m i))
    simp_rw [hj, SwitchLawSpec.switchDoubleMass]
    rw [Finset.prod_mul_distrib]
    simp only [ENNReal.div_eq_inv_mul, ← mul_assoc, ENNReal.tsum_mul_right,
      ENNReal.tsum_mul_left]
    have hb := marginal_first_le hC (fun M hM => hcount N M hN hM P hs.1 hP') hs hw b m
    calc
      _ ≤ T⁻¹ * (ENNReal.ofReal (C * Real.exp k * N) *
          ∏ i, (colourMass (Q i) (m i) * binWeight w (m i) (b i))) *
          ∏ i, binConditional (Q i) w (b i) (m' i) := by gcongr
      _ ≤ _ := by rw [← mul_assoc, ← ENNReal.div_eq_inv_mul]; gcongr
  · simp [he]

end
end ArithmeticShiftLaws.SwitchDomination
