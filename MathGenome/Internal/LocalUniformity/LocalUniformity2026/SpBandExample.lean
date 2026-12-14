import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.SpBandExample
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Specdef
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Bands
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.PrimeEstimates
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open Filter MeasureTheory
open scoped BigOperators Asymptotics Topology

namespace LocalUniformity.SpBandExample

open SpBandExampleSpec SpecdefSpec SpScaleSpec

noncomputable section

private theorem log_tendsto : Tendsto L atTop atTop := Real.tendsto_log_atTop

private theorem logPower_over_X (c : ℝ) :
    Tendsto (fun X => L X ^ c / X) atTop (𝓝 0) := by
  refine (((isLittleO_rpow_exp_atTop c).comp_tendsto log_tendsto).congr'
    EventuallyEq.rfl ?_).tendsto_div_nhds_zero
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
  exact Real.exp_log hX

private theorem mem_dyadic {P : ℝ} {p : ℕ} :
    p ∈ dyadicPrimeBand P ↔ p.Prime ∧ P ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * P := by
  rw [dyadicPrimeBand, Finset.mem_filter, mem_primesUpTo]
  tauto

private theorem mem_logBand {X b B : ℝ} {p : ℕ} :
    p ∈ logPrimeBand X b B ↔ p.Prime ∧ L X ^ b < (p : ℝ) ∧ (p : ℝ) ≤ L X ^ B :=
  mem_completePrimeBand _ _ _

private theorem eventually_band_nonempty {b B : ℝ} (hb : 0 < b) (hB : b < B)
    (hd : PrimeEstimatesSpec.dyadicPrimesStatement) :
    ∀ᶠ X : ℝ in atTop, (logPrimeBand X b B).Nonempty := by
  obtain ⟨c, C, P₀, hc, _, hP₀, h⟩ := hd
  have hbase := (tendsto_rpow_atTop hb).comp log_tendsto
  have hgap := (tendsto_rpow_atTop (sub_pos.mpr hB)).comp log_tendsto
  filter_upwards [log_tendsto.eventually_ge_atTop 1, hbase.eventually_ge_atTop P₀,
    hgap.eventually_ge_atTop 4] with X hL hl hg
  change P₀ ≤ L X ^ b at hl
  change 4 ≤ L X ^ (B - b) at hg
  have hp : P₀ ≤ 2 * L X ^ b := by linarith
  have hpos : 0 < L X ^ b := by linarith
  have hlog : 0 < Real.log (2 * L X ^ b) := Real.log_pos (by linarith)
  have hcard : 0 < ((dyadicPrimeBand (2 * L X ^ b)).card : ℝ) :=
    (mul_pos hc (div_pos (by positivity) hlog)).trans_le (h _ hp).1
  obtain ⟨p, hp'⟩ := Finset.card_pos.mp (by exact_mod_cast hcard)
  obtain ⟨hprime, hlo, hhi⟩ := mem_dyadic.mp hp'
  refine ⟨p, mem_logBand.mpr ⟨hprime, by linarith, ?_⟩⟩
  calc
    (p : ℝ) ≤ 2 * (2 * L X ^ b) := hhi
    _ ≤ L X ^ b * L X ^ (B - b) := by nlinarith
    _ = L X ^ B := by rw [← Real.rpow_add (by linarith), show b + (B - b) = B by ring]

private theorem uniform_probability {P : ℝ} (h : (dyadicPrimeBand P).Nonempty) :
    IsProbabilityWeight (dyadicPrimeBand P) (uniformLaw P) := by
  have hc : ((dyadicPrimeBand P).card : ℝ) ≠ 0 :=
    by exact_mod_cast (Finset.card_pos.mpr h).ne'
  refine ⟨fun _ _ => by unfold uniformLaw; positivity, ?_⟩
  simp [uniformLaw, hc]

private theorem availability_using_prime_estimates (hd : PrimeEstimatesSpec.dyadicPrimesStatement) :
    availabilityStatement := by
  intro a b B ha ha' hb hB
  have hsecond : 0 < secondLower B := by unfold secondLower; linarith
  have hdy := hd
  obtain ⟨c, C, P₀, hc, _, hP₀, h⟩ := hdy
  have hbase := (tendsto_rpow_atTop ha).comp log_tendsto
  constructor
  · filter_upwards [eventually_band_nonempty (by linarith : 0 < b) hB hd,
      eventually_band_nonempty hsecond (show secondLower B < secondUpper B by unfold secondUpper; linarith) hd,
      hbase.eventually_ge_atTop P₀] with X hfirst hsec hlarge
    refine ⟨hfirst, hsec, fun P hlo _ => uniform_probability ?_⟩
    have hp := hlarge.trans hlo
    have hc' : 0 < ((dyadicPrimeBand P).card : ℝ) :=
      (mul_pos hc (div_pos (by linarith) (Real.log_pos (by linarith)))).trans_le (h P hp).1
    exact Finset.card_pos.mp (by exact_mod_cast hc')
  · intro ε hε
    refine ⟨2 / c, by positivity, ?_⟩
    have herr := (isLittleO_log_rpow_atTop hε).bound (by norm_num : (0 : ℝ) < 1)
    filter_upwards [hbase.eventually_ge_atTop P₀, log_tendsto.eventually_ge_atTop 1,
      log_tendsto.eventually herr] with X hlarge hL herr'
    intro P hlo hhi p hp
    have hbig := hlarge.trans hlo
    have hP : 0 < P := by linarith
    have hlog : 0 < Real.log P := Real.log_pos (by linarith)
    have hcard := (h P hbig).1
    change c * (P / Real.log P) ≤ ((dyadicPrimeBand P).card : ℝ) at hcard
    have hcardpos := (mul_pos hc (div_pos hP hlog)).trans_le hcard
    have hlogle : Real.log P ≤ L X ^ ε := by
      calc
        _ ≤ Real.log (L X ^ (1 / 10 : ℝ)) := Real.log_le_log hP hhi
        _ = (1 / 10 : ℝ) * Real.log (L X) := Real.log_rpow (by linarith) _
        _ ≤ Real.log (L X) := by nlinarith [Real.log_nonneg hL]
        _ ≤ L X ^ ε := by
          have hL₀ : 0 ≤ L X := by linarith
          simpa [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hL),
            abs_of_nonneg (Real.rpow_nonneg hL₀ ε)] using herr' 
    have hcount : c * P ≤ ((dyadicPrimeBand P).card : ℝ) * Real.log P := by
      rw [← mul_div_assoc] at hcard
      exact (div_le_iff₀ hlog).mp hcard
    rw [uniformLaw, ← div_eq_mul_inv]
    apply (div_le_iff₀ hcardpos).2
    have hp' := (mem_dyadic.mp hp).2.2
    calc
      (p : ℝ) ≤ 2 * P := hp'
      _ ≤ (2 / c) * (Real.log P * (dyadicPrimeBand P).card) := by
        rw [div_mul_eq_mul_div]
        apply (le_div_iff₀ hc).2
        nlinarith only [hcount]
      _ ≤ (2 / c * L X ^ ε) * (dyadicPrimeBand P).card := by
        rw [mul_assoc]
        gcongr


private theorem integer_pos {I : ShortInterval} {n : ℤ} (hv : 0 ≤ I.v)
    (hn : n ∈ I.integers) : 0 < n := by
  have h := (mem_integers I n).mp hn
  exact_mod_cast hv.trans_lt h.1

private theorem countMultiples (I : ShortInterval) (d : ℕ) (hd : 0 < d) :
    ({n ∈ I.integers | (d : ℤ) ∣ n}).card = (I.divide d).integers.card := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  symm
  refine Finset.card_bij (fun n _ => n * (d : ℤ)) ?_ ?_ ?_
  · intro n hn
    refine Finset.mem_filter.mpr ⟨(mem_integers _ _).mpr ?_, dvd_mul_left _ _⟩
    push_cast
    exact (mem_divide I d n hdR).mp ((mem_integers _ _).mp hn)
  · intro n _ m _ he
    exact mul_right_cancel₀ (by exact_mod_cast hd.ne') he
  · intro n hn
    obtain ⟨hn, z, rfl⟩ := Finset.mem_filter.mp hn
    refine ⟨z, (mem_integers _ _).mpr ((mem_divide I d z hdR).mpr ?_), mul_comm _ _⟩
    simpa [Int.cast_mul, mul_comm] using (mem_integers _ _).mp hn

private theorem count_error (I : ShortInterval) (d : ℕ) (hd : 0 < d) (hl : 0 ≤ I.length) :
    |(d : ℝ) * (({n ∈ I.integers | (d : ℤ) ∣ n}).card : ℝ) - I.length| ≤ d := by
  rw [countMultiples I d hd]
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  let J := I.divide (d : ℝ)
  change |(d : ℝ) * (J.integers.card : ℝ) - I.length| ≤ d
  have hlJ : 0 ≤ J.length := div_nonneg hl hdR.le
  have hf : ⌊J.v⌋ ≤ ⌊J.v + J.length⌋ := Int.floor_mono (by linarith)
  have hc : (J.integers.card : ℝ) = (⌊J.v + J.length⌋ : ℤ) - (⌊J.v⌋ : ℤ) := by
    rw [ShortInterval.integers, Int.card_Ioc, ← Int.cast_sub, ← Int.cast_natCast,
      Int.toNat_of_nonneg (sub_nonneg.mpr hf)]
  have he : |(J.integers.card : ℝ) - J.length| ≤ 1 := by
    rw [hc, abs_le]
    constructor <;>
      linarith [Int.floor_le J.v, Int.lt_floor_add_one J.v,
        Int.floor_le (J.v + J.length), Int.lt_floor_add_one (J.v + J.length)]
  have hh : (d : ℝ) * J.length = I.length := by
    change (d : ℝ) * (I.length / (d : ℝ)) = I.length
    field_simp
  calc
    _ = |(d : ℝ) * ((J.integers.card : ℝ) - J.length)| := by rw [mul_sub, hh]
    _ ≤ (d : ℝ) := by rw [abs_mul, abs_of_pos hdR]; simpa using mul_le_mul_of_nonneg_left he hdR.le

private def multipleWeight (d n : ℕ) : ℝ := if d ∣ n then (d : ℝ) else 0

private theorem windowMass_multiple (I : ShortInterval) (d : ℕ) (hv : 0 ≤ I.v) :
    windowMass (multipleWeight d) I =
      (d : ℝ) * (({n ∈ I.integers | (d : ℤ) ∣ n}).card : ℝ) := by
  rw [windowMass, mul_comm, ← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n hn
  have hn' := integer_pos hv hn
  simp only [intervalWeight, if_pos hn', multipleWeight]
  have hd : d ∣ n.toNat ↔ (d : ℤ) ∣ n := by
    rw [← Int.natCast_dvd_natCast, Int.toNat_of_nonneg hn'.le]
  simp only [hd]

private theorem singleton_weight {p : ℕ} (hp : p.Prime) :
    bandWeight {p} = multipleWeight p := by
  funext n
  simp only [bandWeight, harmonicMass, Finset.sum_singleton, one_div, inv_inv, multipleWeight]
  split <;> simp

private theorem weight_nonneg (b B X P : ℝ) (s p n : ℕ) :
    0 ≤ exampleWeight b B s X P p n := by
  unfold exampleWeight initialWeight primeDrawWeight weightedAverage logPrimeBandWeight bandWeight
  apply mul_nonneg (mul_nonneg ?_ ?_) ?_
  · apply Finset.sum_nonneg
    intro i hi
    simp only [smul_eq_mul]
    exact mul_nonneg (Finset.prod_nonneg (fun _ _ => by unfold uniformLaw; positivity))
      (by split <;> positivity)
  all_goals
    apply mul_nonneg (inv_nonneg.mpr (Finset.sum_nonneg fun _ _ => by positivity))
    exact Finset.sum_nonneg fun _ _ => by split <;> positivity

private theorem windowMass_error {b B X P : ℝ} {s p₀ : ℕ} (I : ShortInterval)
    (hv : 0 ≤ I.v) (hl : 0 ≤ I.length)
    (hP : 0 ≤ P) (hL : 1 ≤ L X)
    (hdis : 2 * P < L X ^ b) (hsep : L X ^ B < (p₀ : ℝ))
    (hp₀ : p₀.Prime) (hpmax : (p₀ : ℝ) ≤ L X ^ secondUpper B)
    (hbB : b ≤ B)
    (hν : IsProbabilityWeight (dyadicPrimeBand P) (uniformLaw P))
    (hR : (logPrimeBand X b B).Nonempty) :
    |windowMass (exampleWeight b B s X P p₀) I - I.length| ≤
      (2 * P) ^ s * L X ^ B * L X ^ secondUpper B := by
  let S := Fintype.piFinset (fun _ : Fin s => dyadicPrimeBand P)
  let R := logPrimeBand X b B
  let ν := uniformLaw P
  let μ := harmonicLaw R
  let w := fun ps : Fin s → ℕ => ∏ j, ν (ps j)
  let d := fun ps : Fin s → ℕ => ∏ j, ps j
  let M := (2 * P) ^ s * L X ^ B * L X ^ secondUpper B
  have hRprime : ∀ q ∈ R, Nat.Prime q := fun q hq => (mem_logBand.mp hq).1
  have hμ := harmonicLaw_isProbabilityWeight R hR hRprime
  have hw₀ : ∀ ps ∈ S, 0 ≤ w ps := fun ps hps =>
    Finset.prod_nonneg fun j _ => hν.1 _ (Fintype.mem_piFinset.mp hps j)
  have hw₁ : ∑ ps ∈ S, w ps = 1 := by
    simp [S, w, Finset.sum_prod_piFinset, hν.2, ν]
  have hcop : ∀ ps ∈ S, ∀ q ∈ R, Nat.Coprime (d ps) q ∧ Nat.Coprime (d ps * q) p₀ := by
    intro ps hps q hq
    obtain ⟨hqprime, hqlo, hqhi⟩ := mem_logBand.mp hq
    have hj : ∀ j, (ps j).Prime ∧ (ps j : ℝ) ≤ 2 * P := fun j =>
      let h := mem_dyadic.mp (Fintype.mem_piFinset.mp hps j)
      ⟨h.1, h.2.2⟩
    have hlt : L X ^ b ≤ L X ^ B := Real.rpow_le_rpow_of_exponent_le hL hbB
    have aux : ∀ j, (ps j : ℝ) < q ∧ (ps j : ℝ) < p₀ := fun j =>
      ⟨(hj j).2.trans_lt (hdis.trans hqlo), (hj j).2.trans_lt (hdis.trans_le hlt |>.trans hsep)⟩
    refine ⟨Nat.Coprime.prod_left fun j _ => (Nat.coprime_primes (hj j).1 hqprime).2
      (by exact_mod_cast (aux j).1.ne), Nat.Coprime.mul_left ?_ ?_⟩
    · exact Nat.Coprime.prod_left fun j _ => (Nat.coprime_primes (hj j).1 hp₀).2
        (by exact_mod_cast (aux j).2.ne)
    · exact (Nat.coprime_primes hqprime hp₀).2 (by exact_mod_cast (hqhi.trans_lt hsep).ne)
  have hmax : ∀ ps ∈ S, ∀ q ∈ R, 0 < d ps * q * p₀ ∧ ((d ps * q * p₀ : ℕ) : ℝ) ≤ M := by
    intro ps hps q hq
    have hp j := mem_dyadic.mp (Fintype.mem_piFinset.mp hps j)
    have hq' := mem_logBand.mp hq
    refine ⟨mul_pos (mul_pos (Finset.prod_pos fun j _ => (hp j).1.pos) hq'.1.pos) hp₀.pos, ?_⟩
    have hprod : (d ps : ℝ) ≤ (2 * P) ^ s := by
      unfold d
      push_cast
      simpa using (Finset.prod_le_prod₀ (by intro j _; positivity : ∀ j ∈ (Finset.univ : Finset (Fin s)), 0 ≤ (ps j : ℝ)) (fun j _ => (hp j).2.2))
    push_cast
    dsimp [M]
    gcongr
    · exact hq'.2.2
  have hexpand (n : ℕ) : exampleWeight b B s X P p₀ n =
      ∑ ps ∈ S, ∑ q ∈ R, w ps * μ q * multipleWeight (d ps * q * p₀) n := by
    unfold exampleWeight initialWeight primeDrawWeight weightedAverage logPrimeBandWeight
    rw [singleton_weight hp₀, bandWeight_eq_primeDrawWeight R n hR hRprime,
      primeDrawWeight_one]
    simp only [smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro ps hps
    apply Finset.sum_congr rfl
    intro q hq
    obtain ⟨hcop₁, hcop₂⟩ := hcop ps hps q hq
    have he : d ps * q * p₀ ∣ n ↔ d ps ∣ n ∧ q ∣ n ∧ p₀ ∣ n := by
      constructor
      · intro h
        exact ⟨(dvd_mul_right (d ps) q).trans ((dvd_mul_right _ _).trans h),
          (dvd_mul_left q (d ps)).trans ((dvd_mul_right _ _).trans h),
          (dvd_mul_left _ _).trans h⟩
      · rintro ⟨h₁, h₂, h₃⟩
        exact hcop₂.mul_dvd_of_dvd_of_dvd (hcop₁.mul_dvd_of_dvd_of_dvd h₁ h₂) h₃
    change w ps * multipleWeight (d ps) n * multipleWeight p₀ n *
      (μ q * multipleWeight q n) = _
    simp only [multipleWeight, he]
    by_cases h₁ : d ps ∣ n <;> by_cases h₂ : q ∣ n <;> by_cases h₃ : p₀ ∣ n <;>
      simp [h₁, h₂, h₃, Nat.cast_mul] <;> ring
  have hmass : windowMass (exampleWeight b B s X P p₀) I =
      ∑ ps ∈ S, ∑ q ∈ R, w ps * μ q * windowMass (multipleWeight (d ps * q * p₀)) I := by
    have hplain (W : ℕ → ℝ) : windowMass W I = ∑ n ∈ I.integers, W n.toNat := by
      apply Finset.sum_congr rfl
      intro n hn
      simp [intervalWeight, integer_pos hv hn]
    simp_rw [hplain, hexpand, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro ps _
    exact Finset.sum_comm
  have hconstant (c : ℝ) : ∑ ps ∈ S, ∑ q ∈ R, w ps * μ q * c = c := by
    have hinner (ps : Fin s → ℕ) : ∑ q ∈ R, w ps * μ q * c = w ps * c := by
      rw [← Finset.sum_mul, ← Finset.mul_sum, hμ.2, mul_one]
    simp_rw [hinner, ← Finset.sum_mul, hw₁, one_mul]
  rw [hmass, ← hconstant I.length, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ ps ∈ S, ∑ q ∈ R, w ps * μ q * M := by
      apply Finset.sum_le_sum
      intro ps hps
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q hq => ?_)
      have hnon := mul_nonneg (hw₀ ps hps) (hμ.1 q hq)
      rw [abs_mul, abs_of_nonneg hnon, windowMass_multiple I _ hv]
      exact mul_le_mul_of_nonneg_left ((count_error I _ (hmax ps hps q hq).1 hl).trans
        (hmax ps hps q hq).2) hnon
    _ = M := hconstant M

private theorem constantCorrelation_eq {W : ℕ → ℝ} (hW : ∀ n, 0 ≤ W n)
    (I : ShortInterval) (hv : 0 ≤ I.v) (hl : 0 < I.length) :
    constantCorrelation W I = windowMass W I / I.length := by
  unfold constantCorrelation ShortInterval.average windowMass
  have he : ∀ n ∈ I.integers, zeroExtend (fun _ => 1) n = 1 := by
    intro n hn
    simp [zeroExtend, integer_pos hv hn]
  have hsum : ∑ n ∈ I.integers,
      (intervalWeight W n : ℂ) * (zeroExtend (fun _ => 1) n * conjugate 1) =
      ((∑ n ∈ I.integers, intervalWeight W n : ℝ) : ℂ) := by
    push_cast
    exact Finset.sum_congr rfl fun n hn => by simp [he n hn, conjugate]
  rw [hsum, ← Complex.ofReal_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
  exact div_nonneg (Finset.sum_nonneg fun n _ => by
    unfold intervalWeight
    split
    · exact hW _
    · exact le_rfl) hl.le

private theorem terminal_lower {W : ℕ → ℝ} (hW : ∀ n, 0 ≤ W n)
    {X h : ℝ} (hX : 0 < X) (hh : 0 < h) :
    windowMass W ⟨X + h, X - h⟩ / (2 * X) ≤ terminalIntegral W X h := by
  let Z := Set.Icc X (2 * X)
  let J : ShortInterval := ⟨X, X + h⟩
  let J' : ShortInterval := ⟨X + h, X - h⟩
  let F := fun n : ℤ => Set.Ico ((n : ℝ) - h) (n : ℝ)
  let f := fun n : ℤ => (F n).indicator (fun y => intervalWeight W n / h / y)
  let g := fun n : ℤ => (F n).indicator (fun _ => intervalWeight W n / h / (2 * X))
  have hnW (n : ℤ) : 0 ≤ intervalWeight W n := by
    unfold intervalWeight
    split
    · exact hW _
    · exact le_rfl
  have hmem (n : ℤ) (y : ℝ) : y ∈ F n ↔ n ∈ (⟨y, h⟩ : ShortInterval).integers := by
    rw [mem_integers]
    change (n : ℝ) - h ≤ y ∧ y < n ↔ y < n ∧ (n : ℝ) ≤ y + h
    constructor <;> intro hn <;> exact ⟨by linarith [hn.1, hn.2], by linarith [hn.1, hn.2]⟩
  have hj {y : ℝ} (hy : y ∈ Z) : (⟨y, h⟩ : ShortInterval).integers ⊆ J.integers := by
    intro n hn
    rw [mem_integers] at hn ⊢
    change X < (n : ℝ) ∧ (n : ℝ) ≤ X + (X + h)
    change y < (n : ℝ) ∧ (n : ℝ) ≤ y + h at hn
    exact ⟨hy.1.trans_lt hn.1, by linarith [hy.2, hn.2]⟩
  have hj' : J'.integers ⊆ J.integers := by
    intro n hn
    rw [mem_integers] at hn ⊢
    change X + h < (n : ℝ) ∧ (n : ℝ) ≤ X + h + (X - h) at hn
    change X < (n : ℝ) ∧ (n : ℝ) ≤ X + (X + h)
    exact ⟨by linarith [hn.1], by linarith [hn.2]⟩
  have hsubset {n : ℤ} (hn : n ∈ J'.integers) : F n ⊆ Z := by
    rw [mem_integers] at hn
    change X + h < (n : ℝ) ∧ (n : ℝ) ≤ X + h + (X - h) at hn
    intro y hy
    exact ⟨by linarith [hn.1, hy.1], by linarith [hn.2, hy.2]⟩
  have hif (n : ℤ) : IntegrableOn (f n) Z := by
    apply Integrable.indicator _ measurableSet_Ico
    apply ContinuousOn.integrableOn_Icc
    exact continuousOn_const.div continuous_id.continuousOn
      (fun y hy => (hX.trans_le hy.1).ne')
  have hig (n : ℤ) : IntegrableOn (g n) Z := by
    apply Integrable.indicator _ measurableSet_Ico
    exact continuousOn_const.integrableOn_Icc
  have hright : terminalIntegral W X h = ∫ y in Z, ∑ n ∈ J.integers, f n y := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro y hy
    change constantCorrelation W ⟨y, h⟩ / y = _
    rw [constantCorrelation_eq hW ⟨y, h⟩ (hX.le.trans hy.1) hh]
    simp only [windowMass, Finset.sum_div]
    symm
    refine (Finset.sum_subset (hj hy) (f := fun n => f n y) ?_).symm.trans ?_
    · intro n _ hn
      exact Set.indicator_of_notMem (fun h => hn ((hmem n y).1 h)) _
    · exact Finset.sum_congr rfl fun n hn =>
        Set.indicator_of_mem ((hmem n y).2 hn) _
  have hleft : (∫ y in Z, ∑ n ∈ J'.integers, g n y) = windowMass W J' / (2 * X) := by
    rw [integral_finsetSum _ (fun n _ => hig n), windowMass, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro n hn
    have hvol : volume.real (F n) = h := by
      change volume.real (Set.Ico ((n : ℝ) - h) (n : ℝ)) = h
      rw [Real.volume_real_Ico_of_le (by linarith only [hh])]
      ring
    simp only [g]
    rw [integral_indicator measurableSet_Ico, Measure.restrict_restrict measurableSet_Ico,
      Set.inter_eq_left.mpr (hsubset hn), setIntegral_const, hvol, smul_eq_mul]
    field_simp
  rw [hright, ← hleft]
  apply integral_mono_ae (integrable_finsetSum _ fun n _ => hig n)
    (integrable_finsetSum _ fun n _ => hif n)
  filter_upwards [ae_restrict_mem measurableSet_Icc (μ := volume) (s := Z)] with y hy
  apply (Finset.sum_le_sum (fun n (_ : n ∈ J'.integers) => ?_)).trans
    (Finset.sum_le_sum_of_subset_of_nonneg hj' (fun n _ _ => ?_))
  · by_cases hn : y ∈ F n
    · simpa only [f, g, Set.indicator_of_mem hn] using
        div_le_div_of_nonneg_left (div_nonneg (hnW n) hh.le) (hX.trans_le hy.1) hy.2
    · simp [f, g, Set.indicator_of_notMem hn]
  · exact Set.indicator_nonneg (fun _ _ => div_nonneg (div_nonneg (hnW n) hh.le)
      (hX.le.trans hy.1)) _

private theorem mean_using_prime_estimates (hd : PrimeEstimatesSpec.dyadicPrimesStatement) :
    meanStatement := by
  intro a b B s ha ha' hb hB hs P p₀ hdata
  dsimp only
  let k := (s : ℝ) / 10 + B + secondUpper B
  let D := fun X => (2 : ℝ) ^ s * L X ^ k / X
  have hD : Tendsto D atTop (𝓝 0) := by
    simpa only [D, mul_div_assoc, mul_zero] using
      (tendsto_const_nhds (x := (2 : ℝ) ^ s)).mul (logPower_over_X k)
  have hlength : Tendsto (fun X => exampleLength B X / X) atTop (𝓝 0) :=
    logPower_over_X _
  have hshort : ∀ᶠ X : ℝ in atTop, exampleLength B X ≤ X := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), hlength.eventually_lt_const (by norm_num : (0 : ℝ) < 1)]
      with X hX h
    simpa only [one_mul] using ((div_lt_iff₀ hX).mp h).le
  have hgap := (tendsto_rpow_atTop (show 0 < b - 1 / 10 by linarith)).comp log_tendsto
  have hready : ∀ᶠ X in atTop, 0 < X ∧ exampleLength B X ≤ X ∧
      ∀ I : ShortInterval, 0 ≤ I.v → 0 ≤ I.length →
      |windowMass (exampleWeight b B s X (P X) (p₀ X)) I - I.length| / X ≤ D X := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), log_tendsto.eventually_ge_atTop 1,
      hshort, hdata, hgap.eventually_gt_atTop 2, (availability_using_prime_estimates hd a b B ha ha' hb hB).1]
      with X hX hL hh ⟨hPₗ, hPᵤ, hp⟩ hgap' ⟨hR, _, hν⟩
    refine ⟨hX, hh, fun I hv hl => ?_⟩
    have hL₀ : 0 < L X := by linarith
    obtain ⟨hpp, hpₗ, hpᵤ⟩ := mem_logBand.mp hp
    have hpsep : L X ^ B < (p₀ X : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le hL (by unfold secondLower; linarith)).trans_lt hpₗ
    have hP₀ := (Real.rpow_pos_of_pos hL₀ a).le.trans hPₗ
    have hsep : 2 * P X < L X ^ b := by
      calc
        _ ≤ 2 * L X ^ (1 / 10 : ℝ) := by gcongr
        _ < (L X ^ (b - 1 / 10)) * L X ^ (1 / 10 : ℝ) :=
          mul_lt_mul_of_pos_right hgap' (Real.rpow_pos_of_pos hL₀ _)
        _ = _ := by rw [← Real.rpow_add hL₀]; congr 1; ring
    apply div_le_div_of_nonneg_right _ hX.le
    refine (windowMass_error I hv hl hP₀ hL hsep hpsep hpp hpᵤ hB.le (hν _ hPₗ hPᵤ) hR).trans ?_
    have hpbound : (2 * P X) ^ s ≤ (2 * L X ^ (1 / 10 : ℝ)) ^ s := by gcongr
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpbound
      (Real.rpow_nonneg hL₀.le _)) (Real.rpow_nonneg hL₀.le _)).trans_eq ?_
    rw [mul_pow, ← Real.rpow_mul_natCast hL₀.le]
    dsimp [k]
    rw [mul_assoc, mul_assoc, ← Real.rpow_add hL₀, ← Real.rpow_add hL₀]
    congr 2
    ring
  have herr (I : ℝ → ShortInterval)
      (hI : ∀ᶠ X in atTop, 0 ≤ (I X).v ∧ 0 ≤ (I X).length) :
      Tendsto (fun X => (windowMass (exampleWeight b B s X (P X) (p₀ X)) (I X) -
        (I X).length) / X) atTop (𝓝 0) := by
    apply squeeze_zero_norm' (f := fun X =>
      (windowMass (exampleWeight b B s X (P X) (p₀ X)) (I X) - (I X).length) / X) _ hD
    filter_upwards [hready, hI] with X ⟨hX, _, h⟩ ⟨hv, hl⟩
    simpa only [Real.norm_eq_abs, abs_div, abs_of_pos hX] using h _ hv hl
  have hI₁ : ∀ᶠ X : ℝ in atTop, 0 ≤ X ∧ 0 ≤ X := (eventually_ge_atTop 0).and (eventually_ge_atTop 0)
  have hI₂ : ∀ᶠ X : ℝ in atTop, 0 ≤ X + exampleLength B X ∧ 0 ≤ X - exampleLength B X := by
    filter_upwards [eventually_ge_atTop (0 : ℝ), log_tendsto.eventually_ge_atTop 1, hshort]
      with X hX hL h
    exact ⟨add_nonneg hX (Real.rpow_nonneg (by linarith) _), sub_nonneg.mpr h⟩
  refine ⟨?_, ?_, ?_⟩
  · refine (((herr (fun X => ⟨X, X⟩) hI₁).add (tendsto_const_nhds (x := (1 : ℝ)))).congr'
      ?_).trans_eq (by simp)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
    field_simp
    <;> ring
  · have hscaled := ((herr (fun X => ⟨X + exampleLength B X, X - exampleLength B X⟩) hI₂).sub
      hlength).add (tendsto_const_nhds (x := (1 : ℝ)))
    have hscaled' := hscaled.div_const (2 : ℝ)
    refine (hscaled'.congr' ?_).trans_eq (by simp)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
    field_simp
    <;> ring
  · filter_upwards [eventually_gt_atTop (0 : ℝ), log_tendsto.eventually_ge_atTop 1]
      with X hX hL
    exact terminal_lower (weight_nonneg b B X (P X) s (p₀ X)) hX
      (Real.rpow_pos_of_pos (by linarith) _)

theorem mean : meanStatement := mean_using_prime_estimates PrimeEstimates.dyadicPrimes

private theorem exists_multiple_of_correlation {b B X P : ℝ} {s p : ℕ}
    (hp : p.Prime) {I : ShortInterval} {A : IntegerSequence} (hv : 0 ≤ I.v)
    (h : PositivelyCorrelated (exampleWeight b B s X P p) I A) :
    ∃ n ∈ I.integers, (p : ℤ) ∣ n := by
  by_contra! hn
  have hz : ∀ n ∈ I.integers, intervalWeight (exampleWeight b B s X P p) n = 0 := by
    intro n hin
    have hpos := integer_pos hv hin
    have hnd : ¬ p ∣ n.toNat := fun hd =>
      hn n hin (by simpa [Int.toNat_of_nonneg hpos.le] using Int.natCast_dvd_natCast.mpr hd)
    simp [intervalWeight, hpos, exampleWeight, singleton_weight hp, multipleWeight, hnd]
  have hsum : I.average (fun n => zeroExtend (fun _ => 1) n * conjugate (A n))
      (intervalWeight (exampleWeight b B s X P p)) = 0 := by
    unfold ShortInterval.average
    apply (div_eq_zero_iff).mpr
    left
    exact Finset.sum_eq_zero (fun n hn => by simp [hz n hn])
  rw [PositivelyCorrelated, hsum, norm_zero] at h
  exact (lt_irrefl 0) h

private theorem envelope_le_log (C : ℝ) : ∀ᶠ X : ℝ in atTop, spectralEnvelope C X ≤ L X := by
  have ht : Tendsto (tStar : ℝ → ℝ) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp log_tendsto)
  have her := (isLittleO_rpow_exp_atTop C).bound (by norm_num : (0 : ℝ) < 1)
  have hl := Real.tendsto_log_atTop.comp log_tendsto
  filter_upwards [ht.eventually_ge_atTop 0, hl.eventually_gt_atTop 0,
    log_tendsto.eventually_gt_atTop 0, ht.eventually her] with X ht₀ hl₀ hL₀ he
  have he' : tStar X ^ C ≤ Real.exp (tStar X) := by
    simpa [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg ht₀ C),
      abs_of_pos (Real.exp_pos (tStar X))] using he
  have hcancel : Real.exp (tStar X) = Real.log (L X) := Real.exp_log hl₀
  unfold spectralEnvelope
  exact (Real.exp_le_exp.mpr (he'.trans_eq hcancel)).trans_eq (Real.exp_log hL₀)

theorem scarcity : scarcityStatement := by
  intro b B K C s hb hB hK hC P p₀ hdata
  have hlength : Tendsto (fun X => exampleLength B X / X) atTop (𝓝 0) := logPower_over_X _
  constructor
  · filter_upwards [hdata, eventually_gt_atTop (0 : ℝ), log_tendsto.eventually_ge_atTop 1,
      hlength.eventually_lt_const (by norm_num : (0 : ℝ) < 1)]
      with X hp hX hL hshort
    have hh : exampleLength B X < X := by simpa only [one_mul] using (div_lt_iff₀ hX).mp hshort
    obtain ⟨hprime, _, _⟩ := mem_logBand.mp hp
    intro m I A hdis hloc
    let J : ShortInterval := ⟨0, 2 * K * X⟩
    have hn (i : Fin m) := exists_multiple_of_correlation hprime (hloc i).1 (hloc i).2.2.2
    choose n hn hd using hn
    have hin (i : Fin m) : n i ∈ ({z ∈ J.integers | (p₀ X : ℤ) ∣ z} : Finset ℤ) := by
      refine Finset.mem_filter.mpr ⟨(mem_integers _ _).2 ?_, hd i⟩
      have hi := (mem_integers _ _).1 (hn i)
      exact ⟨(hloc i).1.trans_lt hi.1, by
        change (n i : ℝ) ≤ 0 + 2 * K * X
        have hl := (hloc i).2.2.1.trans (mul_le_mul_of_nonneg_left hh.le hK.le)
        linarith [hi.2, (hloc i).2.1]⟩
    have hinj : Function.Injective n := by
      intro i j he
      by_contra hne
      exact Set.disjoint_left.mp (hdis hne) ((mem_integers _ _).1 (hn i))
        (he ▸ (mem_integers _ _).1 (hn j))
    have hcard := Finset.card_le_card_of_injOn (s := Finset.univ) n (fun i _ => hin i) hinj.injOn
    rw [Finset.card_univ, Fintype.card_fin, countMultiples J _ hprime.pos] at hcard
    have hdp : (0 : ℝ) < p₀ X := by exact_mod_cast hprime.pos
    have hfloor : (J.divide (p₀ X : ℝ)).integers.card = ⌊2 * K * X / (p₀ X : ℝ)⌋.toNat := by
      simp [ShortInterval.integers, ShortInterval.divide, J, Int.card_Ioc]
    rw [hfloor] at hcard
    have hnon : (0 : ℤ) ≤ ⌊2 * K * X / (p₀ X : ℝ)⌋ := Int.floor_nonneg.mpr (by positivity)
    calc
      (m : ℝ) ≤ (⌊2 * K * X / (p₀ X : ℝ)⌋.toNat : ℕ) := by exact_mod_cast hcard
      _ = (⌊2 * K * X / (p₀ X : ℝ)⌋ : ℤ) := by rw [← Int.cast_natCast, Int.toNat_of_nonneg hnon]
      _ ≤ 2 * K * X / (p₀ X : ℝ) := Int.floor_le _
      _ = _ := by ring
  · apply Asymptotics.isLittleO_of_tendsto'
    · filter_upwards [eventually_gt_atTop (0 : ℝ), log_tendsto.eventually_ge_atTop 1] with X hX hL hz
      have hh : 0 < exampleLength B X := Real.rpow_pos_of_pos (by linarith) _
      exact (ne_of_gt (div_pos hX (mul_pos hh (Real.exp_pos _))) hz).elim
    have hvanish : Tendsto (fun X => L X ^ (- (1 : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1)).comp log_tendsto
    apply squeeze_zero_norm' _ hvanish
    filter_upwards [hdata, envelope_le_log C, log_tendsto.eventually_ge_atTop 1,
      eventually_gt_atTop (0 : ℝ)] with X hp henv hL hX
    have hLp : 0 < L X := by linarith
    have hp' := (mem_logBand.mp hp).2.1
    have hpp : (0 : ℝ) < p₀ X := (Real.rpow_pos_of_pos hLp _).trans hp'
    have hh : 0 < exampleLength B X := Real.rpow_pos_of_pos hLp _
    have he : 0 < spectralEnvelope C X := Real.exp_pos _
    have hcancel : X / (p₀ X : ℝ) / (X / (exampleLength B X * spectralEnvelope C X)) =
        (exampleLength B X * spectralEnvelope C X) / (p₀ X : ℝ) := by
      field_simp
    rw [hcancel, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    apply (div_le_iff₀ hpp).2
    calc
      _ ≤ exampleLength B X * L X := mul_le_mul_of_nonneg_left henv hh.le
      _ = L X ^ (- (1 : ℝ)) * L X ^ secondLower B := by
        unfold exampleLength secondLower
        calc
          _ = L X ^ (10 * B + 2) * L X ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = _ := by rw [← Real.rpow_add hLp, ← Real.rpow_add hLp]; congr 1; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hp'.le (Real.rpow_nonneg hLp.le _)


theorem availability : availabilityStatement := availability_using_prime_estimates PrimeEstimates.dyadicPrimes

theorem constant_test : constantTestStatement := by
  intro b B X P s p I hv hl
  let W := exampleWeight b B s X P p
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n hn
    simp
  · intro q hq n hn
    simp
  · refine ⟨hl, (fun _ => 1), (fun _ => 1), (fun _ => 1), ?_, ?_, ?_, ?_⟩
    · refine ⟨fun _ _ => by simp, 0, ?_, ?_⟩
      · intro x hx y hy
        simp
      · simp
    · exact ⟨fun _ => by simp, 1, by norm_num, by norm_num, fun _ => rfl⟩
    · simp only [IsTerminalNilsequence, ite_true]
      exact ⟨1, by simp, by simp, fun _ => rfl⟩
    · intros
      simp [terminalAtomValue]
  · intro A hA
    change ‖I.average (fun n => zeroExtend (fun _ => 1) n * conjugate (A n))
      (intervalWeight W)‖ ≤ constantCorrelation W I
    rw [constantCorrelation_eq (weight_nonneg b B X P s p) I hv hl,
      ShortInterval.average, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hl]
    apply div_le_div_of_nonneg_right _ hl.le
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
    have hn' := integer_pos hv hn
    have hW : 0 ≤ intervalWeight W n := by
      simpa only [intervalWeight, if_pos hn'] using (weight_nonneg b B X P s p n.toNat)
    simp only [zeroExtend, if_pos hn', one_mul, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hW, conjugate, norm_star]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hA n) hW

end

end LocalUniformity.SpBandExample
