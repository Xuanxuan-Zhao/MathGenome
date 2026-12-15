import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineGates
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineMass
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace OrdinaryV89.AffineGates

open AffineCentreSpec AffineGatesSpec

noncomputable section

local notation "μ" => ProfiniteInt.haar

open private sum_extend factorization_primeProduct from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineMass
open private measurable_divisibilityCount from MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineCentre

private theorem measure_divides (e : ℕ) [NeZero e] :
    (μ).real {z | ProfiniteInt.Divides e z} = (e : ℝ)⁻¹ := by
  change (μ {z | ProfiniteInt.residue e z = 0}).toReal = _
  rw [ProfiniteInt.haar_residue_mass]
  simp

private theorem subset_count_mass (P S : Finset Nat.Primes) (hS : S ⊆ P) :
    (μ).real {z | S ⊆ dividingPrimes P z} = ∏ p ∈ S, (p.val : ℝ)⁻¹ := by
  let e := primeProduct S
  have hset : {z | S ⊆ dividingPrimes P z} = {z | ProfiniteInt.Divides (e : ℕ) z} := by
    ext z
    constructor
    · intro hz
      change ProfiniteInt.residue (e : ℕ) z = 0
      rw [← (ProfiniteInt.crt (e : ℕ)).injective.eq_iff, map_zero, funext_iff]
      simp only [Pi.zero_apply]
      intro p
      rw [ProfiniteInt.crt_apply, ProfiniteInt.residue_primePower]
      let q := ProfiniteInt.primeIndex p
      have hq : q ∈ S := (AffineCentre.prime_dvd_primeProduct q S).mp
        (Nat.dvd_of_mem_primeFactors p.property)
      have hf : (e : ℕ).factorization p.val = 1 := by
        change (primeProduct S : ℕ).factorization q.val = 1
        rw [factorization_primeProduct, ite_eq_left hq]
      have hlocal := (AffineCentreSpec.valuation_ge_one_iff_local q z).mp
        ((Finset.mem_filter.mp (hz hq)).2)
      change LocalUniformity.Compatible.residue q.val ((e : ℕ).factorization p.val) (z q) = 0
      rwa [hf]
    · intro hz p hp
      let : NeZero p.val := ⟨p.property.ne_zero⟩
      apply (AffineCentre.mem_dividingPrimes P z p).mpr
      refine ⟨hS hp, ?_⟩
      have hred := ProfiniteInt.residue_compatible p.val (e : ℕ)
        ((AffineCentre.prime_dvd_primeProduct p S).mpr hp) z
      change ProfiniteInt.residue (e : ℕ) z = 0 at hz
      rw [hz, map_zero] at hred
      exact hred.symm
  rw [hset, measure_divides]
  simp [e, primeProduct, Nat.cast_prod, Finset.prod_inv_distrib]

private theorem subset_sum_le_pow (P : Finset Nat.Primes) (n : ℕ) :
    ∑ S ∈ P.powersetCard n, ∏ p ∈ S, (p.val : ℝ)⁻¹ ≤
      reciprocalSum P ^ n / (n.factorial : ℝ) := by
  classical
  let w (p : Nat.Primes) : ℝ := (p.val : ℝ)⁻¹
  change (∑ S ∈ P.powersetCard n, ∏ p ∈ S, w p) ≤ _
  have hw (p : Nat.Primes) : 0 ≤ w p := by dsimp [w]; positivity
  induction n with
  | zero => simp
  | succ n ih =>
    have hσ : 0 ≤ reciprocalSum P := Finset.sum_nonneg fun p _ => hw p
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hstep : (n + 1 : ℝ) * (∑ S ∈ P.powersetCard (n + 1), ∏ p ∈ S, w p) ≤
        (reciprocalSum P ^ n / (n.factorial : ℝ)) * reciprocalSum P := by
      rw [← sum_extend]
      calc
        _ ≤ ∑ S ∈ P.powersetCard n, (∏ p ∈ S, w p) * reciprocalSum P := by
          apply Finset.sum_le_sum
          intro S _
          apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg fun p _ => hw p)
          exact Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun p _ _ => hw p)
        _ ≤ _ := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right ih hσ
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ, mul_comm (n + 1 : ℝ),
      ← div_div]
    apply (le_div_iff₀ hn).mpr
    simpa only [mul_comm _ (n + 1 : ℝ), div_mul_eq_mul_div] using hstep

theorem upperTail : upperTailStatement := by
  classical
  intro P n
  let A (S : Finset Nat.Primes) : Set ProfiniteInt := {z | S ⊆ dividingPrimes P z}
  have hsub : {z | n ≤ divisibilityCount P z} ⊆ ⋃ S ∈ P.powersetCard n, A S := by
    intro z hz
    obtain ⟨S, hS, hc⟩ := Finset.exists_subset_card_eq hz
    refine Set.mem_iUnion₂.mpr ⟨S, Finset.mem_powersetCard.mpr ⟨?_, hc⟩, hS⟩
    exact hS.trans (Finset.filter_subset _ _)
  calc
    countTail P n ≤ (μ).real (⋃ S ∈ P.powersetCard n, A S) := measureReal_mono hsub (measure_ne_top μ _)
    _ ≤ ∑ S ∈ P.powersetCard n, (μ).real (A S) := measureReal_biUnion_finset_le _ _
    _ = ∑ S ∈ P.powersetCard n, ∏ p ∈ S, (p.val : ℝ)⁻¹ :=
      Finset.sum_congr rfl fun S hS => subset_count_mass P S (Finset.mem_powersetCard.mp hS).1
    _ ≤ _ := subset_sum_le_pow P n

private theorem length_tendsto : Tendsto productLength atTop atTop :=
  tendsto_nat_floor_atTop.comp Real.tendsto_log_atTop

theorem relativeTail : relativeTailStatement := by
  intro lam c hlam hc j _
  refine ⟨2 * (lam + 1) ^ j / c, by positivity, ?_⟩
  have hnear := (Metric.tendsto_nhds.mp (AffineMass.reciprocalLimit lam (by linarith))) 1
    (by norm_num)
  filter_upwards [hnear, length_tendsto.eventually_ge_atTop 1,
    Real.tendsto_log_atTop.eventually_ge_atTop 0] with Y hnear hK hlog
  intro T hT
  dsimp only at hT ⊢
  let P := primeWindow lam Y
  let K := productLength Y
  let σ := reciprocalSum P
  let m := reciprocalMass (divisorSet P K T)
  change countTail P (K + j) / m ≤ 2 * (lam + 1) ^ j / c * ((K : ℝ) ^ 2 / (K : ℝ) ^ j)
  obtain ⟨_, hm, hmass⟩ := hT
  change c * σ ^ K / ((K.factorial : ℝ) * K * Real.log Y) ≤ m at hmass
  have hclose : |σ - lam| < 1 := by simpa [σ, P, Real.dist_eq] using hnear
  have hσ : 0 < σ := by linarith [(abs_lt.mp hclose).1]
  have hσ' : σ ≤ lam + 1 := by linarith [(abs_lt.mp hclose).2]
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hpK : (0 : ℝ) < K := by linarith
  have hlog' : (K : ℝ) ≤ Real.log Y := Nat.floor_le hlog
  have hpLog : 0 < Real.log Y := hpK.trans_le hlog'
  have hlog2 : Real.log Y ≤ 2 * (K : ℝ) := by
    have hh : Real.log Y < (K : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  have hfac : (K.factorial : ℝ) * (K : ℝ) ^ j ≤ ((K + j).factorial : ℝ) := by
    have hh := Nat.factorial_mul_pow_sub_le_factorial (Nat.le_add_right K j)
    rw [Nat.add_sub_cancel_left] at hh
    exact_mod_cast hh
  calc
    _ ≤ (σ ^ (K + j) / ((K + j).factorial : ℝ)) / m :=
      div_le_div_of_nonneg_right (upperTail P _) hm.le
    _ = σ ^ (K + j) / (((K + j).factorial : ℝ) * m) := by rw [div_div]
    _ ≤ σ ^ (K + j) / (((K.factorial : ℝ) * (K : ℝ) ^ j) *
            (c * σ ^ K / ((K.factorial : ℝ) * K * Real.log Y))) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact mul_le_mul hfac hmass (by positivity) (by positivity)
    _ = σ ^ j / c * ((K : ℝ) * Real.log Y / (K : ℝ) ^ j) := by
      rw [pow_add]
      field_simp
    _ ≤ _ := by
      rw [show 2 * (lam + 1) ^ j / c * ((K : ℝ) ^ 2 / (K : ℝ) ^ j) =
        (lam + 1) ^ j / c * ((K : ℝ) * (2 * (K : ℝ)) / (K : ℝ) ^ j) by ring]
      gcongr

private theorem dividingPrimes_mul (P S : Finset Nat.Primes) (hS : S ⊆ P)
    (z : ProfiniteInt) :
    dividingPrimes P (ApDivisionSpec.multiply (primeProduct S : ℕ) z) =
      S ∪ dividingPrimes P z := by
  classical
  ext p
  let : NeZero p.val := ⟨p.property.ne_zero⟩
  rw [AffineCentre.mem_dividingPrimes, Finset.mem_union, AffineCentre.mem_dividingPrimes]
  unfold ApDivisionSpec.multiply ProfiniteInt.Divides
  rw [map_mul, map_natCast, mul_eq_zero, ZMod.natCast_eq_zero_iff,
    AffineCentre.prime_dvd_primeProduct]
  constructor
  · rintro ⟨h, h' | h'⟩
    · exact Or.inl h'
    · exact Or.inr ⟨h, h'⟩
  · rintro (h | ⟨h, hz⟩)
    · exact ⟨hS h, Or.inl h⟩
    · exact ⟨h, Or.inr hz⟩

private theorem lowCount_after_mul (lam Y : ℝ) (hY : 0 < Y)
    (S : Finset Nat.Primes) (hS : S ⊆ primeWindow lam Y) :
    (μ).real {z | divisibilityCount (primeWindow lam Y)
        (ApDivisionSpec.multiply (primeProduct S : ℕ) z) < S.card + 4} ≤
      (μ).real {z | divisibilityCount (primeWindow lam Y) z < 4} + (S.card : ℝ) / Y := by
  classical
  let P := primeWindow lam Y
  let D (p : Nat.Primes) : Set ProfiniteInt :=
    letI : NeZero p.val := ⟨p.property.ne_zero⟩
    {z | ProfiniteInt.Divides p.val z}
  let A : Set ProfiniteInt := {z | divisibilityCount P z < 4}
  let B := ⋃ p ∈ S, D p
  have hsub : {z | divisibilityCount P (ApDivisionSpec.multiply (primeProduct S : ℕ) z) <
      S.card + 4} ⊆ A ∪ B := by
    intro z hz
    by_cases hb : z ∈ B
    · exact Or.inr hb
    · left
      have hd : Disjoint S (dividingPrimes P z) := by
        apply Finset.disjoint_left.mpr
        intro p hp hdiv
        exact hb (Set.mem_iUnion₂.mpr ⟨p, hp, ((AffineCentre.mem_dividingPrimes P z p).mp hdiv).2⟩)
      change (dividingPrimes P (ApDivisionSpec.multiply (primeProduct S : ℕ) z)).card <
        S.card + 4 at hz
      rw [dividingPrimes_mul P S hS, Finset.card_union_of_disjoint hd] at hz
      exact Nat.lt_of_add_lt_add_left hz
  have hB : (μ).real B ≤ (S.card : ℝ) / Y := by
    calc
      _ ≤ ∑ p ∈ S, (μ).real (D p) := measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _p ∈ S, Y⁻¹ := by
        apply Finset.sum_le_sum
        intro p hp
        let : NeZero p.val := ⟨p.property.ne_zero⟩
        change (μ).real {z | ProfiniteInt.Divides p.val z} ≤ _
        rw [measure_divides]
        exact inv_anti₀ hY ((AffineCentre.mem_primeWindow lam Y p).mp (hS hp)).1.le
      _ = _ := by simp [div_eq_mul_inv]
  exact (measureReal_mono hsub (measure_ne_top μ _)).trans ((measureReal_union_le A B).trans (add_le_add_right hB _))

private theorem preimage_mass (e : ℕ+) (B : Set ProfiniteInt) (hB : MeasurableSet B)
    (hsub : B ⊆ ApDivisionSpec.zeroClass (e : ℕ)) :
    (μ).real (ApDivisionSpec.multiply (e : ℕ) ⁻¹' B) = (e.val : ℝ) * (μ).real B := by
  simp only [measureReal_def]
  rw [← Measure.map_apply (ApDivision.image (e : ℕ)).1.measurable hB,
    ApDivision.pushforward, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hB,
    Set.inter_eq_left.mpr hsub, ENNReal.toReal_mul, ENNReal.toReal_natCast]

private theorem lowCount_contribution (lam Y T : ℝ) (hY : 0 < Y) (e : ℕ+)
    (he : e ∈ divisorSet (primeWindow lam Y) (productLength Y) T) :
    let P := primeWindow lam Y
    let K := productLength Y
    let E := divisorSet P K T
    let B := {z | e ∈ eligibleDivisors E P (cutoffCount lam) z} ∩
      {z | divisibilityCount P z < K + 4}
    (μ).real B ≤ ((μ).real {z | divisibilityCount P z < 4} + (K : ℝ) / Y) / (e.val : ℝ) := by
  classical
  dsimp only
  let P := primeWindow lam Y
  let K := productLength Y
  let E := divisorSet P K T
  let B := {z | e ∈ eligibleDivisors E P (cutoffCount lam) z} ∩
    {z | divisibilityCount P z < K + 4}
  change (μ).real B ≤ _
  have hB : MeasurableSet B := ((AffineMass.eligibility P K (cutoffCount lam) T).1 e).inter
    (measurableSet_lt (measurable_divisibilityCount P) measurable_const)
  have hsub : B ⊆ ApDivisionSpec.zeroClass (e : ℕ) := by
    intro z hz
    have hez : e ∈ eligibleDivisors E P (cutoffCount lam) z := hz.1
    exact (Finset.mem_filter.mp hez).2.1
  have hpos : (0 : ℝ) < e.val := by exact_mod_cast e.pos
  apply (le_div_iff₀ hpos).mpr
  rw [mul_comm, ← preimage_mass e B hB hsub]
  obtain ⟨_, S, hS, hK, heq⟩ := (AffineCentre.mem_divisorSet P K T e).mp he
  have hlow := lowCount_after_mul lam Y hY S hS
  change primeProduct S = e at heq
  rw [hK, heq] at hlow
  exact (measureReal_mono (fun z hz => hz.2)).trans hlow

theorem lowCountMass : lowCountMassStatement := by
  classical
  intro lam Y T hY
  dsimp only
  intro hm
  let P := primeWindow lam Y
  let K := productLength Y
  let b := cutoffCount lam
  let E := divisorSet P K T
  let L : Set ProfiniteInt := {z | divisibilityCount P z < K + 4}
  let A (e : ℕ+) : Set ProfiniteInt := {z | e ∈ eligibleDivisors E P b z}
  let C := (μ).real {z | divisibilityCount P z < 4} + (K : ℝ) / Y
  change (∫ z in L, centreWeight E P b z ∂μ) ≤ C
  have hA (e : ℕ+) : MeasurableSet (A e) := (AffineMass.eligibility P K b T).1 e
  have hformula (z : ProfiniteInt) : centreWeight E P b z =
      (∑ e ∈ E, (A e).indicator 1 z) / reciprocalMass E := by
    unfold centreWeight eligibleCount
    congr 1
    simp only [eligibleDivisors, Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro e he
    by_cases ha : z ∈ A e
    · have hez : e ∈ eligibleDivisors E P b z := ha
      have hc := (Finset.mem_filter.mp hez).2
      simp [hc, Set.indicator_of_mem ha]
    · have hc : ¬ (letI : NeZero (e : ℕ) := ⟨e.ne_zero⟩
          ProfiniteInt.Divides (e : ℕ) z ∧
            (cutoff P b).toFun (CodingWeightSpec.quotient e z) = 1) :=
        fun h => ha (Finset.mem_filter.mpr ⟨he, h⟩)
      simp [hc, Set.indicator_of_notMem ha]
  simp_rw [hformula]
  have hAi (e : ℕ+) : Integrable ((A e).indicator (1 : ProfiniteInt → ℝ)) ((μ).restrict L) := by
    simpa only [Pi.one_def] using (integrable_const (1 : ℝ)).indicator (hA e)
  rw [integral_div, integral_finsetSum E (fun e _ => hAi e)]
  have hmeasure (e : ℕ+) : (∫ z in L, (A e).indicator (1 : ProfiniteInt → ℝ) z ∂μ) = (μ).real (A e ∩ L) := by
    rw [integral_indicator_one (hA e), measureReal_restrict_apply (hA e)]
  simp_rw [hmeasure]
  apply (div_le_iff₀ hm).mpr
  calc
    _ ≤ ∑ e ∈ E, C / (e.val : ℝ) :=
      Finset.sum_le_sum fun e he => lowCount_contribution lam Y T hY e he
    _ = C * reciprocalMass E := by simp [reciprocalMass, Finset.mul_sum, div_eq_mul_inv]

open private count_memLp from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineMass

private theorem tail_le_mean (P : Finset Nat.Primes) (n : ℕ) (hn : 0 < n) :
    countTail P n ≤ reciprocalSum P / (n : ℝ) := by
  have h := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all μ (fun z => Nat.cast_nonneg (α := ℝ) (divisibilityCount P z)))
    ((count_memLp P).integrable (by norm_num)) (n : ℝ)
  rw [(AffineMass.countMoments P).1] at h
  apply (le_div_iff₀ (by exact_mod_cast hn : (0 : ℝ) < n)).mpr
  simpa only [mul_comm, Nat.cast_le, countTail] using h

private theorem highCountMass_le (P : Finset Nat.Primes) (K b : ℕ) (T : ℝ)
    (hm : 0 < reciprocalMass (divisorSet P K T)) :
    let E := divisorSet P K T
    (∫ z in {z | K + 4 ≤ divisibilityCount P z ∧ 0 < eligibleCount E P b z},
      centreWeight E P b z / (eligibleCount E P b z : ℝ) ∂μ) ≤
        countTail P (K + 4) / reciprocalMass E := by
  classical
  let E := divisorSet P K T
  let H : Set ProfiniteInt := {z | K + 4 ≤ divisibilityCount P z ∧ 0 < eligibleCount E P b z}
  change (∫ z in H, centreWeight E P b z / (eligibleCount E P b z : ℝ) ∂μ) ≤ _
  have heq : {z | 0 < eligibleCount E P b z} =
      ⋃ e ∈ E, {z | e ∈ eligibleDivisors E P b z} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, eligibleCount, Finset.card_pos,
      Finset.Nonempty]
    exact ⟨fun ⟨e, he⟩ => ⟨e, (Finset.mem_filter.mp he).1, he⟩,
      fun ⟨e, _, he⟩ => ⟨e, he⟩⟩
  have hH : MeasurableSet H := by
    refine (measurableSet_le measurable_const (measurable_divisibilityCount P)).inter ?_
    change MeasurableSet {z | 0 < eligibleCount E P b z}
    rw [heq]
    exact Finset.measurableSet_biUnion E (fun e _ => (AffineMass.eligibility P K b T).1 e)
  calc
    _ = ∫ _z in H, (reciprocalMass E)⁻¹ ∂μ := by
      apply integral_congr_ae
      have hmem : ∀ᵐ z ∂((μ).restrict H), z ∈ H := ae_restrict_mem hH
      filter_upwards [hmem] with z hz
      have hn : (eligibleCount E P b z : ℝ) ≠ 0 := by
        exact_mod_cast Nat.ne_of_gt hz.2
      unfold centreWeight
      rw [div_div, mul_comm, ← div_div, div_self hn, one_div]
    _ = (μ).real H / reciprocalMass E := by simp [div_eq_mul_inv, mul_comm]
    _ ≤ _ := div_le_div_of_nonneg_right
      (measureReal_mono (fun _ hz => hz.1) (measure_ne_top μ _)) hm.le

private theorem choose_bound (K b : ℕ) (hK : 1 ≤ K) :
    ((K + b).choose K : ℝ) ≤ (1 + (b : ℝ)) ^ b * (K : ℝ) ^ b := by
  have hk : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hchoose : (K + b).choose K ≤ (K + b) ^ b := by
    rw [show (K + b).choose K = (K + b).choose b by
      simpa using (Nat.choose_symm (Nat.le_add_right K b)).symm]
    exact Nat.choose_le_pow _ _
  calc
    _ ≤ ((K : ℝ) + (b : ℝ)) ^ b := by exact_mod_cast hchoose
    _ ≤ ((1 + (b : ℝ)) * (K : ℝ)) ^ b := by
      apply pow_le_pow_left₀ (by positivity) _ _
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) b) (sub_nonneg.mpr hk)]
    _ = _ := by rw [mul_pow]

private theorem overhead_eventually (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ Y in atTop, (productLength Y : ℝ) / Y ≤ ε := by
  have h := (Real.isLittleO_pow_log_id_atTop (n := 1)).def hε
  filter_upwards [h, eventually_ge_atTop (2 : ℝ)] with Y hY h2
  have hp : 0 < Y := by linarith
  have hlog := Real.log_nonneg (show 1 ≤ Y by linarith)
  apply (div_le_iff₀ hp).mpr
  calc
    _ ≤ Real.log Y := Nat.floor_le hlog
    _ ≤ _ := by
      simpa [Real.norm_eq_abs, abs_of_nonneg hlog, abs_of_pos hp] using hY

theorem countingEstimates : countingEstimatesStatement := by
  intro η hη hη'
  obtain ⟨L, hL, htail⟩ := AffineMass.twoTails η hη hη'
  refine ⟨L, hL, ?_⟩
  intro lam hlam c hc ε hε
  let b := cutoffCount lam
  let h := extraCount lam
  let D : ℝ := (1 + (b : ℝ)) ^ b
  have hlam' : 10 < lam := hL.trans_le hlam
  have hh : 0 < h := by unfold h extraCount; omega
  have hD : 0 ≤ D := by dsimp [D]; positivity
  obtain ⟨C₁, hC₁, h₁⟩ := relativeTail lam c hlam' hc h hh
  obtain ⟨C₂, hC₂, h₂⟩ := relativeTail lam c hlam' hc 4 (by decide)
  have hnear := (Metric.tendsto_nhds.mp (AffineMass.reciprocalLimit lam (by linarith))) 1
    (by norm_num)
  have hcast : Tendsto (fun Y => (productLength Y : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp length_tendsto
  filter_upwards [h₁, h₂, htail lam hlam, hnear, length_tendsto.eventually_ge_atTop 1,
      hcast.eventually_ge_atTop ((lam + 1) / ε),
      hcast.eventually_ge_atTop (D * C₁ / ε),
      hcast.eventually_ge_atTop (C₂ / ε), overhead_eventually ε hε,
      eventually_ge_atTop (1 : ℝ)] with Y h₁ h₂ ht hnear hK hA₀ hB₀ hC₀ hE hY
  intro T hT
  let P := primeWindow lam Y
  let K := productLength Y
  let E := divisorSet P K T
  let m := reciprocalMass E
  have hm : 0 < m := hT.2.1
  have hk : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hkpos : (0 : ℝ) < K := by linarith
  have hkk : (K : ℝ) ≤ (K : ℝ) ^ 2 := by nlinarith
  have hσ : reciprocalSum P ≤ lam + 1 := by
    have hh' : |reciprocalSum P - lam| < 1 := by simpa [P, Real.dist_eq] using hnear
    linarith [(abs_lt.mp hh').2]
  have hA : lam + 1 ≤ (K : ℝ) * ε := (div_le_iff₀ hε).mp hA₀
  have hB : D * C₁ ≤ (K : ℝ) * ε := (div_le_iff₀ hε).mp hB₀
  have hC : C₂ ≤ (K : ℝ) * ε := (div_le_iff₀ hε).mp hC₀
  have hn : (0 : ℝ) ≤ countTail P (K + h) := measureReal_nonneg
  have hprob : countTail P (K + h) ≤ ε := by
    apply (tail_le_mean P (K + h) (by omega)).trans
    apply (div_le_iff₀ (by positivity)).mpr
    calc
      reciprocalSum P ≤ lam + 1 := hσ
      _ ≤ (K : ℝ) * ε := hA
      _ ≤ _ := by push_cast; nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) h) hε.le]
  have hratio₁ : countTail P (K + h) / m ≤ C₁ * ((K : ℝ)^2 / (K : ℝ)^h) := h₁ T hT
  have hratio₂ : countTail P (K + 4) / m ≤ C₂ * ((K : ℝ)^2 / (K : ℝ)^4) := h₂ T hT
  refine ⟨?_, ?_, ?_⟩
  · change max 1 (((K + b).choose K : ℝ) / m) * countTail P (K + h) ≤ ε
    rw [max_mul_of_nonneg _ _ hn, one_mul, max_le_iff]
    refine ⟨hprob, ?_⟩
    calc
      _ = ((K + b).choose K : ℝ) * (countTail P (K + h) / m) := by ring
      _ ≤ (D * (K : ℝ) ^ b) * (C₁ * ((K : ℝ) ^ 2 / (K : ℝ) ^ h)) :=
        mul_le_mul (choose_bound K b hK) hratio₁ (div_nonneg hn hm.le) (by positivity)
      _ = D * C₁ / (K : ℝ) ^ 2 := by
        dsimp only [h, extraCount]
        change _ * (C₁ * ((K : ℝ) ^ 2 / (K : ℝ) ^ (b + 4))) = _
        rw [pow_add]
        field_simp
      _ ≤ ε := (div_le_iff₀ (by positivity)).mpr
        (hB.trans (by simpa [mul_comm] using mul_le_mul_of_nonneg_right hkk hε.le))
  · apply (highCountMass_le P K b T hm).trans (hratio₂.trans ?_)
    rw [show C₂ * ((K : ℝ) ^ 2 / (K : ℝ) ^ 4) = C₂ / (K : ℝ) ^ 2 by
      field_simp]
    exact (div_le_iff₀ (by positivity)).mpr
      (hC.trans (by simpa [mul_comm] using mul_le_mul_of_nonneg_right hkk hε.le))
  · exact (lowCountMass lam Y T (by linarith) hm).trans
      (add_le_add (le_of_lt (lt_of_le_of_lt (le_add_of_nonneg_right measureReal_nonneg) ht.1)) hE)

end

end OrdinaryV89.AffineGates
