import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.OpeningPair
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Chowla
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ResidueSampling
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Recovery
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ZeroBackground
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory
open scoped Topology ENNReal

namespace ComplexShiftLimits.OpeningPair

open ShiftSpec ResidueSpec OpeningPairSpec
open ChowlaSpec (liouvilleValue SignSample signSampleLaw)

noncomputable section
set_option synthInstance.maxSize 1000

abbrev amplifiedLiouville := OpeningPairSpec.amplifiedLiouville

private theorem liouville_mul (m n : Positive) :
    liouvilleValue (m * n) = liouvilleValue m * liouvilleValue n := by
  simp [liouvilleValue, ArithmeticFunction.liouville_apply_mul]

private theorem norm_liouville (n : Positive) : ‖liouvilleValue n‖ = 1 := by
  simp [liouvilleValue, ArithmeticFunction.liouville_apply n.ne_zero]

private theorem at_prime {n : Positive} (hn : n.val.Prime) :
    liouvilleValue n = -1 := by
  simp [liouvilleValue, ArithmeticFunction.liouville_apply n.ne_zero,
    ArithmeticFunction.cardFactors, Nat.primeFactorsList_prime hn]

private theorem norm_amplified (n : Positive) :
    ‖amplifiedLiouville n‖ = (max 1 (n.val.factorization 2) : ℕ) := by
  simp [OpeningPairSpec.amplifiedLiouville, norm_liouville]

theorem arithmetic : arithmeticStatement := by
  have hl₂ : liouvilleValue 2 = -1 := at_prime (n := 2) (by norm_num)
  have hl₄ : liouvilleValue 4 = 1 := by
    have h := liouville_mul 2 2
    change liouvilleValue 4 = _ at h
    rw [hl₂] at h
    simpa using h
  have hg₂ : amplifiedLiouville 2 = -1 := by
    change (↑(max 1 ((2 : ℕ).factorization 2)) : ℂ) * liouvilleValue 2 = -1
    norm_num [Nat.Prime.factorization_self Nat.prime_two, hl₂]
  have hg₄ : amplifiedLiouville 4 = 2 := by
    have he : (4 : ℕ).factorization 2 = 2 := by
      simpa using (Nat.factorization_pow_self (n := 2) Nat.prime_two)
    change (↑(max 1 ((4 : ℕ).factorization 2)) : ℂ) * liouvilleValue 4 = 2
    norm_num [he, hl₄]
  refine ⟨liouville_mul, ?_, ?_, hg₄, by
    change amplifiedLiouville 4 ≠ amplifiedLiouville 2 ^ 2
    rw [hg₄, hg₂]
    norm_num, ?_⟩
  · intro m n h
    have hz (a : ℕ) (ha : ¬ 2 ∣ a) : a.factorization 2 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd ha
    have hcop : ¬ 2 ∣ m.val ∨ ¬ 2 ∣ n.val := by
      by_contra! hd
      have hh := Nat.dvd_gcd hd.1 hd.2
      rw [h.gcd_eq_one] at hh
      norm_num at hh
    unfold OpeningPairSpec.amplifiedLiouville
    rw [liouville_mul]
    change (↑(max 1 ((m.val * n.val).factorization 2)) : ℂ) * _ = _
    rw [Nat.factorization_mul_apply_of_coprime h]
    rcases hcop with hm | hn
    · simp [hz m.val hm, mul_left_comm]
    · simp [hz n.val hn, mul_assoc]
  · intro n hn
    rw [at_prime hn]
    have hh : n.val.factorization 2 ≤ 1 := by
      rw [hn.factorization]
      by_cases he : n.val = 2 <;> simp [he]
    simp [OpeningPairSpec.amplifiedLiouville, max_eq_left hh, at_prime hn]
  · intro R
    obtain ⟨k, hk⟩ := exists_nat_gt R
    let n : Positive := ⟨2 ^ k, by positivity⟩
    refine ⟨n, ?_⟩
    rw [norm_amplified]
    change R < (max 1 ((2 ^ k : ℕ).factorization 2) : ℕ)
    rw [Nat.factorization_pow_self Nat.prime_two]
    exact hk.trans_le (by exact_mod_cast le_max_right 1 k)


open private sign_limit empiricalSignLaw signed_liouville from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Chowla
open ShiftLimits.SignHarmonicsSpec (liouvillePhase)
open ShiftLimits.ProcessSpec (shiftedRow finiteProjection finiteMarginal)

private theorem map_comp {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] (P : ProbabilityMeasure A) {f : A → B} {g : B → C}
    (hf : Measurable f) (hg : Measurable g) :
    (P.map f).map g = P.map (g ∘ f) := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  exact Measure.map_map hg hf

private def readValuation (m : ℤ) : ℕ :=
  extend (fun n => n.val.factorization 2) m

private abbrev Readings (r : ℕ) := (Path ℂ × ProfiniteInt) ×
  ((Fin r → ℕ) × (Fin 0 → Circle))

private def reverseSample (x : SignSample) : Path ℂ × ProfiniteInt :=
  (fun h => (x.2 h : ℂ), x.1)

private theorem continuous_reverseSample : Continuous reverseSample :=
  (continuous_pi fun h =>
    (show Continuous (fun u : Circle => (u : ℂ)) from continuous_subtype_val).comp
      ((continuous_apply h).comp continuous_snd)).prodMk continuous_fst

private def sample (n : ℕ) : SignSample :=
  ((n : ProfiniteInt), shiftedRow liouvillePhase.circleExtend n)

private def actualReadings {r : ℕ} (h : Fin r → ℤ) (n : ℕ) : Readings r :=
  (reverseSample (sample n), (fun i => readValuation ((n : ℤ) + h i), Fin.elim0))

private def modelReadings {r : ℕ} (h : Fin r → ℤ) (x : SignSample) : Readings r :=
  (reverseSample x, (fun i => valuation twoPrime (translate (h i) x.1), Fin.elim0))

private theorem measurable_modelReadings {r : ℕ} (h : Fin r → ℤ) :
    Measurable (modelReadings h) := by
  refine continuous_reverseSample.measurable.prodMk ?_
  refine (measurable_pi_iff.mpr fun i => ?_).prodMk measurable_const
  exact (measurableValuation twoPrime).comp
    ((continuous_id.add continuous_const).measurable.comp measurable_fst)

private theorem readings_limit {r : ℕ} (h : Fin r → ℤ) (N : ℕ → Positive)
    (hN : Tendsto N atTop atTop) :
    Tendsto (fun j => (uniformPrefix (N j)).map (actualReadings h)) atTop
      (𝓝 (signSampleLaw.map (modelReadings h))) := by
  have hswap := continuous_reverseSample
  have hout := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (sign_limit.comp hN) hswap
  have he (j : ℕ) : (empiricalSignLaw (N j)).map reverseSample =
      (uniformPrefix (N j)).map (reverseSample ∘ sample) :=
    map_comp _ (measurable_of_countable _) hswap.measurable
  change Tendsto (fun j => (empiricalSignLaw (N j)).map reverseSample) atTop
    (𝓝 (signSampleLaw.map reverseSample)) at hout
  simp_rw [he] at hout
  have hh := ResidueSampling.adjoinObservations (A := Path ℂ) N
    (fun _ n => (reverseSample (sample n)).1) (signSampleLaw.map reverseSample)
    (fun _ : Fin r => twoPrime) h (fun i : Fin 0 => Fin.elim0 i) (fun i => Fin.elim0 i)
    (tendsto_PNat_val_atTop_atTop.comp hN) hout
  let addVal (x : Path ℂ × ProfiniteInt) : Readings r :=
    (x, (fun i => valuation twoPrime (translate (h i) x.2), Fin.elim0))
  have hadd : Measurable addVal := measurable_id.prodMk
    ((measurable_pi_iff.mpr fun i =>
      (measurableValuation twoPrime).comp
        ((continuous_id.add continuous_const).measurable.comp measurable_snd)).prodMk
      measurable_const)
  have hm : (signSampleLaw.map reverseSample).map addVal = signSampleLaw.map (modelReadings h) :=
    map_comp _ hswap.measurable hadd
  rw [← hm]
  have he₁ (j : ℕ) : (uniformPrefix (N j)).map (actualReadings h) =
      (uniformPrefix (N j)).map (fun n =>
        (((reverseSample (sample n)).1, (n : ProfiniteInt)),
          (fun i : Fin r => extend (fun m => m.val.factorization twoPrime.val) ((n : ℤ) + h i)),
          (fun i : Fin 0 => Fin.elim0 i))) := rfl
  have he₂ : addVal =
      (fun x : Path ℂ × ProfiniteInt =>
        (x, ((fun i : Fin r => valuation twoPrime (translate (h i) x.2)),
          (fun i : Fin 0 => localCharacter (Fin.elim0 i) (translate (Fin.elim0 i) x.2))))) := by
    funext x
    exact Prod.ext rfl (Prod.ext rfl (Subsingleton.elim _ _))
  rw [he₂]
  simp_rw [he₁]
  convert hh using 1
  funext j
  congr 1
  funext n
  exact Prod.ext rfl (Prod.ext rfl (Subsingleton.elim _ _))

private theorem actual_pair (m : ℤ) :
    extend (fun n => (liouvilleValue n, amplifiedLiouville n)) m =
      ((liouvillePhase.circleExtend m : ℂ),
        (max 1 (readValuation m) : ℕ) * (liouvillePhase.circleExtend m : ℂ)) := by
  rw [signed_liouville]
  by_cases hm : 0 < m
  · simp [readValuation, ShiftSpec.extend, hm, amplifiedLiouville, OpeningPairSpec.amplifiedLiouville]
  · simp [readValuation, ShiftSpec.extend, hm]
    rfl

private theorem measurable_observation : Measurable observation := by
  refine measurable_pi_iff.mpr fun h => ?_
  have hs : Measurable (fun x : SignSample => (x.2 h : ℂ)) :=
    (show Continuous (fun u : Circle => (u : ℂ)) from continuous_subtype_val).measurable.comp ((measurable_pi_apply h).comp measurable_snd)
  have hv : Measurable (fun x : SignSample => valuation twoPrime (translate h x.1)) :=
    (measurableValuation twoPrime).comp
      ((continuous_id.add continuous_const).measurable.comp measurable_fst)
  exact hs.prodMk (((measurable_of_countable (fun v : ℕ => (↑(max 1 v : ℕ) : ℂ))).comp hv).mul hs)

theorem jointLimit : jointLimitStatement := by
  change Tendsto (empiricalLaw (extend (fun n => (liouvilleValue n, amplifiedLiouville n))))
    atTop (𝓝 pairLaw)
  apply tendsto_iff_seq_tendsto.mpr
  intro N hN
  apply (WindowConvergence.weakConverges_path_iff _ _).mpr
  intro H
  classical
  let e : H ≃ Fin (Fintype.card H) := Fintype.equivFin H
  let h (i : Fin (Fintype.card H)) : ℤ := (e.symm i).val
  let view (x : Readings (Fintype.card H)) (j : H) : ℂ × ℂ :=
    ((x.1.1 j.val : ℂ), (max 1 (x.2.1 (e j)) : ℕ) * (x.1.1 j.val : ℂ))
  have hv : Continuous view := by
    apply continuous_pi
    intro j
    have hs : Continuous (fun x : Readings (Fintype.card H) => x.1.1 j.val) :=
      (continuous_apply j.val).comp continuous_fst.fst
    exact hs.prodMk (((continuous_of_discreteTopology
      (f := fun v : ℕ => (↑(max 1 v : ℕ) : ℂ))).comp
        ((continuous_apply (e j)).comp continuous_snd.fst)).mul hs)
  have hl := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (readings_limit h N hN) hv
  simp_rw [map_comp _ (measurable_of_countable (actualReadings h)) hv.measurable,
    map_comp _ (measurable_modelReadings h) hv.measurable] at hl
  have he₁ : view ∘ actualReadings h =
      fun n => finiteProjection H (shiftedRow
        (extend (fun n => (liouvilleValue n, amplifiedLiouville n))) n) := by
    funext n j
    have he : h (e j) = (j : ℤ) := congrArg Subtype.val (e.symm_apply_apply j)
    simpa [view, actualReadings, reverseSample, sample, finiteProjection, shiftedRow, he,
      Function.comp_def] using (actual_pair ((n : ℤ) + j.val)).symm
  have he₂ : view ∘ modelReadings h = finiteProjection H ∘ observation := by
    funext x j
    have he : h (e j) = (j : ℤ) := congrArg Subtype.val (e.symm_apply_apply j)
    simp [view, modelReadings, reverseSample, finiteProjection, observation, amplitude, he]
  rw [he₁, he₂] at hl
  have hp : Measurable (finiteProjection H : Path (ℂ × ℂ) → H → ℂ × ℂ) :=
    Finset.measurable_restrict H
  change Tendsto (fun j => ((uniformPrefix (N j)).map (shiftedRow
    (extend (fun n => (liouvilleValue n, amplifiedLiouville n))))).map (finiteProjection H))
    atTop (𝓝 ((signSampleLaw.map observation).map (finiteProjection H)))
  simp_rw [map_comp _ (measurable_of_countable (shiftedRow _)) hp,
    map_comp _ measurable_observation hp]
  exact hl


private theorem threshold {z : ProfiniteInt} (hz : z twoPrime ≠ 0) (k : ℕ) :
    k ≤ valuation twoPrime z ↔ residue (2 ^ k) z = 0 := by
  have he := leExtendedValuationIffResidueZero twoPrime z k
  rw [extendedValuationOfNonzero twoPrime z hz] at he
  exact_mod_cast he

theorem cappedReading : cappedReadingStatement := by
  intro k
  obtain ⟨f, hf⟩ := ResidueSampling.valuationReading twoPrime k
  let F (r : ZMod (2 ^ k)) := if r = 0 then k else f r
  have hF (z : ProfiniteInt) (hz : z twoPrime ≠ 0) :
      F (residue (2 ^ k) z) = min k (valuation twoPrime z) := by
    by_cases hr : residue (2 ^ k) z = 0
    · simp [F, hr, min_eq_left ((threshold hz k).2 hr)]
    · have hlt := lt_of_not_ge (mt (threshold hz k).1 hr)
      have hread := hf z (mt (leExtendedValuationIffResidueZero twoPrime z k).1 hr)
      change f (residue (2 ^ k) z) = valuation twoPrime z at hread
      simpa [F, hr, min_eq_right hlt.le] using hread
  refine ⟨F, fun n => ?_, ?_⟩
  · have hz : (n.val : ProfiniteInt) twoPrime ≠ 0 := by
      change (n.val : OrdinaryV89.PrimeIntegers twoPrime) ≠ 0
      exact_mod_cast n.ne_zero
    letI : NeZero (2 ^ k : ℕ) := ⟨pow_ne_zero _ (by decide)⟩
    have hv := ResidueSampling.valuationNatCast twoPrime n.val
    change valuation twoPrime (n.val : ProfiniteInt) = n.val.factorization 2 at hv
    have hh := hF (n.val : ProfiniteInt) hz
    rwa [map_natCast, hv] at hh
  · filter_upwards [ResidueBasics.valuationsFinite] with z hz h
    exact hF _ (fun he => hz twoPrime h (extendedValuationAtZero twoPrime _ he))

private theorem model_first_preserving :
    MeasurePreserving (Prod.fst : SignSample → ProfiniteInt)
      (signSampleLaw : Measure SignSample) residueHaar := measurePreserving_fst

theorem magnitudeClasses : magnitudeClassesStatement := by
  filter_upwards [model_first_preserving.quasiMeasurePreserving.ae
    ResidueBasics.valuationsFinite] with x hx k hk h
  have hz : translate h x.1 twoPrime ≠ 0 := fun he =>
    hx twoPrime h (extendedValuationAtZero twoPrime _ he)
  have hm : ‖(observation x h).2‖ = (amplitude x.1 h : ℝ) := by
    simp [observation, norm_mul, Circle.norm_coe]
  rw [hm, Nat.cast_le, amplitude, le_max_iff, or_iff_right (by omega : ¬ k ≤ 1),
    threshold hz]
  letI : NeZero (2 ^ k : ℕ) := ⟨pow_ne_zero _ (by decide)⟩
  change residue (2 ^ k) (x.1 + (h : ProfiniteInt)) = 0 ↔
    (h : ZMod (2 ^ k)) = -residue (2 ^ k) x.1
  rw [map_add, map_intCast, add_comm]
  exact add_eq_zero_iff_eq_neg

private theorem error_iff (k : ℕ) (m : ℤ) :
    (extend amplifiedLiouville m ≠ extend (cappedArithmetic k) m) ↔ max 1 k < readValuation m := by
  by_cases hm : 0 < m
  · let n : Positive := ⟨m.toNat, by omega⟩
    have he : ∀ f : Positive → ℂ, extend f m = f n := fun f => dite_eq_left hm
    have hr : readValuation m = n.val.factorization 2 := dite_eq_left hm
    rw [he, he, hr]
    change ((↑(max 1 (n.val.factorization 2)) : ℂ) * liouvilleValue n ≠
      (↑(max 1 (min k (n.val.factorization 2))) : ℂ) * liouvilleValue n) ↔
      max 1 k < n.val.factorization 2
    have hn : liouvilleValue n ≠ 0 := by
      intro hz
      simpa [hz] using norm_liouville n
    simp only [ne_eq, mul_left_inj' hn, Nat.cast_inj]
    omega
  · simp [ShiftSpec.extend, hm, readValuation]

theorem truncation : truncationStatement := by
  intro k h
  let a : ℝ≥0∞ := residueHaar {z | max 1 k < valuation twoPrime (translate h z)}
  have hb : a ≤ ((2 : ℝ≥0∞) ^ k)⁻¹ := by
    rw [← show residueHaar {z | k ≤ valuation twoPrime (translate h z)} =
      ((2 : ℝ≥0∞) ^ k)⁻¹ from ResidueBasics.valuationTail twoPrime h k]
    exact measure_mono fun z hz => (le_max_right 1 k).trans (Nat.le_of_lt hz)
  refine ⟨a, hb, ?_, ?_⟩
  · apply tendsto_iff_seq_tendsto.mpr
    intro N hN
    let t : Fin 1 → ℤ := fun _ => h
    let B : Set (Readings 1) := {x | max 1 k < x.2.1 0}
    have hc : IsClopen B := by
      have he : Continuous (fun x : Readings 1 => x.2.1 0) :=
        (continuous_apply (0 : Fin 1)).comp continuous_snd.fst
      exact ⟨(isClosed_discrete _).preimage he, (isOpen_discrete _).preimage he⟩
    have ht := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
      (readings_limit t N hN) (E := B) (by rw [hc.frontier_eq, measure_empty])
    simp only [ProbabilityMeasure.toMeasure_map,
      Measure.map_apply (measurable_of_countable (actualReadings t)) hc.2.measurableSet,
      Measure.map_apply (measurable_modelReadings t) hc.2.measurableSet] at ht
    have he : actualReadings t ⁻¹' B =
        {n : ℕ | extend amplifiedLiouville ((n : ℤ) + h) ≠
          extend (cappedArithmetic k) ((n : ℤ) + h)} := by
      ext n
      exact (error_iff k _).symm
    rw [he] at ht
    have he' : modelReadings t ⁻¹' B =
        Prod.fst ⁻¹' {z | max 1 k < valuation twoPrime (translate h z)} := rfl
    have hB : MeasurableSet {z : ProfiniteInt | max 1 k < valuation twoPrime (translate h z)} := by
      have hv : Measurable (fun z : ProfiniteInt => valuation twoPrime (translate h z)) :=
        (measurableValuation twoPrime).comp (continuous_id.add continuous_const).measurable
      exact hv ((isOpen_discrete {v : ℕ | max 1 k < v}).measurableSet)
    have hp := Measure.map_apply (μ := (signSampleLaw : Measure SignSample)) measurable_fst hB
    rw [model_first_preserving.map_eq] at hp
    rw [he', ← hp] at ht
    exact ht
  · refine (measure_mono ?_).trans hb
    intro z hz
    change max 1 (valuation twoPrime (translate h z)) ≠
      max 1 (min k (valuation twoPrime (translate h z))) at hz
    change max 1 k < valuation twoPrime (translate h z)
    omega

private def pastSite (k : ℕ) (j : Positive) (r : ZMod (2 ^ k)) : Past j :=
  ⟨-(r.val : ℤ) - ((2 ^ k : ℕ) : ℤ) * (j.val : ℤ), by
    have hq : (1 : ℤ) ≤ ((2 ^ k : ℕ) : ℤ) := by
      exact_mod_cast Nat.one_le_two_pow
    have hh := mul_le_mul_of_nonneg_right hq (show (0 : ℤ) ≤ (j.val : ℤ) by positivity)
    linarith [show (0 : ℤ) ≤ (r.val : ℤ) by positivity]⟩

private theorem pastSite_residue (k : ℕ) (j : Positive) (r : ZMod (2 ^ k)) :
    ((pastSite k j r).val : ZMod (2 ^ k)) = -r := by
  letI : NeZero (2 ^ k : ℕ) := ⟨pow_ne_zero _ (by decide)⟩
  have hz := ZMod.natCast_self (2 ^ k)
  simp only [pastSite, Int.cast_sub, Int.cast_neg, Int.cast_natCast, Int.cast_mul,
    ZMod.natCast_zmod_val, hz, zero_mul, sub_zero]

theorem pastRecovery : pastRecoveryStatement := by
  classical
  intro k hk j
  letI : NeZero (2 ^ k : ℕ) := ⟨pow_ne_zero _ (by decide)⟩
  let D (x : Past j → ℂ) : ZMod (2 ^ k) :=
    ∑ r : ZMod (2 ^ k), if (k : ℝ) ≤ ‖x (pastSite k j r)‖ then r else 0
  refine ⟨D, ?_, ?_⟩
  · exact Finset.measurable_sum _ fun r _ => Measurable.ite
      (measurableSet_le measurable_const (measurable_pi_apply _).norm)
      measurable_const measurable_const
  · filter_upwards [magnitudeClasses] with x hx
    have he (r : ZMod (2 ^ k)) :
        (k : ℝ) ≤ ‖(observation x (pastSite k j r).val).2‖ ↔
          r = residue (2 ^ k) x.1 := by
      rw [hx k hk, pastSite_residue, neg_inj]
    simp [D, he]

open ProbabilityTheory
open EntropySpec
open ShiftLimits.ProcessSpec (iid Stationary pairPaths secondProcessMarginal)
open ShiftLimits.SignHarmonicsSpec (fairSign)
open private sampleKernel sampleKernel_markov from MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.AbstractMask
open private sampleKernel_apply from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.AbstractMask
open private sample_shift compProd_preserving from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MaskStationary
open private productRecovery from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MaskPrediction
open private residueTranslationPreserving profiniteResiduePath_translate measurable_profiniteResiduePath
  stationary_pushforward
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ZeroBackground

private def scale (weighted : Bool) (z : ProfiniteInt) : ℕ :=
  if weighted then max 1 (valuation twoPrime z) else 1

private theorem scale_positive (weighted : Bool) (z : ProfiniteInt) : 0 < scale weighted z := by
  cases weighted <;> simp [scale]

private theorem scale_measurable (weighted : Bool) : Measurable (scale weighted) := by
  cases weighted
  · exact measurable_const
  · exact (measurable_of_countable (max 1 : ℕ → ℕ)).comp (measurableValuation twoPrime)

private def scaledSite (weighted : Bool) (h : ℤ) (p : ProfiniteInt × Circle) : ℂ :=
  (scale weighted (translate h p.1) : ℂ) * (p.2 : ℂ)

private theorem scaledSite_measurable (weighted : Bool) (h : ℤ) :
    Measurable (scaledSite weighted h) :=
  ((measurable_of_countable (fun v : ℕ => (v : ℂ))).comp
    ((scale_measurable weighted).comp
      ((continuous_id.add continuous_const).measurable.comp measurable_fst))).mul
    ((show Continuous (fun u : Circle => (u : ℂ)) from continuous_subtype_val).measurable.comp measurable_snd)

private theorem scale_step (b : Bool) (h : ℤ) (z : ProfiniteInt) (u : Circle) :
    scaledSite b h (translate 1 z, u) = scaledSite b (h + 1) (z, u) :=
  congrArg (fun y => (scale b y : ℂ) * (u : ℂ)) (congrFun (profiniteResiduePath_translate z) h)

private def outputPath (b : Bool) (p : SignSample) : Path ℂ :=
  fun h => scaledSite b h (p.1, p.2 h)

private theorem measurable_outputPath (b : Bool) : Measurable (outputPath b) :=
  measurable_pi_iff.mpr fun h => (scaledSite_measurable b h).comp
    (measurable_fst.prodMk ((measurable_pi_apply h).comp measurable_snd))

private def site (b : Bool) (h : ℤ) := sampleKernel fairSign (scaledSite b h)

private instance (b : Bool) (h : ℤ) : IsMarkovKernel (site b h) :=
  sampleKernel_markov fairSign (scaledSite_measurable b h)

private def pathKernel (b : Bool) := sampleKernel (iid fairSign) (outputPath b)

private instance (b : Bool) : IsMarkovKernel (pathKernel b) :=
  sampleKernel_markov _ (measurable_outputPath b)

private def conditionalSigns (b : Bool) (x : LiftedPath) (h : ℤ) : ProbabilityMeasure ℂ :=
  ⟨site b h (x 0).1, inferInstance⟩

private theorem measurable_scalarPath : Measurable scalarPath :=
  measurable_pi_iff.mpr fun h => (measurable_pi_apply h).snd

private theorem measurable_liftObservation (b : Bool) : Measurable (liftObservation b) := by
  apply measurable_pi_iff.mpr
  intro h
  have hc : Measurable (fun x : SignSample => translate h x.1) :=
    (continuous_id.add continuous_const).measurable.comp measurable_fst
  have hm := hc.prodMk ((measurable_pi_apply h).comp (measurable_outputPath b))
  convert hm using 1
  funext x
  cases b <;> simp [liftObservation, outputPath, scaledSite, scale, amplitude, observation]

private theorem lifted_hypotheses (b : Bool) :
    RecoveryHypotheses (liftedLaw b) (conditionalSigns b) := by
  let ν : ProbabilityMeasure ProfiniteInt := ⟨residueHaar, inferInstance⟩
  let Q : ProbabilityMeasure (ProfiniteInt × Path ℂ) :=
    ⟨(ν : Measure _) ⊗ₘ pathKernel b, inferInstance⟩
  let f (x : ProfiniteInt × Path ℂ) := pairPaths (profiniteResiduePath x.1) x.2
  have hprod (z : ProfiniteInt) :
      pathKernel b z = Measure.infinitePi (fun h => site b h z) := by
    rw [pathKernel, sampleKernel_apply _ (measurable_outputPath b)]
    simp_rw [site, sampleKernel_apply _ (scaledSite_measurable b _) z]
    exact Measure.infinitePi_map_pi _ (fun h => (scaledSite_measurable b h).comp measurable_prodMk_left)
  have hshift (z : ProfiniteInt) : (pathKernel b z).map shift = pathKernel b (translate 1 z) :=
    sample_shift fairSign (scaledSite b) (scaledSite_measurable b) (translate 1) (scale_step b) z
  have hs : MeasurePreserving (Prod.map (translate 1) (shift : Path ℂ → Path ℂ))
      (Q : Measure (ProfiniteInt × Path ℂ)) (Q : Measure (ProfiniteInt × Path ℂ)) :=
    compProd_preserving residueTranslationPreserving ShiftLimits.measurable_shift hshift
  have heq (h : ℤ) (z : ProfiniteInt) : site b h (translate 1 z) = site b (h + 1) z := by
    simp only [site, sampleKernel_apply _ (scaledSite_measurable b _)]
    exact congrArg (Measure.map · (fairSign : Measure Circle))
      (funext (scale_step b h z))
  have hf : Measurable f := measurable_pi_iff.mpr fun i =>
    (((measurable_pi_apply i).comp measurable_profiniteResiduePath).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)
  have hQ : Q = signSampleLaw.map (fun x => (x.1, outputPath b x)) := by
    apply ProbabilityMeasure.toMeasure_injective
    change residueHaar ⊗ₘ pathKernel b = _
    rw [ProbabilityMeasure.toMeasure_map]
    ext E hE
    rw [Measure.compProd_apply hE, Measure.map_apply (measurable_fst.prodMk (measurable_outputPath b)) hE]
    change _ = (residueHaar.prod (iid fairSign : Measure (Path Circle)))
      ((fun x : SignSample => (x.1, outputPath b x)) ⁻¹' E)
    rw [Measure.prod_apply ((measurable_fst.prodMk (measurable_outputPath b)) hE)]
    apply lintegral_congr
    intro z
    rw [pathKernel, sampleKernel_apply _ (measurable_outputPath b)]
    exact Measure.map_apply (f := fun v => outputPath b (z, v))
      ((measurable_outputPath b).comp measurable_prodMk_left) (measurable_prodMk_left hE)
  have hμ : Q.map f = liftedLaw b := by
    rw [hQ, map_comp _ (measurable_fst.prodMk (measurable_outputPath b)) hf]
    congr 1
    funext x h
    cases b <;> simp [f, pairPaths, Function.comp_def, ZeroBackgroundSpec.profiniteResiduePath,
      outputPath, scaledSite, scale, amplitude, liftObservation, observation]
  rw [← hμ]
  exact productRecovery ν (pathKernel b) (site b) profiniteResiduePath (fun x => x 0)
    measurable_profiniteResiduePath (measurable_pi_apply 0)
    (fun z => by simp [ZeroBackgroundSpec.profiniteResiduePath, ResidueSpec.translate, ResidueSpec.diagonal])
    hprod profiniteResidueEntropyZero (translate 1) profiniteResiduePath_translate heq hs

private theorem fairEntropy : EntropySpec.atomicEntropy fairSign = 1 := by
  have hn : (-1 : Circle) ≠ 1 := by
    intro he
    have hh := congrArg (fun u : Circle => (u : ℂ)) he
    norm_num at hh
  have h₁ : (fairSign : Measure Circle) {1} = (2 : ℝ≥0∞)⁻¹ := by
    simp [fairSign, hn, Ne.symm hn]
  have h₂ : (fairSign : Measure Circle) {-1} = (2 : ℝ≥0∞)⁻¹ := by
    simp [fairSign, hn, Ne.symm hn]
  have hb : ENNReal.ofReal (-Real.logb 2 (((2 : ℝ≥0∞)⁻¹).toReal)) = 1 := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofNat, Real.logb_inv,
      Real.logb_self_eq_one (by norm_num), neg_neg, ENNReal.ofReal_one]
  unfold EntropySpec.atomicEntropy
  change (∫⁻ x, EntropySpec.pointInformation fairSign x
    ∂((2 : ℝ≥0∞)⁻¹ • Measure.dirac 1 + (2 : ℝ≥0∞)⁻¹ • Measure.dirac (-1))) = 1
  rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac, lintegral_dirac]
  have hi {u : Circle} (hu : (fairSign : Measure Circle) {u} = (2 : ℝ≥0∞)⁻¹) :
      EntropySpec.pointInformation fairSign u = 1 := by
    unfold EntropySpec.pointInformation
    rw [hu, ite_eq_right (by norm_num), hb]
  rw [hi h₁, hi h₂, smul_eq_mul, mul_one, ← two_mul]
  exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)

private theorem site_entropy (b : Bool) (x : LiftedPath) : EntropySpec.atomicEntropy (conditionalSigns b x 0) = 1 := by
  let c : ℂ := (scale b (translate 0 (x 0).1) : ℂ)
  have hc : c ≠ 0 := Nat.cast_ne_zero.mpr (scale_positive b (translate 0 (x 0).1)).ne' 
  have hm : MeasurableEmbedding (fun u : Circle => c * (u : ℂ)) :=
    (measurableEmbedding_mulLeft₀ hc).comp
      (MeasurableEmbedding.subtype_coe (Metric.isClosed_sphere.measurableSet))
  have he : conditionalSigns b x 0 = fairSign.map (fun u : Circle => c * (u : ℂ)) := by
    apply ProbabilityMeasure.toMeasure_injective
    change site b 0 (x 0).1 = _
    rw [site, sampleKernel_apply _ (scaledSite_measurable b 0), ProbabilityMeasure.toMeasure_map]
    rfl
  rw [he, AtomicEntropy.embeddingInvariant fairSign hm, fairEntropy]

private theorem scalarEntropy (b : Bool) : EntropySpec.processEntropy ((liftedLaw b).map scalarPath) = 1 := by
  have h := (Recovery.recovery (liftedLaw b) (conditionalSigns b) (lifted_hypotheses b)).2.2.2.2.2.2
  change EntropySpec.processEntropy ((liftedLaw b).map scalarPath) = _ at h
  rw [h]
  calc
    _ = ∫⁻ _ : NullMeasurableSpace LiftedPath (liftedLaw b : Measure LiftedPath), 1
        ∂(liftedLaw b : Measure LiftedPath).completion := by
      apply lintegral_congr
      intro x
      exact site_entropy b x
    _ = 1 := by
      rw [lintegral_const, one_mul]
      exact (Measure.completion_apply (liftedLaw b : Measure LiftedPath) Set.univ).trans
        (liftedLaw b).property.measure_univ

private def pairFromScalar (x : Path ℂ) : Path (ℂ × ℂ) :=
  fun h => (signOf (x h), x h)

private theorem measurable_pairFromScalar : Measurable pairFromScalar := by
  have hs : Measurable signOf :=
    measurable_id.div (Complex.continuous_ofReal.measurable.comp measurable_id.norm)
  exact measurable_pi_iff.mpr fun h => (hs.comp (measurable_pi_apply h)).prodMk (measurable_pi_apply h)

private theorem decodedPair_law : (liftedLaw true).map decodedPair = pairLaw := by
  have hm : Measurable decodedPair := measurable_pairFromScalar.comp measurable_scalarPath
  rw [liftedLaw, pairLaw, map_comp _ (measurable_liftObservation true) hm]
  congr 1
  funext x h
  apply Prod.ext
  swap
  · rfl
  change signOf ((amplitude x.1 h : ℂ) * (x.2 h : ℂ)) = (x.2 h : ℂ)
  have hc : (amplitude x.1 h : ℂ) ≠ 0 := by
    exact Nat.cast_ne_zero.mpr (scale_positive true (translate h x.1)).ne'
  simp only [signOf, norm_mul, Circle.norm_coe, mul_one, Complex.norm_natCast, Complex.ofReal_natCast]
  exact mul_div_cancel_left₀ _ hc

theorem entropy : entropyStatement := by
  refine ⟨scalarEntropy false, scalarEntropy true, ?_⟩
  let μ := (liftedLaw true).map scalarPath
  have hs := (lifted_hypotheses true).1
  have hμ : Stationary μ :=
    stationary_pushforward _ ((ShiftLimits.stationary_iff_measurePreserving _).1 hs)
      measurable_scalarPath (fun _ => rfl)
  have hp : μ.map pairFromScalar = pairLaw := by
    rw [map_comp _ measurable_scalarPath measurable_pairFromScalar]
    exact decodedPair_law
  have hle := processEntropyFactorLe μ hμ pairFromScalar measurable_pairFromScalar (ae_of_all _ fun _ => rfl)
  rw [hp] at hle
  change EntropySpec.processEntropy pairLaw ≤ EntropySpec.processEntropy ((liftedLaw true).map scalarPath) at hle
  rw [scalarEntropy true] at hle
  let f (x : Path (ℂ × ℂ)) : Path ℂ := fun h => (x h).2
  have hf : Measurable f := measurable_pi_iff.mpr fun h => (measurable_pi_apply h).snd
  have ht : Stationary pairLaw := hp ▸
    (stationary_pushforward _ ((ShiftLimits.stationary_iff_measurePreserving _).1 hμ)
      measurable_pairFromScalar (fun _ => rfl))
  have he : pairLaw.map f = μ := by
    rw [← hp, map_comp _ measurable_pairFromScalar hf]
    exact Subtype.ext Measure.map_id
  have hge := processEntropyFactorLe pairLaw ht f hf (ae_of_all _ fun _ => rfl)
  rw [he] at hge
  change EntropySpec.processEntropy ((liftedLaw true).map scalarPath) ≤ EntropySpec.processEntropy pairLaw at hge
  rw [scalarEntropy true] at hge
  exact le_antisymm hle hge

open private completed_mono completed_idem from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ConditionOnKernel
open private completed_congr measurable_completed from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.RecoverPast

private def localResidues (u : OrdinaryV89.PrimeIntegers twoPrime) (k : ℕ) :
    ZMod (2 ^ (k + 2)) :=
  LocalUniformity.Compatible.residue twoPrime.val (k + 2) u

private theorem localResidues_embedding : MeasurableEmbedding localResidues := by
  have hm : Measurable localResidues := measurable_pi_iff.mpr fun k =>
    (LocalUniformity.Compatible.Results.residue_continuous twoPrime.val (k + 2)).measurable
  apply hm.measurableEmbedding
  intro u v huv
  apply PadicInt.ext_of_toZModPow.mp
  intro a
  have he := congrFun huv a
  have hg (x : OrdinaryV89.PrimeIntegers twoPrime) :=
    LocalUniformity.Compatible.Results.residueCompatible twoPrime.val a (a + 2) (by omega) x
  change LocalUniformity.Compatible.residue twoPrime.val a u =
    LocalUniformity.Compatible.residue twoPrime.val a v
  rw [← hg u, ← hg v]
  exact congrArg _ he

private theorem dyadic_comap :
    MeasurableSpace.comap dyadicCoordinates inferInstance =
      MeasurableSpace.comap (fun x : LiftedPath => (x 0).1 twoPrime) inferInstance := by
  have he : dyadicCoordinates = localResidues ∘ (fun x : LiftedPath => (x 0).1 twoPrime) := by
    funext x k
    exact OrdinaryV89.ProfiniteInt.residue_at_prime_power twoPrime (k + 2) (x 0).1
  rw [he, ← MeasurableSpace.comap_comp, localResidues_embedding.comap_eq]

private theorem conditional_measurable_dyadic :
    @Measurable _ _ (MeasurableSpace.comap dyadicCoordinates inferInstance) _
      (conditionalSigns true) := by
  classical
  let ins (u : OrdinaryV89.PrimeIntegers twoPrime) : ProfiniteInt := Pi.single twoPrime u
  have hi : Measurable ins := by
    apply (continuous_pi _).measurable
    intro p
    by_cases hp : p = twoPrime
    · subst p
      exact continuous_id.congr (fun u => (Pi.single_eq_same twoPrime u).symm)
    · simpa [ins, Pi.single_eq_of_ne hp] using
        (continuous_const : Continuous (fun _ : OrdinaryV89.PrimeIntegers twoPrime =>
          (0 : OrdinaryV89.PrimeIntegers p)))
  rw [dyadic_comap]
  let proj (x : LiftedPath) := (x 0).1 twoPrime
  let fromLocal (u : OrdinaryV89.PrimeIntegers twoPrime) (h : ℤ) : ProbabilityMeasure ℂ :=
    ⟨site true h (ins u), inferInstance⟩
  have hme : Measurable fromLocal := measurable_pi_iff.mpr fun h =>
    ((site true h).measurable.comp hi).subtype_mk
  have he : conditionalSigns true = fromLocal ∘ proj := by
    funext x h
    apply Subtype.ext
    change site true h (x 0).1 = site true h (ins (proj x))
    simp only [site, sampleKernel_apply _ (scaledSite_measurable true h)]
    congr 1
  rw [he]
  exact hme.comp (Measurable.of_comap_le le_rfl)

private theorem dyadic_le_past :
    dyadicField ≤ remotePast (liftedLaw true : Measure LiftedPath) scalarPath := by
  let P : Measure LiftedPath := liftedLaw true
  refine le_iInf fun j => ?_
  let R (x : LiftedPath) (i : Past j) := scalarPath x i.val
  let G (_ : Unit) := MeasurableSpace.comap R inferInstance
  have hR : @Measurable _ _ (G ()) _ R := Measurable.of_comap_le le_rfl
  have hz : @Measurable _ _ (completedField P (G ())) _ dyadicCoordinates := by
    apply @Measurable.of_eval _ ℕ (fun k => ZMod (2 ^ (k + 2))) (completedField P (G ())) _ _
    intro k
    obtain ⟨D, hD, hae⟩ := pastRecovery (k + 2) (by omega) j
    apply completed_congr (measurable_completed (hD.comp hR))
    have hd : Measurable (fun x : LiftedPath => dyadicCoordinates x k) := by
      letI : NeZero (2 ^ (k + 2) : ℕ) := ⟨pow_ne_zero _ (by decide)⟩
      exact (OrdinaryV89.ProfiniteInt.continuous_residue _).measurable.comp (measurable_pi_apply 0).fst
    have hr : Measurable R := measurable_pi_iff.mpr fun i => (measurable_pi_apply i.val).snd
    change ∀ᵐ x ∂P, (D ∘ R) x = dyadicCoordinates x k
    change ∀ᵐ x ∂(signSampleLaw.map (liftObservation true) : Measure LiftedPath),
      (D ∘ R) x = dyadicCoordinates x k
    rw [ProbabilityMeasure.toMeasure_map, ae_map_iff (measurable_liftObservation true).aemeasurable
      (measurableSet_eq_fun (hD.comp hr) hd)]
    filter_upwards [hae] with x hx
    simpa [Function.comp_def, dyadicCoordinates, liftObservation, R, scalarPath,
      ResidueSpec.translate, ResidueSpec.diagonal] using hx
  have hsub := completed_mono (P := P) hz.comap_le
  exact hsub.trans_eq (completed_idem P (G ()))

private theorem kernel_le_dyadic :
    kernelField (liftedLaw true : Measure LiftedPath) (conditionalSigns true) ≤ dyadicField := by
  apply completed_mono
  have hm : @Measurable _ _ (MeasurableSpace.comap dyadicCoordinates inferInstance) _
      (fun (x : LiftedPath) (i : (Set.univ : Set ℤ)) => conditionalSigns true x i.val) :=
    @Measurable.of_eval _ (Set.univ : Set ℤ) (fun _ => ProbabilityMeasure ℂ)
      (MeasurableSpace.comap dyadicCoordinates inferInstance) _ _ fun i =>
      (measurable_pi_apply i.val).comp conditional_measurable_dyadic
  exact hm.comap_le

private theorem constant_kernel_field :
    kernelField (liftedLaw false : Measure LiftedPath) (conditionalSigns false) =
      completedField (liftedLaw false : Measure LiftedPath) ⊥ := by
  have he : (fun (x : LiftedPath) (h : (Set.univ : Set ℤ)) => conditionalSigns false x h) =
      fun _ => (fun _ => fairSign.map (fun z : Circle => (z : ℂ))) := by
    funext x h
    apply Subtype.ext
    change site false h.val (x 0).1 = _
    rw [site, sampleKernel_apply _ (scaledSite_measurable false h.val)]
    have hf : (fun u : Circle => scaledSite false h.val ((x 0).1, u)) =
        fun u : Circle => (u : ℂ) := by
      funext u
      simp [scaledSite, scale]
    rw [hf]
    exact (ProbabilityMeasure.toMeasure_map fairSign).symm
  change completedField (liftedLaw false : Measure LiftedPath) (MeasurableSpace.comap
    (fun (x : LiftedPath) (h : (Set.univ : Set ℤ)) => conditionalSigns false x h) inferInstance) = _
  rw [he]
  congr 1
  exact le_antisymm (@Measurable.comap_le _ _ ⊥ _ _ measurable_const) bot_le

theorem pinsker : pinskerStatement := by
  have hg := Recovery.recovery (liftedLaw true) (conditionalSigns true) (lifted_hypotheses true)
  have hl := Recovery.recovery (liftedLaw false) (conditionalSigns false) (lifted_hypotheses false)
  have hK : kernelField (liftedLaw true : Measure LiftedPath) (conditionalSigns true) =
      dyadicField := le_antisymm kernel_le_dyadic (dyadic_le_past.trans_eq hg.1.symm)
  have hp : IsPinskerField (liftedLaw true) (MeasurableSpace.comap scalarPath inferInstance)
      (kernelField (liftedLaw true : Measure LiftedPath) (conditionalSigns true)) := hg.2.2.2.1
  rw [hK] at hp
  have hc : MeasurableSpace.comap decodedPair inferInstance =
      MeasurableSpace.comap scalarPath inferInstance := by
    apply le_antisymm
    · exact (measurable_pairFromScalar.comp (Measurable.of_comap_le le_rfl)).comap_le
    · let sndPath (x : Path (ℂ × ℂ)) : Path ℂ := fun i => (x i).2
      have hm : Measurable sndPath := measurable_pi_iff.mpr fun i => (measurable_pi_apply i).snd
      have hd : @Measurable _ _ (MeasurableSpace.comap decodedPair inferInstance) _ decodedPair :=
        Measurable.of_comap_le le_rfl
      exact (hm.comp hd).comap_le
  refine ⟨decodedPair_law, hp, hc.symm ▸ hp, ?_⟩
  have hpin : IsPinskerField (liftedLaw false) (MeasurableSpace.comap scalarPath inferInstance)
      (kernelField (liftedLaw false : Measure LiftedPath) (conditionalSigns false)) := hl.2.2.2.1
  rwa [constant_kernel_field] at hpin

theorem dyadicModel : dyadicModelStatement := by
  let μ : ProbabilityMeasure (OrdinaryV89.PrimeIntegers twoPrime × Path Circle) :=
    ⟨(LocalUniformity.Compatible.haar twoPrime.val).prod (iid fairSign : Measure (Path Circle)),
      inferInstance⟩
  let project (x : SignSample) := (x.1 twoPrime, x.2)
  have hproject : Measurable project :=
    ((measurable_pi_apply twoPrime).comp measurable_fst).prodMk measurable_snd
  have hμ : signSampleLaw.map project = μ := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map]
    change (residueHaar.prod (iid fairSign : Measure (Path Circle))).map
        (Prod.map (fun z : ProfiniteInt => z twoPrime) id) = _
    rw [← Measure.map_prod_map _ _ (measurable_pi_apply twoPrime) measurable_id,
      Measure.map_id, ResidueHaar.coordinateLaws.2 twoPrime]
    rfl
  let obs (x : OrdinaryV89.PrimeIntegers twoPrime × Path Circle) (h : ℤ) :=
    ((x.2 h : ℂ),
      (max 1 (x.1 + (h : OrdinaryV89.PrimeIntegers twoPrime)).valuation : ℕ) * (x.2 h : ℂ))
  change pairLaw = μ.map obs
  have hobs : Measurable obs := by
    classical
    let insert (x : OrdinaryV89.PrimeIntegers twoPrime × Path Circle) : SignSample :=
      (Pi.single twoPrime x.1, x.2)
    have hins : Measurable insert := by
      refine (measurable_pi_iff.mpr fun p => ?_).prodMk measurable_snd
      by_cases hp : p = twoPrime
      · subst p
        simpa [insert, Pi.single_eq_same] using
          (measurable_fst : Measurable (Prod.fst :
            OrdinaryV89.PrimeIntegers twoPrime × Path Circle → OrdinaryV89.PrimeIntegers twoPrime))
      · simpa [insert, Pi.single_eq_of_ne hp] using
          (measurable_const : Measurable (fun _ : OrdinaryV89.PrimeIntegers twoPrime × Path Circle =>
            (0 : OrdinaryV89.PrimeIntegers p)))
    convert measurable_observation.comp hins using 1
    funext x h
    simp [observation, obs, insert, amplitude, ResidueSpec.translate, ResidueSpec.diagonal,
      ResidueSpec.valuation, Pi.add_apply]
  rw [← hμ, map_comp _ hproject hobs]
  rfl

end
end ComplexShiftLimits.OpeningPair
