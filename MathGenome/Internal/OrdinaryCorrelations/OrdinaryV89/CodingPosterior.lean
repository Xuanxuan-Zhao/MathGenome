import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingPosterior
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingRaw
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingBins
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApDivision
import Batteries.Tactic.OpenPrivate

open Filter Set MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Topology

namespace OrdinaryV89.CodingPosterior

open CodingPosteriorSpec CodingModelSpec CodingDrawsSpec
open private restrict_phase_cutoff from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingRaw
open private auxiliaryFactor_pos from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingDraws
open private logHeight_atTop from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingBins

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {Ω : Type*} [MeasurableSpace Ω]

private theorem scale_val {n : ℕ} (hn : 0 < n) : (positiveScale n).val = n :=
  max_eq_right hn

private theorem admissible_pos {H b : ℕ} {C : ℝ} (hb : AdmissibleMultiplier H C b) :
    0 < b := by
  obtain ⟨j, _, s, rfl⟩ := hb
  exact Finset.prod_pos fun i _ => (s i).val.property.pos

private theorem admissible_prime {H b : ℕ} {C : ℝ} (hb : AdmissibleMultiplier H C b)
    (p : Nat.Primes) (hp : p.val ∣ b) : p ∈ pool H C := by
  obtain ⟨j, _, s, rfl⟩ := hb
  obtain ⟨i, _, hi⟩ := (p.property.prime.dvd_finsetProd_iff _).mp hp
  have h := (Nat.prime_dvd_prime_iff_eq p.property (s i).val.property).mp hi
  rw [show p = (s i).val from Subtype.ext h]
  exact (s i).property

private theorem factor_prime {H d : ℕ} (hd : d ∈ auxiliaryFactors H)
    (p : Nat.Primes) (hp : p.val ∣ d) : p ∈ auxiliaryPrimes H := by
  have hf := (CodingDraws.memAuxiliaryFactors H d).mp hd
  have h := hf.2.2 (Nat.mem_primeFactors.mpr ⟨p.property, hp, (auxiliaryFactor_pos hd).ne'⟩)
  obtain ⟨q, hq, heq⟩ := Finset.mem_map.mp h
  rwa [show p = q from Subtype.ext heq.symm]

private theorem coprime_factors {H b d : ℕ} {C : ℝ} (hb : AdmissibleMultiplier H C b)
    (hdis : Disjoint (pool H C) (auxiliaryPrimes H)) (hd : d ∈ auxiliaryFactors H) :
    b.Coprime d := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hn
  obtain ⟨p, hp, hp'⟩ := Nat.exists_prime_and_dvd hn
  exact Finset.disjoint_left.mp hdis
    (admissible_prime hb ⟨p, hp⟩ (hp'.trans (Nat.gcd_dvd_left _ _)))
    (factor_prime hd ⟨p, hp⟩ (hp'.trans (Nat.gcd_dvd_right _ _)))

private theorem phase_mul (P : PrefixData Ω) {b d : ℕ}
    (hb : 0 < b) (hd : 0 < d) (hc : b.Coprime d) :
    P.phase (positiveScale (b * d)) = P.phase (positiveScale b) ∩ P.phase (positiveScale d) := by
  letI : NeZero b := ⟨hb.ne'⟩
  letI : NeZero d := ⟨hd.ne'⟩
  letI : NeZero (b * d) := ⟨(Nat.mul_pos hb hd).ne'⟩
  have phase_eq (n : ℕ) [NeZero n] (hn : 0 < n) :
      P.phase (positiveScale n) = {y | ProfiniteInt.residue n (P.z y) = 0} := by
    have h : positiveScale n = ⟨n, hn⟩ := Subtype.ext (scale_val hn)
    rw [h]
    rfl
  rw [phase_eq _ (Nat.mul_pos hb hd), phase_eq _ hb, phase_eq _ hd]
  ext y
  let r := ProfiniteInt.residue (b * d) (P.z y)
  change r = 0 ↔ ProfiniteInt.residue b (P.z y) = 0 ∧ ProfiniteInt.residue d (P.z y) = 0
  rw [← ProfiniteInt.residue_compatible b (b*d) (dvd_mul_right b d),
    ← ProfiniteInt.residue_compatible d (b*d) (dvd_mul_left d b)]
  change r = 0 ↔ ZMod.castHom _ (ZMod b) r = 0 ∧ ZMod.castHom _ (ZMod d) r = 0
  rw [← ZMod.natCast_zmod_val r]
  simp only [map_natCast, ZMod.natCast_eq_zero_iff]
  exact ⟨fun h => ⟨(dvd_mul_right b d).trans h, (dvd_mul_left d b).trans h⟩,
    fun h => hc.mul_dvd_of_dvd_of_dvd h.1 h.2⟩

private theorem cutoff_measurable (P : PrefixData Ω) (t : Cutoff) :
    MeasurableSet (P.cutoffEvent t) :=
  P.measurable_u measurableSet_Iic

theorem density : densityStatement := by
  intro Ω _ P b d _ _
  let a := positiveScale (b * d)
  let Q := P.toPrefixData
  have h := restrict_phase_cutoff Q a unitCutoff
  rw [Measure.restrict_restrict (cutoff_measurable Q _), inter_comm] at h
  change Measure.map (P.D a) (P.M unitCutoff) = _
  rw [P.dilation_law]
  simpa [densityEvent, Q, a, unitCutoff] using h.symm

private theorem measurable_sample (P : PrefixData Ω) (b : ℕ) :
    Measurable (sample P b) := by
  apply Measurable.prodMk _ measurable_snd
  exact measurable_from_prod_countable_left fun d => P.measurable_D (positiveScale (b * d))

private theorem prod_right_finset {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (s : Finset ι) (f : ι → Measure β) [∀ i, SFinite (f i)] :
    μ.prod (∑ i ∈ s, f i) = ∑ i ∈ s, μ.prod (f i) := by
  rw [← Measure.sum_coe_finset s f, Measure.prod_sum_right μ (fun i : s => f i.val)]
  exact Measure.sum_coe_finset s (fun i => μ.prod (f i))

set_option maxHeartbeats 1200000 in
private theorem joint_sum (P : PrefixData Ω) (H b : ℕ) :
    joint P H b = ∑ d ∈ auxiliaryFactors H,
      ((auxiliaryNormalizer H)⁻¹ * (d : ℝ≥0∞)⁻¹) •
        (scaledLaw P b d).map (fun y => (y, d)) := by
  letI := P.probability unitCutoff
  rw [joint, auxiliaryLaw, Measure.prod_smul_right, Measure.map_smul _ (measurable_sample P b).aemeasurable]
  rw [prod_right_finset, Measure.map_finset_sum (measurable_sample P b).aemeasurable]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Measure.prod_smul_right, Measure.prod_dirac,
    Measure.map_smul _ (measurable_sample P b).aemeasurable, smul_smul,
    Measure.map_map (measurable_sample P b) (by fun_prop),
    scaledLaw, Measure.map_map (by fun_prop) (P.measurable_D _)]
  rfl

private theorem sampleLaw_sum (P : PrefixData Ω) (H b : ℕ) :
    sampleLaw P H b = ∑ d ∈ auxiliaryFactors H,
      ((auxiliaryNormalizer H)⁻¹ * (d : ℝ≥0∞)⁻¹) • scaledLaw P b d := by
  rw [sampleLaw, joint_sum, Measure.map_finset_sum measurable_fst.aemeasurable]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Measure.map_smul _ measurable_fst.aemeasurable,
    Measure.map_map measurable_fst (show Measurable (fun y : Ω => (y, d)) from measurable_id.prodMk measurable_const)]
  simp [Function.comp_def]

private theorem joint_slice (P : PrefixData Ω) (H b d : ℕ) {s : Set Ω}
    (hs : MeasurableSet s) :
    joint P H b (s ×ˢ {d}) =
      if d ∈ auxiliaryFactors H then
        (auxiliaryNormalizer H)⁻¹ * (d : ℝ≥0∞)⁻¹ * scaledLaw P b d s else 0 := by
  classical
  have he (i : ℕ) : (scaledLaw P b i).map (fun y => (y, i)) (s ×ˢ {d}) =
      if i = d then scaledLaw P b i s else 0 := by
    rw [Measure.map_apply (show Measurable (fun y : Ω => (y, i)) from measurable_id.prodMk measurable_const) (hs.prod (measurableSet_singleton _))]
    by_cases hi : i = d
    · subst i
      simp only [ite_true]
      rw [show (fun y : Ω => (y, d)) ⁻¹' (s ×ˢ {d}) = s by ext y; simp]
    · rw [ite_eq_right hi, show (fun y : Ω => (y, i)) ⁻¹' (s ×ˢ {d}) = ∅ by
        ext y; simp [hi], measure_empty]
  rw [joint_sum, Measure.finsetSum_apply]
  simp only [Measure.smul_apply, smul_eq_mul, he]
  split_ifs with hd
  · rw [Finset.sum_eq_single_of_mem d hd]
    · simp
    · intro i hi hid
      simp [hid]
  · apply Finset.sum_eq_zero
    intro i hi
    have hid : i ≠ d := fun h => hd (h ▸ hi)
    simp [hid]

private def eligible (P : PrefixData Ω) (b d : ℕ) : Set Ω :=
  P.phase (positiveScale d) ∩ {y | P.u y ≤ (b : ℝ) * d}

private theorem measurable_eligible (P : PrefixData Ω) (b d : ℕ) :
    MeasurableSet (eligible P b d) :=
  (CodingModel.measurable_phase P _).inter (P.measurable_u measurableSet_Iic)

private theorem weight_eq (P : PrefixData Ω) (H b d : ℕ) :
    (weight P H b · d) = (eligible P b d).indicator
      (fun _ => if d ∈ auxiliaryFactors H then (d : ℝ≥0∞)⁻¹ else 0) := by
  classical
  funext y
  unfold weight
  have he : y ∈ eligible P b d ↔ y ∈ P.phase (positiveScale d) ∧ P.u y ≤ (b : ℝ) * d := Iff.rfl
  simp only [← he]
  by_cases hd : d ∈ auxiliaryFactors H <;> by_cases hy : y ∈ eligible P b d <;>
    simp [hd, hy, Set.indicator_of_mem, Set.indicator_of_notMem]

private theorem measurable_weight (P : PrefixData Ω) (H b d : ℕ) :
    Measurable (weight P H b · d) := by
  rw [weight_eq]
  exact measurable_const.indicator (measurable_eligible P b d)

private theorem measurable_total (P : PrefixData Ω) (H b : ℕ) :
    Measurable (totalWeight P H b) :=
  Finset.measurable_sum _ fun d _ => measurable_weight P H b d

private theorem total_ne_top (P : PrefixData Ω) (H b : ℕ) (y : Ω) :
    totalWeight P H b y ≠ ∞ := by
  classical
  apply ENNReal.sum_ne_top.mpr
  intro d hd
  unfold weight
  split <;> simp [(auxiliaryFactor_pos hd).ne']

private theorem scaled_restrict (P : PrefixModel Ω) {b d : ℕ}
    (hb : 0 < b) (hd : 0 < d) (hc : b.Coprime d) :
    scaledLaw P.toPrefixData b d =
      ((CodingRawSpec.raw P.toPrefixData).restrict (P.toPrefixData.phase (positiveScale b))).restrict
        (eligible P.toPrefixData b d) := by
  rw [density P b d hb hd, Measure.restrict_restrict (measurable_eligible _ _ _)]
  congr 1
  unfold densityEvent eligible
  rw [phase_mul _ hb hd hc]
  have hscale :
      (scaleCutoff (positiveScale (b * d)) unitCutoff).val = (b : ℝ) * d := by
    simp [scaleCutoff, unitCutoff, scale_val (Nat.mul_pos hb hd)]
  ext y
  simp only [mem_inter_iff, PrefixData.cutoffEvent, mem_ofPred_eq, hscale]
  tauto

private theorem density_weight (P : PrefixData Ω) (ν : Measure Ω) (H b d : ℕ) :
    ν.withDensity (weight P H b · d) =
      (if d ∈ auxiliaryFactors H then (d : ℝ≥0∞)⁻¹ else 0) • ν.restrict (eligible P b d) := by
  have he := measurable_eligible P b d
  rw [weight_eq, withDensity_indicator he, withDensity_const]

private theorem sampleLaw_density (P : PrefixModel Ω) {H b : ℕ} {C : ℝ}
    (hb : AdmissibleMultiplier H C b) (hdis : Disjoint (pool H C) (auxiliaryPrimes H)) :
    sampleLaw P.toPrefixData H b =
      (((auxiliaryNormalizer H)⁻¹ • CodingRawSpec.raw P.toPrefixData).restrict
        (P.toPrefixData.phase (positiveScale b))).withDensity (totalWeight P.toPrefixData H b) := by
  classical
  let Q := P.toPrefixData
  let ν := (CodingRawSpec.raw Q).restrict (Q.phase (positiveScale b))
  rw [sampleLaw_sum, Measure.restrict_smul, withDensity_smul_measure]
  simp only [← smul_smul, ← Finset.smul_sum]
  congr 1
  ext1 s hs
  rw [Measure.finsetSum_apply, withDensity_apply _ hs]
  unfold totalWeight
  rw [lintegral_finsetSum _ (fun d _ => measurable_weight Q H b d)]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [← withDensity_apply _ hs, density_weight, ite_eq_left hd, scaled_restrict P
    (admissible_pos hb) (auxiliaryFactor_pos hd) (coprime_factors hb hdis hd)]

theorem posterior : posteriorStatement := by
  intro Ω _ P H C b hb hdis _
  classical
  let Q := P.toPrefixData
  let ν := ((auxiliaryNormalizer H)⁻¹ • CodingRawSpec.raw Q).restrict (Q.phase (positiveScale b))
  have hmeas (d : ℕ) : Measurable (CodingPosteriorSpec.posterior Q H b · d) :=
    (measurable_total Q H b).inv.mul (measurable_weight Q H b d)
  have hsample := sampleLaw_density P hb hdis
  refine ⟨hmeas, ?_, ?_⟩
  · rw [hsample, ae_withDensity_iff (measurable_total Q H b)]
    filter_upwards with y hy
    simp only [CodingPosteriorSpec.posterior, ← Finset.mul_sum]
    exact ENNReal.inv_mul_cancel hy (total_ne_top Q H b y)
  · intro s hs d
    rw [joint_slice Q H b d hs, hsample, ← withDensity_apply _ hs,
      ← withDensity_mul ν (measurable_total Q H b) (hmeas d)]
    have he : (totalWeight Q H b * (CodingPosteriorSpec.posterior Q H b · d)) = (weight Q H b · d) := by
      funext y
      change totalWeight Q H b y * ((totalWeight Q H b y)⁻¹ * weight Q H b y d) = weight Q H b y d
      by_cases hz : totalWeight Q H b y = 0
      · have hw : weight Q H b y d = 0 := by
          by_cases hd : d ∈ auxiliaryFactors H
          · exact le_antisymm ((Finset.single_le_sum (fun i _ => (show 0 ≤ weight Q H b y i from zero_le)) hd).trans_eq hz)
              zero_le
          · simp [weight, hd]
        simp [hz, hw]
      · rw [← mul_assoc, ENNReal.mul_inv_cancel hz (total_ne_top _ _ _ _), one_mul]
    rw [he, density_weight]
    by_cases hd : d ∈ auxiliaryFactors H
    · rw [ite_eq_left hd, ite_eq_left hd, scaled_restrict P (admissible_pos hb) (auxiliaryFactor_pos hd)
        (coprime_factors hb hdis hd)]
      simp only [ν, Q, Measure.restrict_smul, Measure.smul_apply, smul_eq_mul]
      ac_rfl
    · simp [hd]

open private haar_map uniform_map from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingRaw

private theorem measurable_hit (P : PrefixData Ω) (p : Nat.Primes) :
    Measurable (hitIndicator P p) := by
  classical
  letI : NeZero p.val := ⟨p.property.ne_zero⟩
  unfold hitIndicator
  apply Measurable.ite _ measurable_const measurable_const
  exact ((ProfiniteInt.continuous_residue p.val).measurable.comp P.measurable_z)
    (measurableSet_singleton 0)

private theorem preimage_divides (n : ℕ) (p : Nat.Primes) (z : ProfiniteInt) :
    letI : NeZero p.val := ⟨p.property.ne_zero⟩
    ProfiniteInt.Divides p.val (ApDivisionSpec.multiply n z) ↔
      p.val ∣ n ∨ ProfiniteInt.Divides p.val z := by
  letI : NeZero p.val := ⟨p.property.ne_zero⟩
  letI : Fact p.val.Prime := ⟨p.property⟩
  change ProfiniteInt.residue p.val ((n : ProfiniteInt) * z) = 0 ↔
    p.val ∣ n ∨ ProfiniteInt.residue p.val z = 0
  rw [map_mul, map_natCast, mul_eq_zero, ZMod.natCast_eq_zero_iff]

private theorem measurable_local_residue (p : Nat.Primes) :
    Measurable (LocalUniformity.Compatible.residue p.val 1 :
      PrimeIntegers p → ZMod (p.val ^ 1)) :=
  (LocalUniformity.Compatible.Results.residue_continuous p.val 1).measurable

private theorem divides_local (p : Nat.Primes) (z : ProfiniteInt) :
    letI : NeZero p.val := ⟨p.property.ne_zero⟩
    ProfiniteInt.Divides p.val z ↔ LocalUniformity.Compatible.residue p.val 1 (z p) = 0 := by
  have h (a : ℕ) (ha : p.val ^ 1 = a) (hn : a ≠ 0) :
      letI : NeZero a := ⟨hn⟩
      ProfiniteInt.residue a z = 0 ↔ LocalUniformity.Compatible.residue p.val 1 (z p) = 0 := by
    subst a
    rw [ProfiniteInt.residue_at_prime_power]
  exact h p.val (pow_one _) p.property.ne_zero

private theorem scaled_probability (P : PrefixData Ω) (b d : ℕ) :
    IsProbabilityMeasure (scaledLaw P b d) := by
  letI := P.probability unitCutoff
  exact (Measure.isProbabilityMeasure_map_iff (P.measurable_D _).aemeasurable).2 inferInstance

private theorem measurable_multiply (n : ℕ) : Measurable (ApDivisionSpec.multiply n) :=
  (continuous_const.mul continuous_id).measurable

private theorem scaled_z (P : PrefixData Ω) (b d : ℕ) :
    (scaledLaw P b d).map P.z =
      ProfiniteInt.haar.map (ApDivisionSpec.multiply (positiveScale (b * d)).val) := by
  unfold scaledLaw
  rw [Measure.map_map P.measurable_z (P.measurable_D _), ← haar_map P unitCutoff,
    Measure.map_map (measurable_multiply _) P.measurable_z]
  congr 1
  funext y
  exact P.dilate_z _ _

private theorem hit_pullback (P : PrefixData Ω) (b d : ℕ) (p : Nat.Primes)
    (s : Set ℝ) (hs : MeasurableSet s) :
    scaledLaw P b d (hitIndicator P p ⁻¹' s) =
      ProfiniteInt.haar ((fun z : ProfiniteInt =>
        if (p.val ∣ (positiveScale (b * d)).val ∨
          LocalUniformity.Compatible.residue p.val 1 (z p) = 0) then (1 : ℝ) else 0) ⁻¹' s) := by
  classical
  letI : NeZero p.val := ⟨p.property.ne_zero⟩
  let f := fun z : ProfiniteInt => if ProfiniteInt.Divides p.val z then (1 : ℝ) else 0
  have hf : Measurable f := Measurable.ite
    ((ProfiniteInt.continuous_residue p.val).measurable (measurableSet_singleton 0))
    measurable_const measurable_const
  change scaledLaw P b d (P.z ⁻¹' (f ⁻¹' s)) = _
  rw [← Measure.map_apply P.measurable_z (hf hs), scaled_z,
    Measure.map_apply (measurable_multiply _) (hf hs)]
  congr 1
  ext z
  simp only [mem_preimage, f, preimage_divides]
  rw [divides_local]
  split <;> simp_all

private theorem scaled_hit_indep (P : PrefixData Ω) (b d : ℕ) :
    iIndepFun (hitIndicator P) (scaledLaw P b d) := by
  classical
  let n := (positiveScale (b * d)).val
  let f (p : Nat.Primes) (x : PrimeIntegers p) :=
    if p.val ∣ n ∨ LocalUniformity.Compatible.residue p.val 1 x = 0 then (1 : ℝ) else 0
  have hf (p : Nat.Primes) : Measurable (f p) := by
    apply Measurable.ite _ measurable_const measurable_const
    by_cases h : p.val ∣ n
    · simp [h]
    · have hzero : MeasurableSet {x | LocalUniformity.Compatible.residue p.val 1 x = 0} :=
        measurable_local_residue p (measurableSet_singleton 0)
      simpa only [h, false_or] using hzero
  have hi := ApResidueLaws.coordinateLaws.1.comp f hf
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hi ⊢
  intro S t ht
  have heprod : (∏ p ∈ S, scaledLaw P b d (hitIndicator P p ⁻¹' t p)) =
      ∏ p ∈ S, ProfiniteInt.haar ((f p ∘ fun z => z p) ⁻¹' t p) :=
    Finset.prod_congr rfl (fun p hp => hit_pullback P b d p _ (ht p hp))
  rw [heprod, ← hi S ht]
  let A (p : Nat.Primes) : Set ProfiniteInt :=
    {z | (if (letI : NeZero p.val := ⟨p.property.ne_zero⟩; ProfiniteInt.Divides p.val z)
      then (1 : ℝ) else 0) ∈ t p}
  have hA (p : Nat.Primes) (hp : p ∈ S) : MeasurableSet (A p) := by
    letI : NeZero p.val := ⟨p.property.ne_zero⟩
    exact (Measurable.ite ((ProfiniteInt.continuous_residue p.val).measurable
      (measurableSet_singleton 0)) measurable_const measurable_const) (ht p hp)
  have he : (⋂ p ∈ S, hitIndicator P p ⁻¹' t p) = P.z ⁻¹' (⋂ p ∈ S, A p) := by
    ext y
    simp [A, hitIndicator]
  rw [he, ← Measure.map_apply P.measurable_z (S.measurableSet_biInter hA), scaled_z,
    Measure.map_apply (measurable_multiply _)
      (S.measurableSet_biInter hA)]
  congr 1
  ext z
  simp only [mem_preimage, mem_iInter, A, f, Function.comp_apply, mem_ofPred_eq]
  simp only [preimage_divides]
  simp only [divides_local, n]

private theorem hit_one_mass (P : PrefixData Ω) (b d : ℕ) (p : Nat.Primes)
    (h : ¬ p.val ∣ (positiveScale (b * d)).val) :
    scaledLaw P b d {y | hitIndicator P p y = 1} = (p.val : ℝ≥0∞)⁻¹ := by
  classical
  letI : NeZero p.val := ⟨p.property.ne_zero⟩
  change scaledLaw P b d (hitIndicator P p ⁻¹' {1}) = _
  rw [hit_pullback _ _ _ _ _ (measurableSet_singleton 1)]
  convert ProfiniteInt.haar_residue_mass p.val 0 using 2
  ext z
  simp [h, ← divides_local, ProfiniteInt.Divides]


theorem extraHits : extraHitsStatement := by
  intro Ω _ P H C b d hb hdis hd
  classical
  let Q := P.toPrefixData
  let μ := scaledLaw Q b d
  letI : IsProbabilityMeasure μ := scaled_probability Q b d
  let R := remainingPrimes H d
  have hi : iIndepFun (hitIndicator Q) μ := scaled_hit_indep Q b d
  have hm (p : Nat.Primes) (hp : p ∈ R) : μ {y | hitIndicator Q p y = 1} =
      (p.val : ℝ≥0∞)⁻¹ := by
    have hA := (Finset.mem_sdiff.mp hp).1
    have hb' : ¬ p.val ∣ b := fun h => Finset.disjoint_left.mp hdis (admissible_prime hb p h) hA
    have hd' : ¬ p.val ∣ d := fun h => (Finset.mem_sdiff.mp hp).2 (Finset.mem_filter.mpr ⟨hA, h⟩)
    apply hit_one_mass
    rw [scale_val (Nat.mul_pos (admissible_pos hb) (auxiliaryFactor_pos hd))]
    exact fun h => (p.property.dvd_mul.mp h).elim hb' hd'
  have hset (p : Nat.Primes) : hitIndicator Q p = {y | hitIndicator Q p y = 1}.indicator 1 := by
    funext y
    by_cases hy : (letI : NeZero p.val := ⟨p.property.ne_zero⟩; ProfiniteInt.Divides p.val (Q.z y))
    · have he : hitIndicator Q p y = 1 := by simp [hitIndicator, hy]
      simp [he, Set.indicator_of_mem]
    · have he : hitIndicator Q p y = 0 := by simp [hitIndicator, hy]
      simp [he, Set.indicator_of_notMem]
  have hl (p : Nat.Primes) : MemLp (hitIndicator Q p) 2 μ := by
    rw [hset]
    exact memLp_indicator_const 2
      ((measurable_hit Q p) (measurableSet_singleton (1 : ℝ))).nullMeasurableSet 1
      (Or.inr (measure_lt_top _ _).ne)
  have he (p : Nat.Primes) (hp : p ∈ R) :
      (∫ y, hitIndicator Q p y ∂μ) = (p.val : ℝ)⁻¹ := by
    have hmeas : MeasurableSet {y | hitIndicator Q p y = 1} :=
      (measurable_hit Q p) (measurableSet_singleton (1 : ℝ))
    rw [hset p, integral_indicator_one hmeas, measureReal_def, hm p hp, ENNReal.toReal_inv,
      ENNReal.toReal_natCast]
  have hv (p : Nat.Primes) (hp : p ∈ R) : variance (hitIndicator Q p) μ ≤ (p.val : ℝ)⁻¹ := by
    have hp2 : hitIndicator Q p ^ 2 = hitIndicator Q p := by
      funext y
      unfold hitIndicator
      change (if _ then (1 : ℝ) else 0) ^ 2 = _
      split <;> simp
    rw [variance_eq_sub (hl p), hp2, he p hp]
    exact sub_le_self _ (sq_nonneg _)
  refine ⟨hi.restrict R, hm, ?_, ?_⟩
  · change (∫ y, ∑ p ∈ R, hitIndicator Q p y ∂μ) = _
    rw [integral_finsetSum R (fun p _ => (hl p).integrable (by norm_num))]
    exact Finset.sum_congr rfl he
  · change variance (fun y => ∑ p ∈ R, hitIndicator Q p y) μ ≤ _
    simp only [← Finset.sum_apply]
    rw [IndepFun.variance_sum (fun p _ => hl p) (fun p _ q _ hpq => hi.indepFun hpq)]
    exact Finset.sum_le_sum hv

private def coordinates (s : Finset Nat.Primes) (z : ProfiniteInt) : LocalCoordinates s :=
  fun p => z p.val

private theorem measurable_coordinates (s : Finset Nat.Primes) : Measurable (coordinates s) :=
  Measurable.of_eval fun p => measurable_pi_apply p.val

private theorem coordinates_law (s : Finset Nat.Primes) :
    ProfiniteInt.haar.map (coordinates s) =
      Measure.pi fun p : s => LocalUniformity.Compatible.haar p.val.val :=
  Measure.infinitePi_map_restrict _

private theorem divide_multiply (b : ℕ) [NeZero b] (z : ProfiniteInt) :
    divide b (ApDivisionSpec.multiply b z) = z := by
  classical
  unfold divide
  let h : ∃ x, ApDivisionSpec.multiply b x = ApDivisionSpec.multiply b z := ⟨z, rfl⟩
  rw [dif_pos h]
  exact (ApDivision.image b).2.1 (Classical.choose_spec h)

private theorem measurable_divide (b : ℕ) [NeZero b] : Measurable (divide b) := by
  classical
  let s := ApDivisionSpec.zeroClass b
  let e := ApDivision.divisionHomeomorph b
  let f : ProfiniteInt → ProfiniteInt := fun z => if h : z ∈ s then e.symm ⟨z, h⟩ else 0
  have hs : MeasurableSet s := (ApDivision.image b).2.2.2.1.measurableSet
  have hf : Measurable f := Measurable.dite e.symm.continuous.measurable measurable_const hs
  convert hf using 1
  funext z
  by_cases hz : z ∈ s
  · change z ∈ ApDivisionSpec.zeroClass b at hz
    obtain ⟨x, rfl⟩ := (ApDivision.image b).2.2.1.symm ▸ hz
    rw [divide_multiply]
    have hx : ApDivisionSpec.multiply b x ∈ s := by
      change _ ∈ ApDivisionSpec.zeroClass b
      rw [← (ApDivision.image b).2.2.1]
      exact ⟨x, rfl⟩
    simp only [f, dif_pos hx]
    exact (e.symm_apply_apply x).symm
  · have hz' : ¬ ∃ x, ApDivisionSpec.multiply b x = z := by
      change z ∉ Set.range (ApDivisionSpec.multiply b)
      rw [(ApDivision.image b).2.2.1]
      exact hz
    simp [divide, f, hz, hz']

private theorem multiply_coordinates (s : Finset Nat.Primes) (d : ℕ) :
    Measurable (fun z : LocalCoordinates s => (d : LocalCoordinates s) * z) :=
  Measurable.of_eval fun p => (continuous_const.mul continuous_id).measurable.comp (measurable_pi_apply p)

private theorem coordinates_multiply_preserving (s : Finset Nat.Primes) (d : ℕ)
    (hd : ∀ p ∈ s, ¬ p.val ∣ d) :
    MeasurePreserving (fun z : LocalCoordinates s => (d : LocalCoordinates s) * z)
      (Measure.pi fun p : s => LocalUniformity.Compatible.haar p.val.val)
      (Measure.pi fun p : s => LocalUniformity.Compatible.haar p.val.val) := by
  have hl (p : s) : MeasurePreserving
      (fun z : PrimeIntegers p.val => (d : PrimeIntegers p.val) * z)
      (LocalUniformity.Compatible.haar p.val.val) (LocalUniformity.Compatible.haar p.val.val) := by
    have hu : IsUnit (d : PrimeIntegers p.val) := by
      by_contra h
      have hh := PadicInt.norm_intCast_lt_one_iff.mp (PadicInt.not_isUnit_iff.mp
        (show ¬ IsUnit ((d : ℤ) : PrimeIntegers p.val) by simpa using h))
      exact hd p.val p.property (by exact_mod_cast hh)
    obtain ⟨u, hu⟩ := hu
    rw [← hu]
    exact (ApResidueLaws.localInvariance p.val.val 0 u).2
  letI (p : s) : IsProbabilityMeasure (LocalUniformity.Compatible.haar p.val.val) :=
    ApPadic.haarProbability p.val.val
  exact measurePreserving_pi _ _ hl

set_option maxHeartbeats 1200000 in
private theorem pool_fixed (Q : PrefixData Ω) {H b d : ℕ} {C : ℝ}
    (hb : 0 < b) (hd : d ∈ auxiliaryFactors H) (hdis : Disjoint (pool H C) (auxiliaryPrimes H)) :
    let μ := (scaledLaw Q b d).map (fun y => (y, d))
    let other := fun t : Ω × ℕ => (Q.u t.1, auxiliaryCoordinates Q H t.1, t.2)
    μ.map (fun t => (poolCoordinates Q H C b t.1, other t)) =
      (poolHaar H C).prod (μ.map other) := by
  classical
  letI : NeZero b := ⟨hb.ne'⟩
  let S := pool H C
  let A := auxiliaryPrimes H
  let μS := poolHaar H C
  let μA : Measure (LocalCoordinates A) := Measure.pi fun p : A => LocalUniformity.Compatible.haar p.val.val
  letI (p : A) : IsProbabilityMeasure (LocalUniformity.Compatible.haar p.val.val) :=
    ApPadic.haarProbability p.val.val
  letI (p : S) : IsProbabilityMeasure (LocalUniformity.Compatible.haar p.val.val) :=
    ApPadic.haarProbability p.val.val
  letI : IsProbabilityMeasure μS := inferInstanceAs (IsProbabilityMeasure (Measure.pi _))
  letI : IsProbabilityMeasure μA := inferInstanceAs (IsProbabilityMeasure (Measure.pi _))
  letI := Q.probability unitCutoff
  letI : IsProbabilityMeasure (uniformPrefix unitCutoff) := by
    rw [← uniform_map Q]
    exact (Measure.isProbabilityMeasure_map_iff Q.measurable_u.aemeasurable).2 inferInstance
  let uMap : ℝ → ℝ := fun u => (b : ℝ) * d * u
  -- The local affine observation acts on three independent coordinates.
  let zMap : ProfiniteInt → LocalCoordinates S × LocalCoordinates A :=
    fun z => (coordinates S z, coordinates A z)
  have hzMap : ProfiniteInt.haar.map zMap = μS.prod μA := by
    change ProfiniteInt.haar.map (fun z => (coordinates S z, coordinates A z)) = _
    rw [(ApResidueLaws.coordinateLaws.1.indepFun_finset S A hdis
      (fun p => measurable_pi_apply p)).map_prod_eq_prod_map_map
        (measurable_coordinates _).aemeasurable (measurable_coordinates _).aemeasurable, coordinates_law, coordinates_law]
    rfl
  have hz : Measurable zMap := (measurable_coordinates S).prodMk (measurable_coordinates A)
  let f : LocalCoordinates S → LocalCoordinates S := fun s => (d : LocalCoordinates S) * s
  let g : LocalCoordinates A → LocalCoordinates A × ℕ :=
    fun v => (((b * d : ℕ) : LocalCoordinates A) * v, d)
  have hf : MeasurePreserving f μS μS :=
    coordinates_multiply_preserving S d (fun p hp h => Finset.disjoint_left.mp hdis hp (factor_prime hd p h))
  have hg : Measurable g := (multiply_coordinates A _).prodMk measurable_const
  have hu : Measurable uMap := continuous_const.mul continuous_id |>.measurable
  have hP : Measurable (poolCoordinates Q H C b) :=
    (measurable_coordinates S).comp ((measurable_divide b).comp Q.measurable_z)
  have hA : Measurable (auxiliaryCoordinates Q H) :=
    (measurable_coordinates A).comp Q.measurable_z
  let F : Ω → LocalCoordinates S × (ℝ × LocalCoordinates A × ℕ) :=
    fun y => (poolCoordinates Q H C b y, Q.u y, auxiliaryCoordinates Q H y, d)
  have hF : Measurable F := hP.prodMk (Q.measurable_u.prodMk (hA.prodMk measurable_const))
  let W : ℝ × ProfiniteInt → ℝ × (LocalCoordinates S × LocalCoordinates A) := Prod.map uMap zMap
  let T : ℝ × (LocalCoordinates S × LocalCoordinates A) →
      (LocalCoordinates S × ℝ) × (LocalCoordinates A × ℕ) :=
    fun x => ((f x.2.1, x.1), g x.2.2)
  have hT : Measurable T := by
    unfold T
    fun_prop (disch := assumption)
  have hW : Measurable W := hu.prodMap hz
  have hmap :
      (scaledLaw Q b d).map F =
        (((uniformPrefix unitCutoff).map uMap).prod (μS.prod μA)).map
          (MeasurableEquiv.prodAssoc ∘ T) := by
    rw [← hzMap, Measure.map_prod_map _ _ hu hz, ← Q.joint_law,
      Measure.map_map (MeasurableEquiv.prodAssoc.measurable.comp hT) hW,
      Measure.map_map ((MeasurableEquiv.prodAssoc.measurable.comp hT).comp hW)
        (Q.measurable_u.prodMk Q.measurable_z), scaledLaw, Measure.map_map hF (Q.measurable_D _)]
    congr 1
    funext x
    have hn := scale_val (Nat.mul_pos hb (auxiliaryFactor_pos hd))
    have hzm : Q.z (Q.D (positiveScale (b * d)) x) =
        ApDivisionSpec.multiply b (ApDivisionSpec.multiply d (Q.z x)) := by
      rw [Q.dilate_z, hn, Nat.cast_mul]
      exact mul_assoc _ _ _
    have hdiv := divide_multiply b (ApDivisionSpec.multiply d (Q.z x))
    simp only [Function.comp_apply, F, W, T, Prod.map_apply, MeasurableEquiv.prodAssoc]
    rw [Q.dilate_u, hn]
    congr 1
    · exact congrArg (coordinates S) (hzm ▸ hdiv)
    · have haux : auxiliaryCoordinates Q H (Q.D (positiveScale (b * d)) x) =
          ((b * d : ℕ) : LocalCoordinates A) * coordinates A (Q.z x) := by
        change coordinates A (Q.z (Q.D (positiveScale (b * d)) x)) = _
        rw [Q.dilate_z, hn]
        rfl
      rw [haux]
      simp only [Nat.cast_mul, uMap, g, zMap]
  let ν := (uniformPrefix unitCutoff).map uMap
  letI : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hu.aemeasurable).2 inferInstance
  letI : IsProbabilityMeasure (μA.map g) := (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).2 inferInstance
  have hproduct :
      (scaledLaw Q b d).map F = μS.prod (ν.prod (μA.map g)) := by
    rw [hmap, ← Measure.map_map MeasurableEquiv.prodAssoc.measurable hT]
    let e := (MeasurableEquiv.prodAssoc : (ℝ × LocalCoordinates S) × LocalCoordinates A ≃ᵐ
      ℝ × LocalCoordinates S × LocalCoordinates A)
    have hT' : T = (Prod.map (Prod.map f id ∘ Prod.swap) g) ∘ e.symm := rfl
    rw [hT', ← Measure.map_map (by fun_prop : Measurable (Prod.map (Prod.map f id ∘ Prod.swap) g))
        e.symm.measurable]
    rw [← (show Measure.map e ((ν.prod μS).prod μA) = _ from Measure.prodAssoc_prod),
      Measure.map_map e.symm.measurable e.measurable]
    have heq : (e.symm : _ → _) ∘ e = id := by funext x; exact e.symm_apply_apply x
    rw [heq, Measure.map_id]
    change (((ν.prod μS).prod μA).map (Prod.map (Prod.map f id ∘ Prod.swap) g)).map
        MeasurableEquiv.prodAssoc = _
    rw [← Measure.map_prod_map _ _ ((hf.measurable.prodMap measurable_id).comp measurable_swap) hg,
      ← Measure.map_map (hf.measurable.prodMap measurable_id) measurable_swap, Measure.prod_swap,
      ← Measure.map_prod_map _ _ hf.measurable measurable_id, hf.map_eq, Measure.map_id,
      Measure.prodAssoc_prod]
  have hproj : ((scaledLaw Q b d).map F).map Prod.snd =
      (scaledLaw Q b d).map (fun y => (Q.u y, auxiliaryCoordinates Q H y, d)) := by
    rw [Measure.map_map measurable_snd hF]
    rfl
  rw [hproduct, Measure.map_snd_prod, measure_univ, one_smul] at hproj
  rw [hproj] at hproduct
  let other := fun t : Ω × ℕ => (Q.u t.1, auxiliaryCoordinates Q H t.1, t.2)
  have ho : Measurable other :=
    (Q.measurable_u.comp measurable_fst).prodMk ((hA.comp measurable_fst).prodMk measurable_snd)
  change ((scaledLaw Q b d).map (fun y => (y, d))).map
      (fun t => (poolCoordinates Q H C b t.1, other t)) =
    μS.prod (((scaledLaw Q b d).map (fun y => (y, d))).map other)
  have hembed : Measurable (fun y : Ω => (y, d)) := measurable_id.prodMk measurable_const
  have hpair : Measurable (fun t : Ω × ℕ => (poolCoordinates Q H C b t.1, other t)) :=
    (hP.comp measurable_fst).prodMk ho
  rw [Measure.map_map hpair hembed, Measure.map_map ho hembed]
  exact hproduct

theorem poolIndependence : poolIndependenceStatement := by
  intro Ω _ P H C b hb hdis _
  classical
  let Q := P.toPrefixData
  letI : NeZero b := ⟨(admissible_pos hb).ne'⟩
  let other := fun t : Ω × ℕ => (Q.u t.1, auxiliaryCoordinates Q H t.1, t.2)
  have hp : Measurable (poolCoordinates Q H C b) :=
    (measurable_coordinates _).comp ((measurable_divide b).comp Q.measurable_z)
  have ha : Measurable (auxiliaryCoordinates Q H) :=
    (measurable_coordinates _).comp Q.measurable_z
  have ho : Measurable other :=
    (Q.measurable_u.comp measurable_fst).prodMk ((ha.comp measurable_fst).prodMk measurable_snd)
  have hpair : Measurable (fun t : Ω × ℕ => (poolCoordinates Q H C b t.1, other t)) :=
    (hp.comp measurable_fst).prodMk ho
  refine ⟨hp, ?_⟩
  change (joint Q H b).map (fun t => (poolCoordinates Q H C b t.1, other t)) =
    (poolHaar H C).prod ((joint Q H b).map other)
  rw [joint_sum, Measure.map_finset_sum hpair.aemeasurable, Measure.map_finset_sum ho.aemeasurable]
  letI (i : ℕ) : SFinite ((((auxiliaryNormalizer H)⁻¹ * (i : ℝ≥0∞)⁻¹) •
      (scaledLaw Q b i).map (fun y => (y, i))).map other) := by
    letI := scaled_probability Q b i
    infer_instance
  rw [prod_right_finset]
  refine Finset.sum_congr rfl fun d hd => ?_
  letI := scaled_probability Q b d
  rw [Measure.map_smul _ hpair.aemeasurable, Measure.map_smul _ ho.aemeasurable,
    Measure.prod_smul_right, pool_fixed Q (admissible_pos hb) hd hdis]

private theorem chosen_product {H d : ℕ} (hd : d ∈ auxiliaryFactors H) :
    (∏ p ∈ chosenPrimes H d, p.val) = d := by
  classical
  have hmap : (chosenPrimes H d).map CodingDraws.primeValue = d.primeFactors := by
    ext n
    constructor
    · intro hn
      obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hn
      exact Nat.mem_primeFactors.mpr ⟨p.property, (Finset.mem_filter.mp hp).2,
        (auxiliaryFactor_pos hd).ne'⟩
    · intro hn
      obtain ⟨hp, hdiv, _⟩ := Nat.mem_primeFactors.mp hn
      exact Finset.mem_map.mpr ⟨⟨n, hp⟩, Finset.mem_filter.mpr
        ⟨factor_prime hd ⟨n, hp⟩ hdiv, hdiv⟩, rfl⟩
  change (∏ p ∈ chosenPrimes H d, id (CodingDraws.primeValue p)) = d
  rw [← Finset.prod_map, hmap]
  exact Nat.prod_primeFactors_of_squarefree (CodingDraws.memAuxiliaryFactors H d |>.mp hd).1

private theorem chosen_of_product {H : ℕ} {s : Finset Nat.Primes}
    (hs : s ⊆ auxiliaryPrimes H) :
    chosenPrimes H (∏ p ∈ s, p.val) = s := by
  classical
  ext p
  simp only [chosenPrimes, Finset.mem_filter]
  constructor
  · rintro ⟨_, hp⟩
    obtain ⟨q, hq, he⟩ := (p.property.prime.dvd_finsetProd_iff _).mp hp
    have he' : p = q := Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.property q.property).mp he)
    exact he' ▸ hq
  · exact fun hp => ⟨hs hp, Finset.dvd_prod_of_mem _ hp⟩

private theorem hit_set_eq (P : PrefixData Ω) (H : ℕ) (E : Finset Nat.Primes)
    (hE : E ⊆ auxiliaryPrimes H) :
    {y | hitPrimes P H y = E} =
      ⋂ p ∈ auxiliaryPrimes H, hitIndicator P p ⁻¹' {if p ∈ E then 1 else 0} := by
  classical
  ext y
  simp only [mem_ofPred_eq, mem_iInter, mem_preimage, mem_singleton_iff]
  constructor
  · intro h p hp
    have heq : p ∈ hitPrimes P H y ↔ p ∈ E := h ▸ Iff.rfl
    simp only [hitPrimes, Finset.mem_filter, hp, true_and] at heq
    simp [hitIndicator, heq]
  · intro h
    ext p
    by_cases hp : p ∈ auxiliaryPrimes H
    · specialize h p hp
      simp only [hitPrimes, Finset.mem_filter, hp, true_and]
      by_cases hpe : p ∈ E <;> simp_all [hitIndicator]
    · have hpe : p ∉ E := fun h => hp (hE h)
      simp [hitPrimes, hp, hpe]

private theorem hit_set_measurable (P : PrefixData Ω) (H : ℕ) (E : Finset Nat.Primes) :
    MeasurableSet {y | hitPrimes P H y = E} := by
  classical
  by_cases hE : E ⊆ auxiliaryPrimes H
  · rw [hit_set_eq P H E hE]
    exact (auxiliaryPrimes H).measurableSet_biInter fun p _ =>
      (measurable_hit P p) (measurableSet_singleton _)
  · have he : {y | hitPrimes P H y = E} = ∅ := by
      ext y
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro h
      exact hE (h ▸ Finset.filter_subset _ _)
    rw [he]
    exact MeasurableSet.empty

private def reciprocal (p : Nat.Primes) : ℝ≥0∞ := (p.val : ℝ≥0∞)⁻¹

private theorem chosen_likelihood (Q : PrefixData Ω) {H b d : ℕ} {C : ℝ}
    (hb : AdmissibleMultiplier H C b) (hdis : Disjoint (pool H C) (auxiliaryPrimes H))
    (hd : d ∈ auxiliaryFactors H) (E : Finset Nat.Primes) (hE : E ⊆ auxiliaryPrimes H) :
    (d : ℝ≥0∞)⁻¹ * scaledLaw Q b d {y | hitPrimes Q H y = E} =
      if chosenPrimes H d ⊆ E then
        (∏ p ∈ E, reciprocal p) * ∏ p ∈ auxiliaryPrimes H \ E, (1 - reciprocal p)
      else 0 := by
  classical
  let A := auxiliaryPrimes H
  let S := chosenPrimes H d
  let μ := scaledLaw Q b d
  letI : IsProbabilityMeasure μ := scaled_probability Q b d
  let n := (positiveScale (b * d)).val
  have nval : n = b * d := scale_val (Nat.mul_pos (admissible_pos hb) (auxiliaryFactor_pos hd))
  let t (p : Nat.Primes) : Set ℝ := {if p ∈ E then 1 else 0}
  have hev : {y | hitPrimes Q H y = E} = ⋂ p ∈ A, hitIndicator Q p ⁻¹' t p :=
    hit_set_eq Q H E hE
  have hmass (p : Nat.Primes) (hp : p ∈ A) :
      μ (hitIndicator Q p ⁻¹' t p) =
        if p ∈ S then (if p ∈ E then 1 else 0)
        else if p ∈ E then reciprocal p else 1 - reciprocal p := by
    change p ∈ auxiliaryPrimes H at hp
    have hb' : ¬ p.val ∣ b := fun h => Finset.disjoint_left.mp hdis (admissible_prime hb p h) hp
    have hdiv : p.val ∣ n ↔ p ∈ S := by
      rw [nval, p.property.dvd_mul]
      simp [S, chosenPrimes, hp, hb']
    by_cases hS : p ∈ S
    · rw [hit_pullback _ _ _ _ _ (measurableSet_singleton _)]
      have hn : p.val ∣ (positiveScale (b * d)).val := hdiv.mpr hS
      letI := ProfiniteInt.haar_probability
      by_cases he : p ∈ E <;> simp [hS, he, hn, preimage_const]
    · have hone : μ (hitIndicator Q p ⁻¹' {1}) = reciprocal p :=
        hit_one_mass Q b d p (mt hdiv.mp hS)
      by_cases he : p ∈ E
      · simpa [t, he, hS, reciprocal] using hone
      · have hc : hitIndicator Q p ⁻¹' t p = {y | hitIndicator Q p y = 1}ᶜ := by
          ext y
          simp only [t, he, ite_false, mem_preimage, mem_singleton_iff, mem_compl_iff, mem_ofPred_eq]
          unfold hitIndicator
          split <;> simp
        rw [hc]
        change μ (hitIndicator Q p ⁻¹' {1})ᶜ = _
        rw [measure_compl ((measurable_hit Q p) (measurableSet_singleton (1 : ℝ)))
          (measure_ne_top _ _), hone]
        simp [hS, he, reciprocal]
  change (d : ℝ≥0∞)⁻¹ * μ _ = _
  rw [hev, (scaled_hit_indep Q b d).measure_inter_preimage_eq_mul A
    (fun p _ => measurableSet_singleton _), Finset.prod_congr rfl hmass]
  by_cases hSE : S ⊆ E
  · rw [ite_eq_left hSE]
    have hSA : S ⊆ A := Finset.filter_subset _ _
    have hsplit (p : Nat.Primes) (hp : p ∈ A) :
        (if p ∈ S then (if p ∈ E then 1 else 0)
          else if p ∈ E then reciprocal p else 1 - reciprocal p) =
        (if p ∈ E \ S then reciprocal p else 1) *
          (if p ∈ A \ E then 1 - reciprocal p else 1) := by
      by_cases a : p ∈ S
      · simp [a, hSE a, Finset.mem_sdiff]
      · by_cases e : p ∈ E <;> simp [a, e, hp, Finset.mem_sdiff]
    rw [Finset.prod_congr rfl hsplit, Finset.prod_mul_distrib, Finset.prod_ite_mem,
      Finset.prod_ite_mem, Finset.inter_eq_right.mpr (Finset.sdiff_subset.trans hE),
      Finset.inter_eq_right.mpr Finset.sdiff_subset, ← mul_assoc]
    have hinv (s : Finset Nat.Primes) :
        (∏ p ∈ s, reciprocal p) = ((∏ p ∈ s, p.val : ℕ) : ℝ≥0∞)⁻¹ := by
      induction s using Finset.induction_on with
      | empty => simp
      | insert p t hp ih =>
        rw [Finset.prod_insert hp, Finset.prod_insert hp, ih, Nat.cast_mul,
          ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _))]
        rfl
    rw [← Finset.prod_sdiff hSE, hinv S, chosen_product hd, mul_comm (∏ p ∈ E \ S, reciprocal p)]
  · rw [ite_eq_right hSE]
    obtain ⟨p, hp, hpe⟩ := Finset.not_subset.mp hSE
    rw [Finset.prod_eq_zero (Finset.filter_subset _ _ hp) (by simp [hp, hpe]), mul_zero]

theorem uniformGivenHits : uniformGivenHitsStatement := by
  intro Ω _ P H C b hb hdis hnon Q E hmass
  classical
  let μ := joint Q H b
  let B := hitEvent Q H E
  let K := E.powersetCard (auxiliaryCount H)
  let f := fun t : Ω × ℕ => chosenPrimes H t.2
  have hf : Measurable f := (measurable_of_countable (chosenPrimes H)).comp measurable_snd
  have hB : MeasurableSet B := measurable_fst (hit_set_measurable Q H E)
  have hE : E ⊆ auxiliaryPrimes H := by
    by_contra he
    have h0 : B = ∅ := by
      ext t
      change hitPrimes Q H t.1 = E ↔ False
      exact ⟨fun h => he (h ▸ Finset.filter_subset _ _), False.elim⟩
    exact hmass (show μ B = 0 by rw [h0, measure_empty])
  let c := (auxiliaryNormalizer H)⁻¹ *
    ((∏ p ∈ E, reciprocal p) * ∏ p ∈ auxiliaryPrimes H \ E, (1 - reciprocal p))
  have hpre (s : Set (Finset Nat.Primes)) (hs : MeasurableSet s) :
      (μ.restrict B).map f s = c * ((K.filter (· ∈ s)).card : ℝ≥0∞) := by
    rw [Measure.map_apply hf hs, Measure.restrict_apply (hf hs)]
    change joint Q H b _ = _
    rw [joint_sum, Measure.finsetSum_apply]
    have hstep (d : ℕ) (hd : d ∈ auxiliaryFactors H) :
        (((auxiliaryNormalizer H)⁻¹ * (d : ℝ≥0∞)⁻¹) •
           (scaledLaw Q b d).map (fun y => (y, d))) (f ⁻¹' s ∩ B) =
          if d ∈ K.image (fun r => ∏ p ∈ r, p.val) ∧ chosenPrimes H d ∈ s then c else 0 := by
      have hmem : d ∈ K.image (fun r => ∏ p ∈ r, p.val) ↔ chosenPrimes H d ⊆ E := by
        constructor
        · intro h
          obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp h
          have hrE := (Finset.mem_powersetCard.mp hr).1
          rw [chosen_of_product (hrE.trans hE)]
          exact hrE
        · intro h
          refine Finset.mem_image.mpr ⟨chosenPrimes H d, Finset.mem_powersetCard.mpr ⟨h, ?_⟩,
            chosen_product hd⟩
          obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hd
          obtain ⟨hrA, hcard⟩ := Finset.mem_powersetCard.mp hr
          rwa [chosen_of_product hrA]
      rw [Measure.smul_apply, smul_eq_mul,
        Measure.map_apply (show Measurable (fun y : Ω => (y, d)) from measurable_id.prodMk measurable_const)
          ((hf hs).inter hB)]
      by_cases hds : chosenPrimes H d ∈ s
      · have heq : (fun y : Ω => (y, d)) ⁻¹' (f ⁻¹' s ∩ B) = {y | hitPrimes Q H y = E} := by
          ext y
          simp [f, B, hitEvent, hds]
        rw [heq, mul_assoc, chosen_likelihood Q hb hdis hd E hE]
        by_cases h : chosenPrimes H d ⊆ E
        · simp [h, hmem.mpr h, hds, c]
        · simp [h, mt hmem.mp h, hds]
      · have heq : (fun y : Ω => (y, d)) ⁻¹' (f ⁻¹' s ∩ B) = ∅ := by
          ext y
          simp [f, hds]
        simp [heq, hds]
    rw [Finset.sum_congr rfl hstep]
    have heq :
        (auxiliaryFactors H).filter
          (fun d => d ∈ K.image (fun r => ∏ p ∈ r, p.val) ∧ chosenPrimes H d ∈ s) =
        (K.filter (· ∈ s)).image (fun r => ∏ p ∈ r, p.val) := by
      ext d
      constructor
      · intro hd
        obtain ⟨_, hmem, hds⟩ := Finset.mem_filter.mp hd
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hmem
        rw [chosen_of_product ((Finset.mem_powersetCard.mp hr).1.trans hE)] at hds
        exact Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨hr, hds⟩, rfl⟩
      · intro hd
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hd
        obtain ⟨hr, hrs⟩ := Finset.mem_filter.mp hr
        obtain ⟨hrE, hc⟩ := Finset.mem_powersetCard.mp hr
        refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨r,
          Finset.mem_powersetCard.mpr ⟨hrE.trans hE, hc⟩, rfl⟩,
          Finset.mem_image.mpr ⟨r, hr, rfl⟩, ?_⟩
        rwa [chosen_of_product (hrE.trans hE)]
    rw [← Finset.sum_filter, heq, Finset.sum_const, nsmul_eq_mul]
    rw [Finset.card_image_of_injOn]
    · exact mul_comm _ _
    · intro r hr t ht he
      have hsub (u : Finset Nat.Primes) (hu : u ∈ K.filter (· ∈ s)) :
          u ⊆ auxiliaryPrimes H :=
        ((Finset.mem_powersetCard.mp (Finset.mem_filter.mp hu).1).1).trans hE
      simpa only [chosen_of_product (hsub r hr), chosen_of_product (hsub t ht)] using
        congrArg (chosenPrimes H) he
  have he : μ B = c * (K.card : ℝ≥0∞) := by
    simpa [Measure.map_apply hf MeasurableSet.univ, Measure.restrict_apply_univ] using
      hpre Set.univ MeasurableSet.univ
  letI := Q.probability unitCutoff
  letI := CodingDraws.auxiliaryLawProbability H hnon
  letI : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (measurable_sample Q b).aemeasurable).2 inferInstance
  have hc_top : c ≠ ∞ := by
    have hK : (K.card : ℝ≥0∞) ≠ 0 := fun h => hmass (by rw [he, h, mul_zero])
    intro hc
    exact measure_ne_top μ B (by rw [he, hc, ENNReal.top_mul hK])
  have hc_zero : c ≠ 0 := fun h => hmass (by rw [he, h, zero_mul])
  ext1 s hs
  change (cond μ B).map f s = _
  rw [ProbabilityTheory.cond, Measure.map_smul _ hf.aemeasurable, Measure.smul_apply,
    smul_eq_mul, hpre s hs, he, Measure.uniformOfFinset_apply, div_eq_mul_inv,
    ENNReal.mul_inv (Or.inl hc_zero) (Or.inl hc_top), mul_assoc]
  change c⁻¹ * ((K.card : ℝ≥0∞)⁻¹ * (c * ((K.filter (· ∈ s)).card : ℝ≥0∞))) =
    ((K.filter (· ∈ s)).card : ℝ≥0∞) * (K.card : ℝ≥0∞)⁻¹
  calc
    _ = (c⁻¹ * c) * (((K.filter (· ∈ s)).card : ℝ≥0∞) * (K.card : ℝ≥0∞)⁻¹) := by ac_rfl
    _ = _ := by rw [ENNReal.inv_mul_cancel hc_zero hc_top, one_mul]

private theorem extraMean_removed {H d : ℕ} (hd : d ∈ auxiliaryFactors H) :
    (∑ p ∈ chosenPrimes H d, (p.val : ℝ)⁻¹) ≤
      logHeight H ^ (1 / 4 : ℝ) * Real.exp (-(logHeight H ^ (1 / 5 : ℝ))) := by
  classical
  have hcard : (chosenPrimes H d).card ≤ auxiliaryCount H := by
    have hsub : (chosenPrimes H d).map CodingDraws.primeValue ⊆ d.primeFactors := by
      intro p hp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hp
      exact Nat.mem_primeFactors.mpr ⟨q.property, (Finset.mem_filter.mp hq).2,
        (auxiliaryFactor_pos hd).ne'⟩
    simpa [ (CodingDraws.memAuxiliaryFactors H d).mp hd |>.2.1 ] using Finset.card_le_card hsub
  calc
    _ ≤ ∑ _p ∈ chosenPrimes H d, Real.exp (-(logHeight H ^ (1 / 5 : ℝ))) := by
      refine Finset.sum_le_sum fun p hp => ?_
      rw [Real.exp_neg]
      apply inv_anti₀ (Real.exp_pos _)
      rw [← Real.exp_log (show 0 < (p.val : ℝ) by exact_mod_cast p.property.pos)]
      exact Real.exp_le_exp.mpr (((CodingDraws.memAuxiliaryPrimes H p).mp
        (Finset.mem_filter.mp hp).1).1.le)
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right
        ((Nat.cast_le.mpr hcard).trans (Nat.floor_le (Real.rpow_nonneg
          (Real.log_natCast_nonneg H) _))) (Real.exp_nonneg _)

theorem uniformMean : uniformMeanStatement := by
  intro ε hε
  have hdecay : Tendsto (fun H : ℕ =>
      logHeight H ^ (1 / 4 : ℝ) * Real.exp (-(logHeight H ^ (1 / 5 : ℝ)))) atTop (𝓝 0) := by
    have hpow : Tendsto (fun H : ℕ => logHeight H ^ (1 / 5 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 5)).comp logHeight_atTop
    refine ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (5 / 4) 1 (by norm_num : (0 : ℝ) < 1)).comp
      hpow).congr fun H => ?_
    dsimp
    have hL : 0 ≤ logHeight H := Real.log_natCast_nonneg H
    rw [neg_one_mul, ← Real.rpow_mul hL]
    norm_num
  have hmass : ∀ᶠ H in atTop, |CodingBinsSpec.reciprocalMass (auxiliaryPrimes H) -
      (2 / 15 : ℝ) * logLogHeight H| < ε / 2 :=
    (Metric.tendsto_nhds.mp CodingBins.auxiliaryMassLimit) (ε / 2) (by positivity) |>.mono
      (fun H h => by simpa [Real.dist_eq] using h)
  have hr := (Metric.tendsto_nhds.mp hdecay) (ε / 2) (by positivity)
  filter_upwards [hmass, hr] with H hH hr d hd
  have hremoved := extraMean_removed hd
  have hsplit : extraHitMean H d + (∑ p ∈ chosenPrimes H d, (p.val : ℝ)⁻¹) =
      CodingBinsSpec.reciprocalMass (auxiliaryPrimes H) :=
    Finset.sum_sdiff (Finset.filter_subset _ _)
  have hnonneg : 0 ≤ ∑ p ∈ chosenPrimes H d, (p.val : ℝ)⁻¹ := by positivity
  have hnonneg' : 0 ≤ logHeight H ^ (1 / 4 : ℝ) * Real.exp (-(logHeight H ^ (1 / 5 : ℝ))) :=
    mul_nonneg (Real.rpow_nonneg (Real.log_natCast_nonneg H) _) (Real.exp_nonneg _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg'] at hr
  rw [abs_lt] at hH ⊢
  constructor <;> linarith [hH.1, hH.2]

end
end OrdinaryV89.CodingPosterior
