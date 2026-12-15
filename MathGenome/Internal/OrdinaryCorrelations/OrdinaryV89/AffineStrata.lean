import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineStrata
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineFields
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApDivision
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingRaw
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.SpecificLimits.Basic

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Function

namespace OrdinaryV89.AffineStrata

open AffineRecords AffineModelSpec AffineFieldsSpec CodingRawSpec AffineStrataSpec
open ProfiniteInt

noncomputable section

set_option maxHeartbeats 550000

abbrev finitePart : finitePartType := @AffineStrataSpec.finitePart
abbrev smoothPart : smoothPartType := @AffineStrataSpec.smoothPart
abbrev unitLocus : finitePartType := @AffineStrataSpec.unitLocus
abbrev stratum : stratumType := @AffineStrataSpec.stratum
abbrev orbitBase : orbitBaseType := @AffineStrataSpec.orbitBase
abbrev weight : weightType := @AffineStrataSpec.weight

variable {k : ℕ} {v : Factors k} (A : Model v) (J : Finset Nat.Primes)

private abbrev prefixData := A.prefixModel.toPrefixData

private theorem local_residue_zero (p : Nat.Primes) (n : ℕ)
    {x : PrimeIntegers p} (hx : x ≠ 0) :
    PadicInt.toZModPow n x = 0 ↔ n ≤ x.valuation := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, PadicInt.mem_span_pow_iff_le_valuation x hx]

private theorem valuation_natCast (p : Nat.Primes) (a : ℕ) :
    (a : PrimeIntegers p).valuation = a.factorization p.val := by
  have h := @Padic.valuation_natCast p.val (primeFact p) a
  rw [← PadicInt.coe_natCast, PadicInt.valuation_coe, ← Nat.factorization_def a p.property] at h
  exact_mod_cast h

private theorem valuation_dilate (a : ℕ+) (y : PositiveRecord k) (p : Nat.Primes)
    (hy : (prefixData A).z y p ≠ 0) :
    ((prefixData A).z ((prefixData A).D a y) p).valuation = a.val.factorization p.val + ((prefixData A).z y p).valuation := by
  have h : (prefixData A).z ((prefixData A).D a y) p = (a.val : PrimeIntegers p) * (prefixData A).z y p :=
    congrFun ((prefixData A).dilate_z a y) p
  erw [h, PadicInt.valuation_mul (Nat.cast_ne_zero.mpr a.property.ne') hy,
    valuation_natCast]
  rfl

private theorem unitLocus_iff (y : PositiveRecord k) :
    y ∈ unitLocus A J ↔ ∀ p ∈ J, (prefixData A).z y p ≠ 0 ∧ ((prefixData A).z y p).valuation = 0 := by
  change (∀ p ∈ J, residue p.val ((prefixData A).z y) ≠ 0) ↔ _
  apply forall₂_congr
  intro p hp
  have h : Divides (p.val ^ 1) ((prefixData A).z y) ↔ PadicInt.toZModPow 1 ((prefixData A).z y p) = 0 := by
    change residue (p.val ^ 1) ((prefixData A).z y) = 0 ↔ _
    rw [residue_at_prime_power]
    rfl
  have h' : Divides p.val ((prefixData A).z y) ↔ PadicInt.toZModPow 1 ((prefixData A).z y p) = 0 := by
    simpa only [pow_one] using h
  change ¬ Divides p.val ((prefixData A).z y) ↔ _
  rw [h']
  by_cases hz : (prefixData A).z y p = 0
  · simp [hz]
  · rw [ne_eq, local_residue_zero p 1 hz]
    exact ⟨fun h => ⟨hz, Nat.eq_zero_of_not_pos h⟩, fun h hn => by simp [h.2] at hn⟩

private theorem smoothPart_factorization (y : PositiveRecord k) (p : Nat.Primes) :
    (smoothPart A J y).val.factorization p.val =
      if p ∈ J then ((prefixData A).z y p).valuation else 0 := by
  classical
  change (∏ q ∈ J, q.val ^ ((prefixData A).z y q).valuation).factorization p.val = _
  rw [Nat.factorization_prod_apply (fun q _ => pow_ne_zero _ q.property.ne_zero)]
  rw [Finset.sum_congr rfl (g := fun q => if q = p then ((prefixData A).z y q).valuation else 0)]
  · simp
  · intro q hq
    rw [q.property.factorization_pow, Finsupp.single_apply]
    by_cases h : q = p
    · subst q; simp
    · simp [h, show q.val ≠ p.val from fun e => h (Subtype.ext e)]

private theorem smoothPart_smooth (y : PositiveRecord k) :
    smoothPart A J y ∈ smoothScales J := by
  intro p hp
  by_contra h
  have hz := smoothPart_factorization A J y p
  rw [ite_eq_right h] at hz
  exact ((Nat.factorization_eq_zero_iff _ _).mp hz).elim (fun h => h p.property)
    (fun h => h.elim (fun h => h hp) (smoothPart A J y).property.ne')

private theorem smooth_ext {a b : ℕ+} (ha : a ∈ smoothScales J) (hb : b ∈ smoothScales J)
    (h : ∀ p ∈ J, a.val.factorization p.val = b.val.factorization p.val) : a = b := by
  apply Subtype.ext
  apply Nat.factorization_inj a.property.ne' b.property.ne'
  ext p
  by_cases hp : p.Prime
  · let q : Nat.Primes := ⟨p, hp⟩
    by_cases hq : q ∈ J
    · exact h q hq
    · exact (Nat.factorization_eq_zero_of_not_dvd (fun hd => hq (ha q hd))).trans
        (Nat.factorization_eq_zero_of_not_dvd (fun hd => hq (hb q hd))).symm
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

private theorem stratum_iff (a : smoothScales J) (y : PositiveRecord k) :
    y ∈ stratum A J a.val ↔
      ∀ p ∈ J, (prefixData A).z y p ≠ 0 ∧ ((prefixData A).z y p).valuation = a.val.val.factorization p.val := by
  constructor
  · rintro ⟨hfin, heq⟩ p hp
    have h := smoothPart_factorization A J y p
    change smoothPart A J y = a.val at heq
    rw [heq, ite_eq_left hp] at h
    exact ⟨hfin p hp, h.symm⟩
  · intro h
    refine ⟨fun p hp => (h p hp).1, ?_⟩
    exact smooth_ext J (smoothPart_smooth A J y) a.property (fun p hp => by
      rw [smoothPart_factorization, ite_eq_left hp, (h p hp).2])

private theorem stratum_subset_phase (a : smoothScales J) :
    stratum A J a.val ⊆ (prefixData A).phase a.val := by
  intro y hy
  let c := a.val.val
  let : NeZero c := ⟨a.val.property.ne'⟩
  change residue c ((prefixData A).z y) = 0
  apply (crt c).injective
  funext q
  rw [crt_apply, residue_primePower, map_zero]
  change PadicInt.toZModPow (c.factorization q.val) ((prefixData A).z y (primeIndex q)) = 0
  let p := primeIndex q
  have hp : p ∈ J := a.property p (Nat.dvd_of_mem_primeFactors q.property)
  obtain ⟨hne, hv⟩ := (stratum_iff A J a y).mp hy p hp
  exact (local_residue_zero p _ hne).mpr hv.ge

private theorem preimage_stratum (a : smoothScales J) :
    (prefixData A).D a.val ⁻¹' stratum A J a.val = unitLocus A J := by
  ext y
  rw [mem_preimage, stratum_iff, unitLocus_iff]
  apply forall₂_congr
  intro p hp
  have hz : (prefixData A).z ((prefixData A).D a.val y) p = (a.val.val : PrimeIntegers p) * (prefixData A).z y p :=
    congrFun ((prefixData A).dilate_z a.val y) p
  by_cases hy : (prefixData A).z y p = 0
  · simp [hz, hy]
  · rw [valuation_dilate A a.val y p hy, hz]
    have hc : (a.val.val : PrimeIntegers p) ≠ 0 := Nat.cast_ne_zero.mpr a.val.property.ne'
    simp [hc, hy]

private theorem smoothPart_mul (a : ℕ+) (ha : a ∈ smoothScales J)
    {y : PositiveRecord k} (hy : y ∈ finitePart A J) :
    smoothPart A J ((prefixData A).D a y) = a * smoothPart A J y := by
  have hs : a * smoothPart A J y ∈ smoothScales J := by
    intro p hp
    change p.val ∣ a.val * (smoothPart A J y).val at hp
    exact (p.property.dvd_mul.mp hp).elim (ha p) (smoothPart_smooth A J y p)
  apply smooth_ext J (smoothPart_smooth A J _) hs
  intro p hp
  change _ = (a.val * (smoothPart A J y).val).factorization p.val
  erw [Nat.factorization_mul a.property.ne' (smoothPart A J y).property.ne',
    Finsupp.add_apply, smoothPart_factorization, smoothPart_factorization,
    ite_eq_left hp, ite_eq_left hp, valuation_dilate A a y p (hy p hp)]
  rfl


private theorem density_measurable :
    Measurable (fun y => ENNReal.ofReal (Real.exp (-(prefixData A).u y))) :=
  (prefixData A).measurable_u.neg.exp.ennreal_ofReal

private theorem raw_ac_reference : (raw (prefixData A)) ≪ (reference A) :=
  withDensity_absolutelyContinuous' (density_measurable A).aemeasurable
    (Eventually.of_forall fun _ => ne_of_gt (ENNReal.ofReal_pos.mpr (Real.exp_pos _)))

private theorem local_measurable (p : Nat.Primes) : Measurable (fun y => (prefixData A).z y p) :=
  (measurable_pi_apply p).comp (prefixData A).measurable_z

private theorem local_valuation_measurable (p : Nat.Primes) :
    Measurable (fun y => ((prefixData A).z y p).valuation) := by
  classical
  apply measurable_to_countable'
  intro n
  let Z : Set (PositiveRecord k) := {y | (prefixData A).z y p = 0}
  let R (i : ℕ) : Set (PositiveRecord k) := {y | PadicInt.toZModPow i ((prefixData A).z y p) = 0}
  have mZ : MeasurableSet Z := local_measurable A p (measurableSet_singleton 0)
  have mR (i : ℕ) : MeasurableSet (R i) := by
    have h := OrdinaryV89.CodingModel.measurable_phase (prefixData A)
      ⟨p.val ^ i, pow_pos p.property.pos _⟩
    convert h using 1
    ext y
    change PadicInt.toZModPow i ((prefixData A).z y p) = 0 ↔ residue (p.val ^ i) ((prefixData A).z y) = 0
    rw [residue_at_prime_power]
    rfl
  have hset : {y | ((prefixData A).z y p).valuation = n} =
      (if n = 0 then Z else ∅) ∪ (Zᶜ ∩ (R n \ R (n + 1))) := by
    ext y
    by_cases hy : (prefixData A).z y p = 0
    · by_cases hn : n = 0 <;> simp [Z, R, hy, hn, eq_comm]
    · have h (i : ℕ) : y ∈ R i ↔ i ≤ ((prefixData A).z y p).valuation := local_residue_zero p i hy
      have hz : y ∉ (if n = 0 then Z else ∅) := by split <;> simp [Z, hy]
      simp only [mem_ofPred_eq, mem_union, hz, false_or, mem_inter_iff, mem_compl_iff,
        Set.mem_sdiff, h]
      change _ ↔ (¬ (prefixData A).z y p = 0) ∧ _
      simp only [hy, not_false_eq_true, true_and]
      omega
  change MeasurableSet {y | ((prefixData A).z y p).valuation = n}
  erw [hset]
  exact (by split <;> simp [mZ] : MeasurableSet (if n = 0 then Z else ∅)).union
    (mZ.compl.inter ((mR n).diff (mR (n + 1))))

private theorem smoothPart_val_measurable :
    Measurable (fun y => (smoothPart A J y).val) := by
  change Measurable (fun y => ∏ p ∈ J, p.val ^ ((prefixData A).z y p).valuation)
  exact J.measurable_prod fun p _ =>
    (measurable_of_countable (fun n : ℕ => p.val ^ n)).comp (local_valuation_measurable A p)

private theorem smoothPart_fiber_measurable (a : ℕ+) :
    MeasurableSet {y | smoothPart A J y = a} := by
  have h := smoothPart_val_measurable A J (measurableSet_singleton a.val)
  convert h using 1
  exact Set.ext fun _ => ⟨congrArg Subtype.val, Subtype.ext⟩

private theorem finitePart_measurable : MeasurableSet (finitePart A J) := by
  classical
  have h := J.measurableSet_biInter (f := fun p => {y | (prefixData A).z y p ≠ 0})
    (fun p _ => (local_measurable A p (measurableSet_singleton 0)).compl)
  convert h using 1
  ext y
  simp [finitePart, AffineStrataSpec.finitePart]

private theorem stratum_measurable (a : ℕ+) : MeasurableSet (stratum A J a) :=
  (finitePart_measurable A J).inter (smoothPart_fiber_measurable A J a)

open private OrdinaryV89.CodingRaw.haar_map from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingRaw

private theorem local_nonzero_ae (p : Nat.Primes) :
    ∀ᵐ y ∂(raw (prefixData A)), (prefixData A).z y p ≠ 0 := by
  apply (CodingRaw.nullEquivalence (prefixData A)).1.ae_le
  have h (j : ℕ) : {y | (prefixData A).z y p ≠ 0} ∈ ae ((prefixData A).M (integerCutoff j)) := by
    -- The complement of the zero fiber has full mass in each prefix.
    rw [mem_ae_iff]
    have hmap : Measure.map (fun y => (prefixData A).z y p) ((prefixData A).M (integerCutoff j)) =
        LocalUniformity.Compatible.haar p.val := by
      rw [show (fun y => (prefixData A).z y p) = (fun z : ProfiniteInt => z p) ∘ (prefixData A).z from rfl,
        ← Measure.map_map (measurable_pi_apply p) (prefixData A).measurable_z,
        OrdinaryV89.CodingRaw.haar_map, ProfiniteInt.haar, Measure.infinitePi_map_eval]
    have hz := OrdinaryV89.ApPadic.singletonNull p.val (0 : PrimeIntegers p)
    rw [← hmap, Measure.map_apply (local_measurable A p) (measurableSet_singleton 0)] at hz
    simpa only [compl_ofPred, not_ne_iff, preimage_singleton] using hz
  change ∀ᵐ y ∂(prefixData A).reference, (prefixData A).z y p ≠ 0
  simp only [CodingModelSpec.PrefixData.reference, Measure.ae_sum_eq, eventually_iSup]
  intro j
  exact Measure.smul_absolutelyContinuous.ae_le (h j)

theorem finiteAE : finiteAEStatement := by
  intro k v A J
  have h : ∀ᵐ y ∂(raw (prefixData A)), y ∈ finitePart A J := by
    have hall : ∀ᵐ y ∂(raw (prefixData A)), ∀ p : Nat.Primes, (prefixData A).z y p ≠ 0 :=
      ae_all_iff.mpr fun p => local_nonzero_ae A p
    exact hall.mono fun _ hy p _ => hy p
  exact ⟨h, (withDensity_absolutelyContinuous _ _).ae_le h⟩

theorem partition : partitionStatement := by
  intro k v A J
  refine ⟨stratum_measurable A J, ?_, ?_⟩
  · intro a b hab
    exact Set.disjoint_left.mpr fun _ ha hb => hab (ha.2.symm.trans hb.2)
  · ext y
    simp only [mem_iUnion]
    exact ⟨fun ⟨_, hy⟩ => hy.1,
      fun hy => ⟨⟨smoothPart A J y, smoothPart_smooth A J y⟩, hy, rfl⟩⟩

theorem stratumChange : stratumChangeStatement := by
  intro k v A J a
  dsimp
  have hs := stratum_subset_phase A J a
  have hpre := preimage_stratum A J a
  refine ⟨hs, hpre, ?_⟩
  simpa only [hpre, inter_eq_left.mpr hs] using
    CodingRaw.dilationRestriction (prefixData A) a.val (A.prefixModel.dilation_law a.val)
      (stratum A J a.val) (stratum_measurable A J a.val)


open private inverse_preserving from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingRaw

private abbrev unscale (a : ℕ+) :=
  inverse (prefixData A) a (A.prefixModel.dilationInverse a)

private theorem unscale_measurable (a : ℕ+) : Measurable (unscale A a) :=
  (inverse_preserving (prefixData A) a (A.prefixModel.dilation_law a)
    (A.prefixModel.dilationInverse a)).measurable

private theorem orbitBase_measurable : Measurable (orbitBase A J) := by
  intro s hs
  have he : orbitBase A J ⁻¹' s =
      ⋃ a : ℕ+, {y | smoothPart A J y = a} ∩ unscale A a ⁻¹' s := by
    ext y
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨a, h, hy⟩ => by
      change unscale A (smoothPart A J y) y ∈ s
      rw [h]
      exact hy⟩
  rw [he]
  exact MeasurableSet.iUnion fun a =>
    (smoothPart_fiber_measurable A J a).inter (unscale_measurable A a hs)

private theorem ae_left (a : ℕ+) : ∀ᵐ x ∂(raw (prefixData A)), unscale A a ((prefixData A).D a x) = x := by
  filter_upwards [(CodingRaw.nullEquivalence (prefixData A)).1.ae_le
    (A.prefixModel.dilationInverse a).left_inverse] with x hx
  obtain ⟨h, hh⟩ := hx
  simpa only [unscale, inverse, dite_eq_left h] using hh

private theorem ae_right (a : ℕ+) :
    ∀ᵐ y ∂(raw (prefixData A)).restrict ((prefixData A).phase a), (prefixData A).D a (unscale A a y) = y := by
  filter_upwards [((CodingRaw.nullEquivalence (prefixData A)).1.restrict _).ae_le
    (A.prefixModel.dilationInverse a).right_inverse,
    ae_restrict_mem (OrdinaryV89.CodingModel.measurable_phase (prefixData A) a)] with y hy h
  simpa only [unscale, inverse, dite_eq_left h] using hy h

private theorem orbitBase_left (a : smoothScales J) :
    ∀ᵐ x ∂(raw (prefixData A)).restrict (unitLocus A J), orbitBase A J ((prefixData A).D a.val x) = x := by
  have hu : MeasurableSet (unitLocus A J) := by
    rw [← preimage_stratum A J a]
    exact (prefixData A).measurable_D a.val (stratum_measurable A J a.val)
  filter_upwards [ae_restrict_mem hu, ae_left A a.val |>.filter_mono
    (Measure.absolutelyContinuous_restrict.ae_le)] with x hx hl
  have h : (prefixData A).D a.val x ∈ stratum A J a.val := by
    apply mem_preimage.mp
    rw [preimage_stratum A J a]
    exact hx
  change unscale A (smoothPart A J ((prefixData A).D a.val x)) ((prefixData A).D a.val x) = x
  rw [show smoothPart A J ((prefixData A).D a.val x) = a.val from h.2]
  exact hl

theorem orbitBaseProperties : orbitBaseStatement := by
  intro k v A J
  dsimp
  refine ⟨orbitBase_measurable A J, orbitBase_left A J, ?_⟩
  apply (withDensity_absolutelyContinuous _ _).ae_le
  have he : (raw (prefixData A)).restrict (⋃ a : smoothScales J, stratum A J a.val) = (raw (prefixData A)) := by
    rw [(partition A J).2.2, Measure.restrict_eq_self_of_ae_mem (finiteAE A J).1]
  rw [← he]
  refine (ae_restrict_iUnion_iff (fun a : smoothScales J => stratum A J a.val) _).2 ?_
  intro a
  have hs := stratum_subset_phase A J a
  have hac : (raw (prefixData A)).restrict (stratum A J a.val) ≪ (raw (prefixData A)).restrict ((prefixData A).phase a.val) :=
    (Measure.restrict_mono hs le_rfl).absolutelyContinuous
  have hall : ∀ᵐ x ∂(raw (prefixData A)), ∀ b : ℕ+, unscale A b ((prefixData A).D b x) = x :=
    ae_all_iff.mpr (ae_left A)
  have hq := (CodingRaw.inverseNonsingular (prefixData A) a.val (A.prefixModel.dilation_law a.val)
    (A.prefixModel.dilationInverse a.val)).1
  filter_upwards [ae_restrict_mem (stratum_measurable A J a.val), hac.ae_le (ae_right A a.val),
    hac.ae_le (hq.ae hall)] with y hy hr hl
  have hd : smoothPart A J y = a.val := hy.2
  have hb : orbitBase A J y = unscale A a.val y := by
    change unscale A (smoothPart A J y) y = _
    rw [hd]
  have hD : (prefixData A).D a.val (orbitBase A J y) = y := hb ▸ hr
  refine ⟨?_, ?_, ?_⟩
  · change orbitBase A J y ∈ unitLocus A J
    rw [← preimage_stratum A J a]
    exact mem_preimage.mpr (hD.symm ▸ hy)
  · change (prefixData A).D (smoothPart A J y) (orbitBase A J y) = y
    rw [hd]
    exact hD
  · intro p hp
    let b : ℕ+ := ⟨p.val, p.property.pos⟩
    have hbJ : b ∈ smoothScales J := by
      intro q hq
      have h : q.val = p.val := (Nat.dvd_prime p.property).mp hq |>.resolve_left q.property.ne_one
      exact (Subtype.ext h : q = p).symm ▸ hp
    have hscale : smoothPart A J ((prefixData A).D b y) = b * a.val :=
      (smoothPart_mul A J b hbJ hy.1).trans (congrArg (b * ·) hd)
    have hcomp : (prefixData A).D b y = (prefixData A).D (b * a.val) (orbitBase A J y) := by
      rw [← (prefixData A).dilate_mul, Function.comp_apply, hD]
    change unscale A (smoothPart A J ((prefixData A).D b y)) ((prefixData A).D b y) = orbitBase A J y
    rw [hscale, hcomp]
    simpa only [hb] using hl (b * a.val)

theorem integral : integralStatement := by
  intro k v A J G hG
  let f : PositiveRecord k → ℝ≥0∞ := fun y => ENNReal.ofReal (Real.exp (-(prefixData A).u y))
  let H : PositiveRecord k → ℝ≥0∞ := fun y => f y * G y
  have hH : AEMeasurable H (raw (prefixData A)) :=
    (density_measurable A).aemeasurable.mul (hG.mono_ac (raw_ac_reference A))
  have hdisj : Pairwise (Disjoint on fun a : smoothScales J => stratum A J a.val) := by
    intro a b hab
    have hn : a.val ≠ b.val := fun h => hab (Subtype.ext h)
    exact (partition A J).2.1 hn
  have hmp (a : smoothScales J) := (stratumChange A J a).2.2
  have hm (a : smoothScales J) :
      AEMeasurable (fun x => H ((prefixData A).D a.val x)) ((raw (prefixData A)).restrict (unitLocus A J)) :=
    hH.restrict.comp_quasiMeasurePreserving (hmp a).quasiMeasurePreserving
  calc
    ∫⁻ y, G y ∂(reference A) = ∫⁻ y, H y ∂(raw (prefixData A)) :=
      lintegral_withDensity_eq_lintegral_mul₀' (density_measurable A).aemeasurable hG
    _ = ∫⁻ y in (⋃ a : smoothScales J, stratum A J a.val), H y ∂(raw (prefixData A)) := by
      rw [(partition A J).2.2, Measure.restrict_eq_self_of_ae_mem (finiteAE A J).1]
    _ = ∑' a : smoothScales J, ∫⁻ y in stratum A J a.val, H y ∂(raw (prefixData A)) := by
      exact lintegral_iUnion (fun a : smoothScales J => stratum_measurable A J a.val)
        hdisj H
    _ = ∑' a : smoothScales J, ∫⁻ x in unitLocus A J, H ((prefixData A).D a.val x) ∂(raw (prefixData A)) := by
      congr 1
      funext a
      rw [← (hmp a).map_eq, lintegral_map' _ (hmp a).measurable.aemeasurable]
      rw [(hmp a).map_eq]
      exact hH.restrict
    _ = ∫⁻ x in unitLocus A J, (∑' a : smoothScales J, H ((prefixData A).D a.val x)) ∂(raw (prefixData A)) :=
      (lintegral_tsum hm).symm
    _ = _ := by
      congr 1
      funext x
      congr 1
      funext a
      simp only [H, f, AffineStrataSpec.weight, (prefixData A).dilate_u, neg_mul]

theorem weightSum : weightSumStatement := by
  intro k v A J x
  let a : smoothScales J := ⟨1, AffineFields.one_mem_smoothScales J⟩
  constructor
  · have hpos : 0 < weight A a.val x := ENNReal.ofReal_pos.mpr (Real.exp_pos _)
    exact hpos.trans_le (ENNReal.le_tsum (f := fun b : smoothScales J => weight A b.val x) a)
  · have hu : 0 < (prefixData A).u x := by
      rw [A.time_eq]
      obtain ⟨h0, h1⟩ := x.property
      exact div_pos h0 (sub_pos.mpr h1)
    let r := ENNReal.ofReal (Real.exp (-(prefixData A).u x))
    have hr : r < 1 := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr
        (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu))
    have hw (b : smoothScales J) : weight A b.val x = r ^ b.val.val := by
      dsimp [weight, AffineStrataSpec.weight, r]
      rw [← ENNReal.ofReal_pow (Real.exp_nonneg _) , ← Real.exp_nat_mul, neg_mul, mul_neg]
    simp_rw [hw]
    exact (ENNReal.tsum_comp_le_tsum_of_injective
      (f := fun b : smoothScales J => b.val.val)
      (Subtype.val_injective.comp Subtype.val_injective) (fun n => r ^ n)).trans_lt
      (tsum_geometric_lt_top.mpr hr)

end
end OrdinaryV89.AffineStrata
